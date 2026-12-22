use crate::types::{LineRange, StructuralRelation, SymbolKind};
use anyhow::Result;
use serde::{Deserialize, Serialize};

mod agda;
pub(crate) mod projection;

#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
pub enum Language {
    Rust,
    Go,
    C,
    Cpp,
    Java,
    Bash,
    CSharp,
    Kotlin,
    Swift,
    Ruby,
    Php,
    Scala,
    Lua,
    Agda,
    Lean,
    Coq,
    OCaml,
    OCamlInterface,
    Haskell,
    Python,
    JavaScript,
    TypeScript,
}

pub fn detect_language(path: &str) -> Option<Language> {
    if path.ends_with(".lagda.md") {
        return Some(Language::Agda);
    }
    let ext = std::path::Path::new(path).extension()?.to_str()?;
    match ext {
        "rs" => Some(Language::Rust),
        "go" => Some(Language::Go),
        "c" => Some(Language::C),
        "C" | "h" | "cc" | "cpp" | "cxx" | "hh" | "hpp" | "hxx" => Some(Language::Cpp),
        "java" => Some(Language::Java),
        "sh" | "bash" => Some(Language::Bash),
        "cs" => Some(Language::CSharp),
        "kt" | "kts" => Some(Language::Kotlin),
        "swift" => Some(Language::Swift),
        "rb" => Some(Language::Ruby),
        "php" => Some(Language::Php),
        "scala" | "sc" => Some(Language::Scala),
        "lua" => Some(Language::Lua),
        "agda" => Some(Language::Agda),
        "lean" => Some(Language::Lean),
        "v" => Some(Language::Coq),
        "ml" => Some(Language::OCaml),
        "mli" => Some(Language::OCamlInterface),
        "hs" => Some(Language::Haskell),
        "py" => Some(Language::Python),
        "js" | "jsx" => Some(Language::JavaScript),
        "ts" | "tsx" => Some(Language::TypeScript),
        _ => None,
    }
}

#[cfg(test)]
#[test]
fn detects_extensionless_bash_scripts() {
    for shebang in [
        "#!/bin/bash -e",
        "#!/usr/bin/env bash",
        "#!/usr/bin/env -S bash -e",
    ] {
        let source = format!("{shebang}\nbuild() {{ echo done; }}\n");
        let language = Language::detect_source("scripts/build", &source).unwrap();
        assert_eq!(language, Language::Bash);
        assert!(parse_file(&source, language)
            .unwrap()
            .iter()
            .any(|symbol| symbol.name == "build"));
    }
    assert_eq!(Language::detect_source("notes", "# bash\nbuild() {}"), None);
}

impl Language {
    pub(crate) fn detect_source(path: &str, source: &str) -> Option<Self> {
        detect_language(path).or_else(|| {
            let mut words = source
                .lines()
                .next()?
                .strip_prefix("#!")?
                .split_whitespace();
            let interpreter = std::path::Path::new(words.next()?).file_name()?.to_str()?;
            match interpreter {
                "bash" => Some(Self::Bash),
                "env" => match words.next() {
                    Some("bash") => Some(Self::Bash),
                    Some("-S") if words.next() == Some("bash") => Some(Self::Bash),
                    _ => None,
                },
                _ => None,
            }
        })
    }

    fn grammar(self) -> tree_sitter::Language {
        match self {
            Self::Rust => tree_sitter_rust::LANGUAGE.into(),
            Self::Go => tree_sitter_go::LANGUAGE.into(),
            Self::Python => tree_sitter_python::LANGUAGE.into(),
            Self::JavaScript => tree_sitter_javascript::LANGUAGE.into(),
            Self::TypeScript => tree_sitter_typescript::LANGUAGE_TYPESCRIPT.into(),
            Self::C => tree_sitter_c::LANGUAGE.into(),
            Self::Cpp => tree_sitter_cpp::LANGUAGE.into(),
            Self::Java => tree_sitter_java::LANGUAGE.into(),
            Self::Bash => tree_sitter_bash::LANGUAGE.into(),
            Self::CSharp => tree_sitter_c_sharp::LANGUAGE.into(),
            Self::Kotlin => tree_sitter_kotlin_ng::LANGUAGE.into(),
            Self::Swift => tree_sitter_swift::LANGUAGE.into(),
            Self::Ruby => tree_sitter_ruby::LANGUAGE.into(),
            Self::Php => tree_sitter_php::LANGUAGE_PHP.into(),
            Self::Scala => tree_sitter_scala::LANGUAGE.into(),
            Self::Lua => tree_sitter_lua::LANGUAGE.into(),
            Self::Agda => tree_sitter_agda::LANGUAGE.into(),
            Self::Lean => tree_sitter_lean4::language(),
            Self::Coq => tree_sitter_rocq::LANGUAGE.into(),
            Self::OCaml => tree_sitter_ocaml::LANGUAGE_OCAML.into(),
            Self::OCamlInterface => tree_sitter_ocaml::LANGUAGE_OCAML_INTERFACE.into(),
            Self::Haskell => tree_sitter_haskell::LANGUAGE.into(),
        }
    }
}

// Keep every newline and byte offset in the original Markdown file.
fn agda_code(source: &str) -> Option<String> {
    if !source.lines().any(|line| line.trim() == "```agda") {
        return None;
    }
    let mut active = false;
    let mut code = String::with_capacity(source.len());
    for line in source.split_inclusive('\n') {
        let fence = line.trim();
        if active && fence == "```" {
            active = false;
        } else if !active && fence == "```agda" {
            active = true;
        } else if active {
            code.push_str(line);
            continue;
        }
        code.extend(
            line.bytes()
                .map(|byte| if byte == b'\n' { '\n' } else { ' ' }),
        );
    }
    Some(code)
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ParsedSymbol {
    pub name: String,
    pub kind: SymbolKind,
    pub range: LineRange,
}

/// A directed structural relationship between two symbols in the same file,
/// identified by their line ranges (resolved to chunk_ids by the pipeline).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ParsedEdge {
    /// Range of the source symbol (the one that defines/calls).
    pub from_range: LineRange,
    /// Name of the target symbol.
    pub to_name: String,
    pub relation: StructuralRelation,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub agda_scope: Option<AgdaScope>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct AgdaScope {
    pub local: bool,
    pub modules: Vec<String>,
}

/// Extract intra-file structural edges from a parsed symbol list.
///
/// Produces two kinds of edges:
/// - DEFINES: a Class/Module whose range contains a Function's range.
/// - CALLS: call expressions found inside a Function body whose callee name
///   is in `known`. `known` is caller-supplied so the same extraction logic
///   serves both same-file-only resolution (`index_file`, passing that
///   file's own symbol names) and repo-wide resolution (the cross-file
///   backfill pass in `pipeline.rs`, passing every symbol name in the repo's
///   graph).
pub fn extract_edges(
    symbols: &[ParsedSymbol],
    source: &str,
    language: &Language,
    known: &std::collections::HashSet<String>,
) -> Vec<ParsedEdge> {
    if *language == Language::Agda {
        return agda::edges(source)
            .into_iter()
            .filter(|edge| known.contains(&edge.to_name))
            .collect();
    }
    let mut edges = extract_defines(symbols);
    edges.extend(extract_calls(symbols, source, language, Some(known)));
    edges
}

/// Extract potential relationships before resolving names against a checkout.
/// Keeping unresolved calls allows a later symbol addition to create edges
/// without parsing an unchanged caller again.
pub fn extract_edge_candidates(
    symbols: &[ParsedSymbol],
    source: &str,
    language: &Language,
) -> Vec<ParsedEdge> {
    if *language == Language::Agda {
        return agda::edges(source);
    }
    let mut edges = extract_defines(symbols);
    edges.extend(extract_calls(symbols, source, language, None));
    edges
}

/// DEFINES edges: a container symbol (Class/Module) defines each symbol whose
/// range is strictly contained within it.
fn extract_defines(symbols: &[ParsedSymbol]) -> Vec<ParsedEdge> {
    let mut edges = Vec::new();
    for (i, outer) in symbols.iter().enumerate() {
        if !matches!(outer.kind, SymbolKind::Class | SymbolKind::Module) {
            continue;
        }
        for (j, inner) in symbols.iter().enumerate() {
            if i == j {
                continue;
            }
            if outer.range.start <= inner.range.start && inner.range.end <= outer.range.end {
                edges.push(ParsedEdge {
                    from_range: outer.range.clone(),
                    to_name: inner.name.clone(),
                    relation: StructuralRelation::Defines,
                    agda_scope: None,
                });
            }
        }
    }
    edges
}

/// CALLS edges: for each Function symbol, walk its subtree in the tree-sitter
/// parse tree, find call expressions, and match callee names against other
/// symbols in the same file.
fn extract_calls(
    symbols: &[ParsedSymbol],
    source: &str,
    language: &Language,
    known: Option<&std::collections::HashSet<String>>,
) -> Vec<ParsedEdge> {
    let mut parser = tree_sitter::Parser::new();
    let ts_lang = language.grammar();
    let literate = (*language == Language::Agda)
        .then(|| agda_code(source))
        .flatten();
    let source = literate.as_deref().unwrap_or(source);
    if parser.set_language(&ts_lang).is_err() {
        return vec![];
    }
    let tree = match parser.parse(source, None) {
        Some(t) => t,
        None => return vec![],
    };

    let call_node_kind = match language {
        Language::Python => "call",
        Language::Java => "method_invocation",
        Language::Bash => "command",
        Language::CSharp => "invocation_expression",
        Language::Ruby => "call",
        Language::Php => "function_call_expression",
        Language::Lua => "function_call",
        Language::Lean => "application",
        Language::OCaml | Language::OCamlInterface => "application_expression",
        Language::Haskell => "apply",
        Language::Coq => "application",
        _ => "call_expression",
    };

    let mut edges = Vec::new();

    for sym in symbols {
        if sym.kind != SymbolKind::Function {
            continue;
        }
        // Find the tree-sitter node that corresponds to this function's range.
        let func_node = match find_node_at_range(tree.root_node(), source, &sym.range, *language) {
            Some(n) => n,
            None => continue,
        };

        // Walk the function's subtree and collect call expression callee names.
        let callees = collect_callees(func_node, source, call_node_kind);
        for callee in callees {
            // Candidate extraction retains unresolved callees; resolved
            // extraction limits them to the caller-provided set. Skip self-calls.
            if callee != sym.name && known.is_none_or(|names| names.contains(&callee)) {
                edges.push(ParsedEdge {
                    from_range: sym.range.clone(),
                    to_name: callee,
                    relation: StructuralRelation::Calls,
                    agda_scope: None,
                });
            }
        }
    }
    edges
}

/// Find the tree-sitter node whose end line matches the given LineRange,
/// starting no earlier than it.
///
/// `range.start` may be widened earlier than the node's own start row by
/// `extend_over_leading_doc`, which pulls a symbol's range up over its
/// leading `///` doc comments / `#[attr]` lines so the *chunk* includes its
/// own documentation. Those comment/attribute lines are separate sibling
/// nodes in the tree-sitter tree, not part of the item node's own span, so
/// requiring exact start-row equality here fails for any documented or
/// annotated item — which is most idiomatic Rust — and silently drops all
/// of its CALLS edges. End-row is never widened, so match on that exactly
/// and allow the node to start anywhere at or after the (possibly widened)
/// target start; since a DFS visits a node before any of its descendants,
/// the outermost (correct) match is always found first.
fn find_node_at_range<'a>(
    root: tree_sitter::Node<'a>,
    _source: &str,
    range: &LineRange,
    language: Language,
) -> Option<tree_sitter::Node<'a>> {
    let target_start = (range.start as usize).saturating_sub(1); // 0-based row
    let target_end = range.end as usize;

    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        let start_row = node.start_position().row;
        let end_row = node.end_position().row + 1; // make inclusive end 1-past
        let is_function = symbol_kind(&language, node.kind()) == Some(SymbolKind::Function);
        if is_function && start_row >= target_start && end_row == target_end {
            return Some(node);
        }
        let mut cursor = node.walk();
        for child in node.children(&mut cursor) {
            stack.push(child);
        }
    }
    None
}

/// Collect unique callee names from call expressions within a node's subtree.
fn collect_callees(node: tree_sitter::Node, source: &str, call_kind: &str) -> Vec<String> {
    let mut callees = Vec::new();
    let mut seen = std::collections::HashSet::new();
    collect_callees_rec(node, source, call_kind, &mut callees, &mut seen);
    callees
}

fn collect_callees_rec(
    node: tree_sitter::Node,
    source: &str,
    call_kind: &str,
    out: &mut Vec<String>,
    seen: &mut std::collections::HashSet<String>,
) {
    if node.kind() == call_kind {
        // The function/callee is the "function" field (Rust, JS/TS) or
        // the first named child (Python).
        let callee_node = node
            .child_by_field_name("function")
            .or_else(|| node.child_by_field_name("method"))
            .or_else(|| node.child_by_field_name("name"))
            .or_else(|| node.named_child(0));

        if let Some(cn) = callee_node {
            // For `foo(...)` the node is an identifier; for `self.foo(...)`
            // or `obj.method(...)` we want the last identifier child.
            let name = extract_callee_name(cn, source);
            if !name.is_empty() && seen.insert(name.clone()) {
                out.push(name);
            }
        }
    }

    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        collect_callees_rec(child, source, call_kind, out, seen);
    }
}

/// Extract a simple name from a callee node.
/// For identifiers, returns the text directly.
/// For field expressions / attribute access (`a.b`), returns the field name (`b`).
fn extract_callee_name(node: tree_sitter::Node, source: &str) -> String {
    match node.kind() {
        "identifier" | "field_identifier" | "simple_identifier" | "word" | "name"
        | "value_name" | "id" | "constant" => {
            node.utf8_text(source.as_bytes()).unwrap_or("").to_string()
        }
        // Rust: `path::to::func(...)` (module-qualified calls, e.g.
        // `store::register_repo(...)`, `crate::db::run_migrations(...)`) →
        // the `name` field is the final segment.
        "scoped_identifier" => node
            .child_by_field_name("name")
            .and_then(|n| n.utf8_text(source.as_bytes()).ok())
            .unwrap_or("")
            .to_string(),
        // Rust: `field_expression` → last child is the method name
        // Python: `attribute` → `attribute` field
        // JS/TS: `member_expression` → `property` field
        _ => {
            let name_node = node
                .child_by_field_name("field")
                .or_else(|| node.child_by_field_name("attribute"))
                .or_else(|| node.child_by_field_name("property"))
                .or_else(|| node.child_by_field_name("name"))
                .or_else(|| node.child_by_field_name("method"))
                .or_else(|| node.child_by_field_name("suffix"));
            name_node
                .and_then(|n| n.utf8_text(source.as_bytes()).ok())
                .unwrap_or("")
                .to_string()
        }
    }
}

pub fn parse_file(source: &str, language: Language) -> Result<Vec<ParsedSymbol>> {
    if language == Language::Agda {
        return agda::analyse(source, false).map(|(symbols, _)| symbols);
    }
    let mut parser = tree_sitter::Parser::new();
    let ts_lang = language.grammar();
    parser.set_language(&ts_lang)?;

    let tree = parser
        .parse(source, None)
        .ok_or_else(|| anyhow::anyhow!("tree-sitter parse failed"))?;

    let lines: Vec<&str> = source.lines().collect();
    let mut symbols = Vec::new();
    extract_symbols(tree.root_node(), source, &lines, &language, &mut symbols);
    Ok(symbols)
}

pub(crate) fn analyse_file(
    source: &str,
    language: Language,
) -> Result<(Vec<ParsedSymbol>, Vec<ParsedEdge>)> {
    if language == Language::Agda {
        return agda::analyse(source, true);
    }
    let symbols = parse_file(source, language)?;
    let edges = extract_edge_candidates(&symbols, source, &language);
    Ok((symbols, edges))
}

/// Walk upward from a symbol's code start over contiguous comment and
/// attribute/decorator lines, returning the earliest such 0-indexed row.
/// tree-sitter places leading `///` doc comments and `#[attr]` lines as
/// siblings *before* the item node, so without this a documented symbol's
/// chunk excludes its own documentation — and a semantic search for what the
/// doc describes never surfaces the symbol. Stops at the first blank or code
/// line so a comment separated by a blank line (belonging to nothing, or to a
/// previous item) is not absorbed.
fn extend_over_leading_doc(lines: &[&str], code_start_row: usize, language: &Language) -> usize {
    let mut start = code_start_row;
    while start > 0 {
        let prev = lines[start - 1].trim_start();
        if prev.is_empty() {
            break;
        }
        let is_doc_or_attr = match language {
            Language::Rust => {
                prev.starts_with("//")
                    || prev.starts_with("#[")
                    || prev.starts_with("#![")
                    || prev.starts_with("/*")
                    || prev.starts_with('*')
            }
            Language::Python => prev.starts_with('#') || prev.starts_with('@'),
            Language::Go => {
                prev.starts_with("//") || prev.starts_with("/*") || prev.starts_with('*')
            }
            Language::JavaScript | Language::TypeScript => {
                prev.starts_with("//")
                    || prev.starts_with("/*")
                    || prev.starts_with('*')
                    || prev.starts_with('@')
            }
            _ => false,
        };
        if is_doc_or_attr {
            start -= 1;
        } else {
            break;
        }
    }
    start
}

/// Extract a display name for a symbol node.
/// For named declarations (functions, classes, modules) uses the "name" field.
/// For imports uses the first named child (the path/module being imported).
fn extract_symbol_name(kind: &SymbolKind, node: tree_sitter::Node, source: &str) -> String {
    match kind {
        SymbolKind::Import => {
            // Try "name" field first (Python), then first named child (Rust use_declaration path,
            // JS/TS import source).
            node.child_by_field_name("name")
                .or_else(|| node.child_by_field_name("source"))
                .or_else(|| (0..node.named_child_count()).find_map(|i| node.named_child(i)))
                .and_then(|n| n.utf8_text(source.as_bytes()).ok())
                .map(|s| s.trim_matches('"').trim_matches('\'').to_string())
                .unwrap_or_else(|| "<import>".to_string())
        }
        _ => node
            .child_by_field_name("name")
            .and_then(|n| n.utf8_text(source.as_bytes()).ok())
            .unwrap_or("<anonymous>")
            .to_string(),
    }
}

fn symbol_kind(language: &Language, node_kind: &str) -> Option<SymbolKind> {
    match (language, node_kind) {
        (Language::Rust, "function_item") => Some(SymbolKind::Function),
        (Language::Go, "function_declaration" | "method_declaration") => Some(SymbolKind::Function),
        (
            Language::C | Language::Cpp | Language::Bash | Language::Php | Language::Scala,
            "function_definition",
        )
        | (
            Language::Java | Language::CSharp | Language::Php,
            "method_declaration" | "constructor_declaration",
        )
        | (Language::Kotlin | Language::Swift | Language::Lua, "function_declaration")
        | (Language::Ruby, "method" | "singleton_method")
        | (Language::Lean, "definition" | "theorem")
        | (
            Language::Coq,
            "definition_command" | "theorem_command" | "fixpoint_command" | "ltac_definition",
        )
        | (Language::OCaml, "let_binding")
        | (Language::OCamlInterface, "value_specification")
        | (Language::Haskell, "function" | "bind") => Some(SymbolKind::Function),
        (Language::Cpp, "class_specifier" | "struct_specifier")
        | (
            Language::Java | Language::CSharp | Language::Kotlin | Language::Swift | Language::Php,
            "class_declaration" | "interface_declaration",
        )
        | (Language::Ruby, "class")
        | (Language::Scala, "class_definition" | "object_definition" | "trait_definition")
        | (Language::Haskell, "class") => Some(SymbolKind::Class),
        (Language::Rust, "struct_item") | (Language::Rust, "impl_item") => Some(SymbolKind::Class),
        (Language::Rust, "mod_item") => Some(SymbolKind::Module),
        (Language::Rust, "use_declaration") => Some(SymbolKind::Import),
        (Language::Python, "function_definition") => Some(SymbolKind::Function),
        (Language::Python, "class_definition") => Some(SymbolKind::Class),
        (Language::Python, "import_statement") | (Language::Python, "import_from_statement") => {
            Some(SymbolKind::Import)
        }
        (Language::JavaScript | Language::TypeScript, "function_declaration") => {
            Some(SymbolKind::Function)
        }
        (Language::JavaScript | Language::TypeScript, "class_declaration") => {
            Some(SymbolKind::Class)
        }
        (Language::JavaScript | Language::TypeScript, "import_statement") => {
            Some(SymbolKind::Import)
        }
        _ => None,
    }
}

fn extract_symbols(
    node: tree_sitter::Node,
    source: &str,
    lines: &[&str],
    language: &Language,
    out: &mut Vec<ParsedSymbol>,
) {
    if let Some(k) = symbol_kind(language, node.kind()) {
        let name = match (language, node.kind()) {
            (Language::C | Language::Cpp, "function_definition") => {
                declaration_name(node.child_by_field_name("declarator"), source)
            }
            (Language::OCaml, "let_binding") => node
                .child_by_field_name("pattern")
                .and_then(|n| first_name(n, source)),
            (Language::OCamlInterface, "value_specification") => first_name(node, source),
            (Language::Coq, "definition_command" | "theorem_command" | "fixpoint_command") => {
                named_child_of_kind(node, "ident_decl").and_then(|n| first_name(n, source))
            }
            _ => Some(extract_symbol_name(&k, node, source)),
        };
        let code_start_row = node.start_position().row;
        let start_row = extend_over_leading_doc(lines, code_start_row, language);
        let start_line = start_row as u32 + 1;
        let end_line = node.end_position().row as u32 + 1;
        if let Some(name) = name.filter(|name| {
            name != "<anonymous>"
                || matches!(
                    language,
                    Language::Rust | Language::Python | Language::JavaScript | Language::TypeScript
                )
        }) {
            out.push(ParsedSymbol {
                name,
                kind: k,
                range: LineRange {
                    start: start_line,
                    end: end_line,
                },
            });
        }
    }

    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        extract_symbols(child, source, lines, language, out);
    }
}

fn named_child_of_kind<'a>(
    node: tree_sitter::Node<'a>,
    kind: &str,
) -> Option<tree_sitter::Node<'a>> {
    let mut cursor = node.walk();
    let found = node
        .named_children(&mut cursor)
        .find(|child| child.kind() == kind);
    found
}

fn first_name(node: tree_sitter::Node, source: &str) -> Option<String> {
    first_name_text(node, source).map(str::to_owned)
}

fn first_name_text<'a>(node: tree_sitter::Node, source: &'a str) -> Option<&'a str> {
    if matches!(
        node.kind(),
        "identifier" | "ident" | "id" | "qid" | "value_name" | "value_pattern" | "name"
    ) {
        return node.utf8_text(source.as_bytes()).ok();
    }
    let mut cursor = node.walk();
    let found = node
        .named_children(&mut cursor)
        .find_map(|child| first_name_text(child, source));
    found
}

fn declaration_name(mut node: Option<tree_sitter::Node>, source: &str) -> Option<String> {
    while let Some(declaration) = node {
        if matches!(
            declaration.kind(),
            "identifier" | "field_identifier" | "operator_name" | "destructor_name"
        ) {
            return declaration
                .utf8_text(source.as_bytes())
                .ok()
                .map(str::to_owned);
        }
        node = declaration
            .child_by_field_name("declarator")
            .or_else(|| declaration.child_by_field_name("name"));
    }
    None
}

/// Split `s` into pieces of at most `max_bytes` bytes each, cutting only at
/// UTF-8 char boundaries. Used by `chunk_file`'s single-line fallback so an
/// oversized line (no newlines to split on) still yields byte-bounded pieces
/// instead of one unbounded chunk.
fn split_by_char_boundary(s: &str, max_bytes: usize) -> Vec<&str> {
    if s.len() <= max_bytes.max(1) {
        return vec![s];
    }
    let mut pieces = Vec::new();
    let mut start = 0;
    while start < s.len() {
        let mut end = (start + max_bytes.max(1)).min(s.len());
        while end < s.len() && !s.is_char_boundary(end) {
            end -= 1;
        }
        if end <= start {
            // max_bytes smaller than this char's own byte width — force
            // progress by taking exactly one char.
            end = s[start..]
                .chars()
                .next()
                .map(|c| start + c.len_utf8())
                .unwrap_or(s.len());
        }
        pieces.push(&s[start..end]);
        start = end;
    }
    pieces
}

/// Chunk file content by symbol boundaries; fall back to max_chars splitting
pub fn chunk_file(
    source: &str,
    symbols: &[ParsedSymbol],
    max_chars: usize,
) -> Vec<crate::types::Chunk> {
    use uuid::Uuid;
    let projected = projection::project(source);
    let lines: Vec<&str> = projected.lines().collect();
    let mut chunks = Vec::new();

    if lines.is_empty() {
        return chunks;
    }

    // Line-aligned accumulation into chunks of ≤ max_chars (with single-line
    // fallback if any one line alone exceeds the budget). `base_line_1idx` is
    // the file's 1-indexed line number of `span[0]`. Whitespace-only
    // sub-chunks are skipped — they add no semantic signal and would later
    // be dropped by the ValidChunk filter in pipeline.rs anyway.
    let accumulate = |span: &[&str], base_line_1idx: u32, out: &mut Vec<crate::types::Chunk>| {
        let mut local_start = 0usize;
        while local_start < span.len() {
            let mut acc = String::new();
            let mut local_end = local_start;
            while local_end < span.len() && acc.len() + span[local_end].len() < max_chars {
                acc.push_str(span[local_end]);
                acc.push('\n');
                local_end += 1;
            }
            if local_end == local_start {
                // Even this one line alone doesn't fit under max_chars —
                // split the line itself into max_chars-sized (byte) pieces on
                // char boundaries instead of emitting it whole. A single
                // chunk with no byte cap can exceed Postgres's tsvector size
                // limit (observed live: a multi-MB single-line minified/
                // generated JSON file — e.g. a base64-embedded blob — blowing
                // past the ~1MB tsvector cap and failing to index).
                let line_no = base_line_1idx + local_start as u32;
                for piece in split_by_char_boundary(span[local_start], max_chars) {
                    if !piece.trim().is_empty() {
                        out.push(crate::types::Chunk {
                            id: Uuid::new_v4(),
                            repo_id: Uuid::nil(),
                            file_path: String::new(),
                            range: LineRange {
                                start: line_no,
                                end: line_no,
                            },
                            content: piece.to_string(),
                            embedding: None,
                            tier: crate::types::Tier::Tier1,
                            embedding_state: crate::types::EmbeddingState::Embedded,
                            content_hash: None,
                        });
                    }
                }
                local_start += 1;
                continue;
            }
            if !acc.trim().is_empty() {
                out.push(crate::types::Chunk {
                    id: Uuid::new_v4(),
                    repo_id: Uuid::nil(),
                    file_path: String::new(),
                    range: LineRange {
                        start: base_line_1idx + local_start as u32,
                        end: base_line_1idx + local_end as u32 - 1,
                    },
                    content: acc,
                    embedding: None,
                    // Defaults; pipeline.rs::index_file sets the real tier,
                    // embedding_state, and content_hash per file.
                    tier: crate::types::Tier::Tier1,
                    embedding_state: crate::types::EmbeddingState::Embedded,
                    content_hash: None,
                });
            }
            local_start = local_end;
        }
    };

    if symbols.is_empty() {
        accumulate(&lines, 1, &mut chunks);
        return chunks;
    }

    // Mark which lines are covered by some symbol — used to emit gap chunks
    // for module-level prose (top-of-file doc comments, `use` blocks, etc.)
    // that would otherwise be invisible to semantic search.
    let mut covered = vec![false; lines.len()];
    for sym in symbols {
        let s = (sym.range.start as usize)
            .saturating_sub(1)
            .min(lines.len());
        let e = (sym.range.end as usize).min(lines.len());
        if let Some(slice) = covered.get_mut(s..e) {
            slice.fill(true);
        }
    }

    // Emit each distinct symbol line range once. Minified files can put
    // hundreds of symbols on one line; repeating that span multiplies both
    // stored text and embedding work without adding searchable content.
    // If a symbol's body exceeds max_chars, split
    // via accumulate (the first sub-chunk inherits the symbol's start line
    // so pipeline.rs can still match symbol→chunk for the graph node).
    let mut emitted_ranges = std::collections::HashSet::new();
    for sym in symbols {
        if !emitted_ranges.insert((sym.range.start, sym.range.end)) {
            continue;
        }
        let s = (sym.range.start as usize).saturating_sub(1);
        let e = sym.range.end as usize;
        let span = lines.get(s..e.min(lines.len())).unwrap_or(&[]);
        if span.is_empty() {
            continue;
        }

        let full_content: String = span.join("\n");
        if full_content.trim().is_empty() {
            continue;
        }
        if full_content.len() <= max_chars {
            chunks.push(crate::types::Chunk {
                id: Uuid::new_v4(),
                repo_id: Uuid::nil(),
                file_path: String::new(),
                range: sym.range.clone(),
                content: full_content,
                embedding: None,
                tier: crate::types::Tier::Tier1,
                embedding_state: crate::types::EmbeddingState::Embedded,
                content_hash: None,
            });
        } else {
            accumulate(span, sym.range.start, &mut chunks);
        }
    }

    // Emit gap chunks for contiguous uncovered line ranges.
    let mut i = 0usize;
    while i < lines.len() {
        if covered[i] {
            i += 1;
            continue;
        }
        let gap_start = i;
        while i < lines.len() && !covered[i] {
            i += 1;
        }
        let gap_end = i;
        accumulate(
            &lines[gap_start..gap_end],
            (gap_start as u32) + 1,
            &mut chunks,
        );
    }

    chunks
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unresolved_call_survives_serialization_for_later_resolution() {
        let source = "fn caller() {\n    future_target();\n}\n";
        let symbols = parse_file(source, Language::Rust).unwrap();
        let candidates = extract_edge_candidates(&symbols, source, &Language::Rust);
        let stored = serde_json::to_string(&candidates).unwrap();
        let restored: Vec<ParsedEdge> = serde_json::from_str(&stored).unwrap();
        assert!(restored.iter().any(|edge| edge.to_name == "future_target"));
        let known = std::collections::HashSet::new();
        assert!(extract_edges(&symbols, source, &Language::Rust, &known).is_empty());
    }

    #[test]
    fn minified_symbols_do_not_duplicate_the_same_source_span() {
        let source: String = (0..500)
            .map(|i| format!("function f{i}(){{return 'λ';}}"))
            .collect();
        let symbols = parse_file(&source, Language::JavaScript).unwrap();
        assert_eq!(symbols.len(), 500);
        let chunks = chunk_file(&source, &symbols, 1500);
        assert_eq!(
            chunks
                .iter()
                .map(|c| c.content.as_str())
                .collect::<String>(),
            source
        );
        assert!(chunks.len() <= source.len() / 1496 + 1);
        assert!(chunks.iter().all(|c| c.content.len() <= 1500));
    }

    #[test]
    fn detect_rust_language() {
        assert_eq!(detect_language("foo.rs"), Some(Language::Rust));
    }

    #[test]
    fn detect_python_language() {
        assert_eq!(detect_language("bar.py"), Some(Language::Python));
    }

    #[test]
    fn detect_typescript_language() {
        assert_eq!(detect_language("baz.ts"), Some(Language::TypeScript));
    }

    #[test]
    fn go_extracts_functions_methods_and_calls() {
        let source = "package engine\n\n// wsSend emits a frame.\nfunc wsSend() {}\n\nfunc (r *Room) send() {\n    wsSend()\n    r.finish()\n}\n";
        let language = detect_language("engine.go").unwrap();
        let symbols = parse_file(source, language).unwrap();
        let function = symbols.iter().find(|s| s.name == "wsSend").unwrap();
        assert_eq!(function.range.start, 3);
        let method = symbols.iter().find(|s| s.name == "send").unwrap();
        let edges = extract_edge_candidates(&symbols, source, &language);
        for callee in ["wsSend", "finish"] {
            assert!(edges.iter().any(|edge| edge.from_range == method.range
                && edge.relation == StructuralRelation::Calls
                && edge.to_name == callee));
        }
    }

    #[test]
    fn expanded_languages_extract_named_declarations() {
        let examples = [
            ("sample.c", "int example(void) { return 1; }\n"),
            ("sample.cpp", "int example() { return 1; }\n"),
            (
                "Sample.java",
                "class Sample { int example() { return 1; } }\n",
            ),
            ("sample.py", "def example():\n    return 1\n"),
            ("sample.sh", "example() { echo ok; }\n"),
            (
                "Sample.cs",
                "class Sample { int example() { return 1; } }\n",
            ),
            ("sample.kt", "fun example(): Int = 1\n"),
            ("sample.swift", "func example() -> Int { return 1 }\n"),
            ("sample.rb", "def example\n  1\nend\n"),
            ("sample.php", "<?php function example() { return 1; }\n"),
            ("sample.scala", "object Sample { def example(): Int = 1 }\n"),
            ("sample.lua", "function example() return 1 end\n"),
            (
                "Sample.agda",
                "module Sample where\n\nexample : Set₁\nexample = Set\n",
            ),
            ("Sample.lean", "def exampleResult : Nat := 1\n"),
            ("Sample.v", "Definition example : nat := 1.\n"),
            ("sample.ml", "let example x = x + 1\n"),
            ("sample.mli", "val example : int -> int\n"),
            ("Sample.hs", "module Sample where\nexample x = x + 1\n"),
        ];
        for (file, source) in examples {
            let language = detect_language(file).unwrap();
            let symbols = parse_file(source, language).unwrap();
            let expected = if language == Language::Lean {
                "exampleResult"
            } else {
                "example"
            };
            assert!(
                symbols.iter().any(|symbol| symbol.name == expected),
                "{file}: {symbols:?}"
            );
        }
    }

    #[test]
    fn literate_agda_preserves_original_line() {
        let source = "# Example\n\nignore = Set\n\n```agda\nmodule Sample where\nexample : Set₁\nexample = Set\n```\n";
        let language = detect_language("Sample.lagda.md").unwrap();
        let symbols = parse_file(source, language).unwrap();
        assert!(!symbols.iter().any(|symbol| symbol.name == "ignore"));
        assert!(
            symbols.iter().any(|symbol| symbol.name == "example"
                && symbol.range.start == 7
                && symbol.range.end == 8),
            "{symbols:?}"
        );
    }

    #[test]
    fn detect_unknown_returns_none() {
        assert_eq!(detect_language("file.xyz"), None);
    }

    #[test]
    fn parse_rust_extracts_function() {
        let src = "fn hello_world() {\n    println!(\"hello\");\n}\n";
        let symbols = parse_file(src, Language::Rust).unwrap();
        assert!(symbols.iter().any(|s| s.name == "hello_world"));
    }

    #[test]
    fn doc_comment_is_part_of_symbol_chunk() {
        // A `///` doc comment + `#[attr]` directly above a fn must be part of
        // the function's own chunk — so a semantic search for what the doc
        // describes surfaces the function, not a detached gap chunk.
        let src = "\
/// Adds two numbers together.
/// Returns their sum.
#[inline]
fn add(a: i32, b: i32) -> i32 {
    a + b
}
";
        let symbols = parse_file(src, Language::Rust).unwrap();
        let add = symbols
            .iter()
            .find(|s| s.name == "add")
            .expect("add symbol");
        // Symbol range starts at the doc comment (line 1), not the fn (line 4).
        assert_eq!(
            add.range.start, 1,
            "symbol start should include leading doc/attr"
        );

        let chunks = chunk_file(src, &symbols, 512);
        let add_chunk = chunks
            .iter()
            .find(|c| c.range.start == add.range.start)
            .expect("chunk for add");
        assert!(
            add_chunk.content.contains("Adds two numbers together"),
            "doc comment must be in the symbol's chunk"
        );
        assert!(
            add_chunk.content.contains("fn add"),
            "fn body must be in the same chunk as its doc"
        );
    }

    #[test]
    fn blank_line_separates_doc_from_symbol() {
        // A comment separated by a blank line is NOT absorbed into the symbol.
        let src = "\
// unrelated standalone comment

fn foo() {
    bar();
}
";
        let symbols = parse_file(src, Language::Rust).unwrap();
        let foo = symbols
            .iter()
            .find(|s| s.name == "foo")
            .expect("foo symbol");
        // fn foo is on line 3; the comment on line 1 is separated by a blank
        // line 2, so the symbol must start at line 3, not absorb the comment.
        assert_eq!(foo.range.start, 3);
    }

    #[test]
    fn chunk_by_symbols_respects_boundaries() {
        let src = "fn a() {}\nfn b() {}\n";
        let symbols = parse_file(src, Language::Rust).unwrap();
        let chunks = chunk_file(src, &symbols, 512);
        assert!(!chunks.is_empty());
        for c in &chunks {
            assert!(c.range.is_valid());
            assert!(!c.content.is_empty());
        }
    }

    #[test]
    fn detect_jsx_is_javascript() {
        assert_eq!(detect_language("comp.jsx"), Some(Language::JavaScript));
    }

    #[test]
    fn detect_tsx_is_typescript() {
        assert_eq!(detect_language("comp.tsx"), Some(Language::TypeScript));
    }

    #[test]
    fn parse_python_extracts_function() {
        let src = "def greet(name):\n    return 'hello ' + name\n";
        let symbols = parse_file(src, Language::Python).unwrap();
        assert!(symbols.iter().any(|s| s.name == "greet"));
    }

    #[test]
    fn parse_python_extracts_class() {
        let src = "class Foo:\n    pass\n";
        let symbols = parse_file(src, Language::Python).unwrap();
        assert!(symbols.iter().any(|s| s.name == "Foo"));
    }

    #[test]
    fn chunk_empty_source_produces_no_chunks() {
        let chunks = chunk_file("", &[], 512);
        assert!(chunks.is_empty());
    }

    #[test]
    fn chunk_respects_max_chars() {
        // source with no symbols falls back to max_chars splitting
        let long_line = "x".repeat(100);
        let src = format!("{}\n{}\n{}\n", long_line, long_line, long_line);
        let chunks = chunk_file(&src, &[], 150);
        for c in &chunks {
            assert!(!c.content.is_empty());
            assert!(c.range.is_valid());
        }
    }

    use quickcheck::quickcheck;

    quickcheck! {
        fn prop_chunk_all_ranges_valid(content: String) -> bool {
            let chunks = chunk_file(&content, &[], 256);
            chunks.iter().all(|c| c.range.is_valid())
        }

        fn prop_chunk_all_content_nonempty(content: String) -> bool {
            let chunks = chunk_file(&content, &[], 256);
            chunks.iter().all(|c| !c.content.is_empty())
        }

        fn prop_detect_language_rs_always_rust(stem: String) -> quickcheck::TestResult {
            let sanitized: String = stem.chars()
                .map(|c| if c.is_alphanumeric() || c == '-' { c } else { '_' })
                .collect();
            if sanitized.is_empty() || sanitized.starts_with('.') {
                return quickcheck::TestResult::discard();
            }
            let path = format!("{}.rs", sanitized);
            quickcheck::TestResult::from_bool(detect_language(&path) == Some(Language::Rust))
        }

        fn prop_detect_language_py_always_python(stem: String) -> quickcheck::TestResult {
            let sanitized: String = stem.chars()
                .map(|c| if c.is_alphanumeric() || c == '-' { c } else { '_' })
                .collect();
            if sanitized.is_empty() || sanitized.starts_with('.') {
                return quickcheck::TestResult::discard();
            }
            let path = format!("{}.py", sanitized);
            quickcheck::TestResult::from_bool(detect_language(&path) == Some(Language::Python))
        }

        // ── DISCOVERY-ORIENTED CHUNKER INVARIANTS ──────────────────────────
        //
        // These hold regardless of input. Each violation is a real bug.
        // Catches the silent-truncation class of issue that was latent in
        // v0.1.10's chunker (oversize symbol bodies emitted as one chunk,
        // then fastembed silently truncated their tokens past 512).

        // Every chunk's content is ≤ max_chars + one line of slop.
        // (A single line longer than max_chars is still accepted as one chunk;
        // anything larger is a bug — the symbols path must split.)
        fn prop_no_chunk_grossly_exceeds_max_chars(content: String, max_chars_seed: u16) -> bool {
            let max_chars = (max_chars_seed as usize).clamp(64, 4096);
            let symbols = parse_file(&content, Language::Rust).unwrap_or_default();
            let chunks = chunk_file(&content, &symbols, max_chars);
            // The chunker is line-aligned and accumulates until the next line would push past
            // max_chars, so worst case is one chunk containing a single line that is itself
            // longer than max_chars (e.g. minified JSON). Allow generous slop for that case
            // (10x); any chunk substantially larger indicates the splitter is broken.
            chunks.iter().all(|c| c.content.len() <= max_chars * 10)
        }

        // Chunks together cover every non-empty line of the symbols' ranges
        // (the symbol-split fix must not drop any content).
        fn prop_split_symbol_preserves_coverage(seed: u16) -> bool {
            // Construct a synthetic Rust source with one oversized symbol that
            // forces the symbols-path splitter to fire. We can't synthesise
            // realistic code via quickcheck, so we build it deterministically
            // from the seed.
            let body_lines = ((seed as usize) % 80) + 40;  // 40..120 lines
            let body: Vec<String> = (0..body_lines)
                .map(|i| format!("    let var_{i} = {i} * {i};"))
                .collect();
            let src = format!("fn big() {{\n{}\n}}\n", body.join("\n"));
            let symbols = parse_file(&src, Language::Rust).unwrap();
            // Force splitting with a low max_chars.
            let chunks = chunk_file(&src, &symbols, 200);
            if chunks.is_empty() { return false; }
            // Every line of the original symbol's range must appear in
            // the concatenation of all chunks' content.
            let combined: String = chunks.iter().map(|c| c.content.as_str()).collect::<Vec<_>>().join("\n");
            (0..body_lines).all(|i| combined.contains(&format!("var_{i} = {i} * {i}")))
        }

        // Splitting is deterministic — same input → same chunks across runs.
        fn prop_chunk_deterministic(content: String) -> bool {
            let symbols = parse_file(&content, Language::Rust).unwrap_or_default();
            let a = chunk_file(&content, &symbols, 256);
            let b = chunk_file(&content, &symbols, 256);
            // Compare by range + content (IDs are random UUIDs, expected to differ).
            a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)|
                x.range.start == y.range.start
                && x.range.end == y.range.end
                && x.content == y.content
            )
        }

        // First sub-chunk of any symbol always inherits the symbol's start
        // line (pipeline.rs depends on this to link symbol→graph node).
        fn prop_symbol_first_chunk_keeps_start_line(seed: u16) -> bool {
            let body_lines = ((seed as usize) % 60) + 30;
            let body: Vec<String> = (0..body_lines)
                .map(|i| format!("    let x_{i} = {i};"))
                .collect();
            let src = format!("fn alpha() {{\n{}\n}}\nfn beta() {{\n    return 1;\n}}\n", body.join("\n"));
            let symbols = parse_file(&src, Language::Rust).unwrap();
            let chunks = chunk_file(&src, &symbols, 100);
            symbols.iter().all(|sym| {
                chunks.iter().any(|c| c.range.start == sym.range.start)
            })
        }
    }
}
