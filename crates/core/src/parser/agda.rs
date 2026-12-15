use super::{agda_code, first_name_text, named_child_of_kind, AgdaScope, ParsedEdge, ParsedSymbol};
use crate::types::{LineRange, StructuralRelation, SymbolKind};
use anyhow::{Context, Result};
use std::collections::{HashMap, HashSet};
use tree_sitter::Node;

pub(super) fn analyse(
    source: &str,
    with_edges: bool,
) -> Result<(Vec<ParsedSymbol>, Vec<ParsedEdge>)> {
    let literate = agda_code(source);
    let source = literate.as_deref().unwrap_or(source);
    let tree = parse(source)?;
    let lines = SourceLines::new(source);
    let declarations = Declarations::collect(tree.root_node(), source, &lines);
    let edges = if with_edges {
        collect_edges(tree.root_node(), source, &lines, &declarations)
    } else {
        Vec::new()
    };
    Ok((declarations.symbols, edges))
}

pub(super) fn edges(source: &str) -> Vec<ParsedEdge> {
    analyse(source, true)
        .map(|(_, edges)| edges)
        .unwrap_or_default()
}

fn parse(source: &str) -> Result<tree_sitter::Tree> {
    let mut parser = tree_sitter::Parser::new();
    parser.set_language(&tree_sitter_agda::LANGUAGE.into())?;
    parser
        .parse(source.as_bytes(), None)
        .context("Agda source parsing failed")
}

struct SourceLines(Vec<usize>);

impl SourceLines {
    fn new(source: &str) -> Self {
        Self(
            std::iter::once(0)
                .chain(source.match_indices('\n').map(|(index, _)| index + 1))
                .collect(),
        )
    }

    fn line_at(&self, byte: usize) -> u32 {
        self.0.partition_point(|start| *start <= byte) as u32
    }
}

fn text<'a>(node: Node<'_>, source: &'a str) -> &'a str {
    node.utf8_text(source.as_bytes()).unwrap_or_default()
}

fn module_name<'a>(node: Node<'_>, source: &'a str) -> Option<&'a str> {
    named_child_of_kind(node, "module_name")
        .map(|name| text(name, source))
        .filter(|name| !name.is_empty() && *name != "_")
}

#[derive(Default)]
struct DeclarationScope<'a> {
    named: HashMap<&'a str, usize>,
    clause_owner: Option<usize>,
}

#[derive(Default)]
struct Declarations {
    symbols: Vec<ParsedSymbol>,
    clause_owners: HashMap<usize, usize>,
}

impl Declarations {
    fn collect(root: Node<'_>, source: &str, lines: &SourceLines) -> Self {
        let mut declarations = Self::default();
        declarations.visit(root, source, lines, &mut DeclarationScope::default());
        declarations
    }

    fn visit<'a>(
        &mut self,
        node: Node<'_>,
        source: &'a str,
        lines: &SourceLines,
        scope: &mut DeclarationScope<'a>,
    ) {
        let start = lines.line_at(node.start_byte());
        match node.kind() {
            "module" => {
                if let Some(name) = module_name(node, source) {
                    self.symbols.push(ParsedSymbol {
                        name: name.to_owned(),
                        kind: SymbolKind::Module,
                        range: LineRange { start, end: start },
                    });
                }
                scope.clause_owner = None;
                self.children(node, source, lines, &mut DeclarationScope::default());
            }
            "function" => {
                let Some(lhs) = named_child_of_kind(node, "lhs") else {
                    return;
                };
                let owner = if is_continuation(lhs, source) {
                    scope.clause_owner
                } else {
                    let end = lines.line_at(node.end_byte());
                    let owner = first_name_text(lhs, source).map(|name| {
                        *scope.named.entry(name).or_insert_with(|| {
                            let index = self.symbols.len();
                            self.symbols.push(ParsedSymbol {
                                name: name.to_owned(),
                                kind: SymbolKind::Function,
                                range: LineRange { start, end },
                            });
                            index
                        })
                    });
                    let signature = named_child_of_kind(lhs, "function_name").is_some();
                    scope.clause_owner = if signature { None } else { owner };
                    owner
                };
                if let Some(owner) = owner {
                    self.clause_owners.insert(node.id(), owner);
                    let range = &mut self.symbols[owner].range;
                    range.end = range.end.max(lines.line_at(node.end_byte()));
                }
                if let Some(where_clause) = named_child_of_kind(node, "where") {
                    self.children(
                        where_clause,
                        source,
                        lines,
                        &mut DeclarationScope::default(),
                    );
                }
            }
            "record" => {
                scope.clause_owner = None;
                self.children(node, source, lines, &mut DeclarationScope::default());
            }
            _ => self.children(node, source, lines, scope),
        }
    }

    fn children<'a>(
        &mut self,
        node: Node<'_>,
        source: &'a str,
        lines: &SourceLines,
        scope: &mut DeclarationScope<'a>,
    ) {
        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            self.visit(child, source, lines, scope);
        }
    }
}

fn is_continuation(lhs: Node<'_>, source: &str) -> bool {
    let spelling = text(lhs, source).trim_start();
    ["...", "…"].iter().any(|ellipsis| {
        spelling.strip_prefix(ellipsis).is_some_and(|rest| {
            rest.is_empty() || rest.starts_with(|ch: char| ch.is_whitespace() || ch == '|')
        })
    })
}

#[derive(Clone)]
struct Import<'a> {
    name: &'a str,
    alias: Option<&'a str>,
    open: bool,
    using: Option<HashSet<&'a str>>,
    hiding: HashSet<&'a str>,
    renamed: HashMap<&'a str, &'a str>,
}

impl<'a> Import<'a> {
    fn reference(&self, visible: &'a str) -> Option<&'a str> {
        if let Some(&original) = self.renamed.get(visible) {
            return Some(original);
        }
        (self
            .using
            .as_ref()
            .is_none_or(|using| using.contains(visible))
            && !self.hiding.contains(visible)
            && !self.renamed.values().any(|&original| original == visible))
        .then_some(visible)
    }

    fn from_node(node: Node<'_>, source: &'a str) -> Option<Self> {
        let (decl, open) = match node.kind() {
            "import" => (node, false),
            "open" => (named_child_of_kind(node, "import")?, true),
            _ => return None,
        };
        let name_node = named_child_of_kind(decl, "module_name")?;
        let name = module_name(decl, source)?;
        let mut words = source
            .get(name_node.end_byte()..)?
            .lines()
            .next()
            .unwrap_or_default()
            .split_whitespace();
        let alias = (words.next() == Some("as")).then(|| words.next()).flatten();
        let mut import = Self {
            name,
            alias,
            open,
            using: None,
            hiding: HashSet::new(),
            renamed: HashMap::new(),
        };
        import.directives(node, source);
        Some(import)
    }

    fn directives(&mut self, node: Node<'_>, source: &'a str) {
        let mut cursor = node.walk();
        for directive in node
            .named_children(&mut cursor)
            .filter(|node| node.kind() == "import_directive")
        {
            let mut cursor = directive.walk();
            let items = directive.named_children(&mut cursor);
            match directive.child(0).map(|token| token.kind()) {
                Some("using") => {
                    self.using = Some(
                        items
                            .filter(|item| item.kind() == "id")
                            .map(|item| text(item, source))
                            .collect(),
                    )
                }
                Some("hiding") => self.hiding.extend(
                    items
                        .filter(|item| item.kind() == "id")
                        .map(|item| text(item, source)),
                ),
                Some("renaming") => {
                    for item in items.filter(|item| item.kind() == "renaming") {
                        if let (Some(old), Some(new)) = (item.named_child(0), item.named_child(1)) {
                            self.renamed.insert(text(new, source), text(old, source));
                        }
                    }
                }
                _ => {}
            }
        }
    }
}

#[derive(Clone, Default)]
struct Scope<'a> {
    imports: Vec<Import<'a>>,
    module: Option<&'a ParsedSymbol>,
}

struct Graph<'a> {
    source: &'a str,
    lines: &'a SourceLines,
    declarations: &'a Declarations,
    modules_by_line: HashMap<u32, &'a ParsedSymbol>,
    file_module: Option<&'a ParsedSymbol>,
    local_names: HashSet<&'a str>,
    edges: Vec<ParsedEdge>,
    seen: HashSet<(u32, String, AgdaScope)>,
}

fn collect_edges(
    root: Node<'_>,
    source: &str,
    lines: &SourceLines,
    declarations: &Declarations,
) -> Vec<ParsedEdge> {
    let symbols = &declarations.symbols;
    let modules = symbols
        .iter()
        .filter(|symbol| symbol.kind == SymbolKind::Module);
    let mut graph = Graph {
        source,
        lines,
        declarations,
        modules_by_line: modules
            .clone()
            .map(|symbol| (symbol.range.start, symbol))
            .collect(),
        file_module: modules.into_iter().next(),
        local_names: symbols
            .iter()
            .filter(|symbol| symbol.kind == SymbolKind::Function)
            .map(|symbol| symbol.name.as_str())
            .collect(),
        edges: Vec::new(),
        seen: HashSet::new(),
    };
    graph.walk(root, &mut Scope::default());
    graph.edges
}

impl<'a> Graph<'a> {
    fn walk(&mut self, node: Node<'_>, scope: &mut Scope<'a>) {
        if let Some(import) = Import::from_node(node, self.source) {
            if let Some(module) = scope.module.or(self.file_module) {
                self.edges.push(ParsedEdge {
                    from_range: module.range.clone(),
                    to_name: import.name.to_owned(),
                    relation: StructuralRelation::Imports,
                    agda_scope: None,
                });
            }
            scope.imports.push(import);
            return;
        }
        if node.kind() == "open" {
            if let Some(name) = module_name(node, self.source) {
                if let Some(import) = scope
                    .imports
                    .iter()
                    .rev()
                    .find(|import| import.name == name || import.alias == Some(name))
                {
                    let mut opened = import.clone();
                    opened.open = true;
                    opened.directives(node, self.source);
                    scope.imports.push(opened);
                }
            }
            return;
        }
        if node.kind() == "module" {
            if let Some(&symbol) = self
                .modules_by_line
                .get(&self.lines.line_at(node.start_byte()))
            {
                let mut cursor = node.walk();
                let has_body = node.named_children(&mut cursor).any(|child| {
                    !matches!(
                        child.kind(),
                        "module_name" | "typed_binding" | "untyped_binding"
                    )
                });
                if has_body {
                    let mut nested = scope.clone();
                    nested.module = Some(symbol);
                    self.walk_children(node, &mut nested);
                } else {
                    scope.module = Some(symbol);
                }
                return;
            }
        }
        if node.kind() == "function" {
            if let Some(&owner) = self.declarations.clause_owners.get(&node.id()) {
                let symbol = &self.declarations.symbols[owner];
                self.function(node, symbol, scope);
            }
            if let Some(where_clause) = named_child_of_kind(node, "where") {
                self.walk(where_clause, &mut scope.clone());
            }
            return;
        }
        self.walk_children(node, scope);
    }

    fn walk_children(&mut self, node: Node<'_>, scope: &mut Scope<'a>) {
        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            self.walk(child, scope);
        }
    }

    fn function(&mut self, node: Node<'_>, symbol: &ParsedSymbol, scope: &Scope<'a>) {
        let mut bound = HashSet::new();
        if let Some(lhs) = named_child_of_kind(node, "lhs") {
            let mut cursor = lhs.walk();
            for argument in lhs
                .named_children(&mut cursor)
                .skip(1)
                .filter(|node| node.kind() == "atom")
            {
                if let Some(name) = named_child_of_kind(argument, "qid") {
                    bound.insert(text(name, self.source));
                }
            }
            if let Some(expressions) = named_child_of_kind(lhs, "with_expressions") {
                self.references(expressions, symbol, scope, &bound);
            }
        }
        if let Some(rhs) = named_child_of_kind(node, "rhs") {
            self.references(rhs, symbol, scope, &bound);
        }
    }

    fn references(
        &mut self,
        node: Node<'_>,
        symbol: &ParsedSymbol,
        scope: &Scope<'a>,
        bound: &HashSet<&str>,
    ) {
        if node.kind() == "qid" {
            let visible = text(node, self.source);
            if bound.contains(visible) || visible == symbol.name {
                return;
            }
            if let Some((qualifier, name)) = visible.rsplit_once('.') {
                let mut modules: Vec<_> = scope
                    .imports
                    .iter()
                    .filter(|import| import.name == qualifier || import.alias == Some(qualifier))
                    .map(|import| import.name.to_owned())
                    .collect();
                if scope.module.is_some_and(|module| module.name == qualifier) {
                    modules.push(qualifier.to_owned());
                }
                self.reference(symbol, name, false, modules);
            } else if self.local_names.contains(visible) {
                self.reference(symbol, visible, true, Vec::new());
            } else {
                let mut targets: HashMap<&str, Vec<String>> = HashMap::new();
                for import in scope.imports.iter().filter(|import| import.open) {
                    if let Some(original) = import.reference(visible) {
                        targets
                            .entry(original)
                            .or_default()
                            .push(import.name.to_owned());
                    }
                }
                for (name, modules) in targets {
                    self.reference(symbol, name, false, modules);
                }
            }
            return;
        }
        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            self.references(child, symbol, scope, bound);
        }
    }

    fn reference(
        &mut self,
        from: &ParsedSymbol,
        name: &str,
        local: bool,
        mut modules: Vec<String>,
    ) {
        if !local && modules.is_empty() {
            return;
        }
        modules.sort_unstable();
        modules.dedup();
        let scope = AgdaScope { local, modules };
        if self
            .seen
            .insert((from.range.start, name.to_owned(), scope.clone()))
        {
            self.edges.push(ParsedEdge {
                from_range: LineRange {
                    start: from.range.start,
                    end: from.range.end,
                },
                to_name: name.to_owned(),
                relation: StructuralRelation::Calls,
                agda_scope: Some(scope),
            });
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn indented_with_keeps_its_clause_and_original_lines() {
        let source = "module Example where\n\nproof x -- a comment after the clause head\n  {- layout comment -}\n  with x\n... | true = helper x\n... | false = helper x\nnext = helper true\nhelper x = x\n";
        let (symbols, edges) = analyse(source, true).unwrap();
        let positions: Vec<_> = symbols
            .iter()
            .map(|symbol| (symbol.name.as_str(), symbol.range.start, symbol.range.end))
            .collect();
        assert_eq!(
            positions,
            [
                ("Example", 1, 1),
                ("proof", 3, 7),
                ("next", 8, 8),
                ("helper", 9, 9)
            ]
        );
        assert!(edges
            .iter()
            .any(|edge| edge.to_name == "helper" && edge.from_range.start == 3));
    }

    #[test]
    fn reads_signatures_and_bodies_with_module_scope() {
        let source = "module Example where\n\nopen import A using (fromA)\nopen import B hiding (hidden) renaming (original to renamed)\nimport C\n\nlocal : fromA x → hidden x\nlocal x = renamed (C.qualified x)\nshadow fromA = fromA\n";
        let (symbols, edges) = analyse(source, true).unwrap();
        let names = |line| {
            edges
                .iter()
                .filter_map(move |edge| {
                    (edge.from_range.start == line)
                        .then_some((edge.to_name.as_str(), edge.agda_scope.as_ref()))
                })
                .collect::<HashMap<_, _>>()
        };
        let declaration = names(7);
        assert_eq!(declaration["fromA"].unwrap().modules, ["A", "B"]);
        assert!(!declaration.contains_key("hidden"));
        assert_eq!(declaration["original"].unwrap().modules, ["B"]);
        assert_eq!(declaration["qualified"].unwrap().modules, ["C"]);
        assert!(names(8).is_empty());
        assert!(names(9).is_empty());
        assert!(symbols
            .iter()
            .any(|symbol| symbol.name == "Example" && symbol.kind == SymbolKind::Module));
        assert_eq!(
            edges
                .iter()
                .filter(|edge| edge.relation == StructuralRelation::Imports)
                .count(),
            3
        );
    }

    #[test]
    fn groups_with_clauses_and_attributes_imports_before_the_module() {
        let source = "open import Prelude using (check)\nmodule Example where\n\nrun : Bool → Bool\nrun x with x\n... | true = check true\n… | false = check false\n";
        let (symbols, edges) = analyse(source, true).unwrap();
        assert_eq!(
            symbols
                .iter()
                .map(|symbol| symbol.name.as_str())
                .collect::<Vec<_>>(),
            ["Example", "run"]
        );
        let run = &symbols[1];
        assert_eq!((run.range.start, run.range.end), (4, 7));
        let calls: Vec<_> = edges
            .iter()
            .filter(|edge| edge.relation == StructuralRelation::Calls && edge.to_name == "check")
            .collect();
        assert_eq!(calls.len(), 1);
        assert_eq!(calls[0].from_range.start, 4);
        assert!(edges
            .iter()
            .any(|edge| edge.relation == StructuralRelation::Imports
                && edge.from_range.start == 2
                && edge.to_name == "Prelude"));
    }
}
