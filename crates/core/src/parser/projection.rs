//! Muninn.IndexFsm.SearchProjection. Work on a search-only view. Parsing,
//! source hashes and the file cache always see the original text.
use std::borrow::Cow;

const ENCODED: usize = 2048;
const PADDING: usize = 4096;

fn encoded(run: &[u8]) -> bool {
    if !run.len().is_multiple_of(4) {
        return false;
    }
    let body = run
        .strip_suffix(b"==")
        .or_else(|| run.strip_suffix(b"="))
        .unwrap_or(run);
    if body.contains(&b'=') {
        return false;
    }
    let mask = body.iter().fold(0u128, |mask, byte| mask | (1u128 << byte));
    mask.count_ones() >= 48
}

fn excluded(line: &str, mut drop_span: impl FnMut(usize, usize)) {
    if line.contains('\u{200b}') && line.chars().all(|c| matches!(c, ' ' | '\t' | '\u{200b}')) {
        drop_span(0, line.len());
        return;
    }
    if line.len() < ENCODED {
        return;
    }
    let bytes = line.as_bytes();
    let pipe = bytes.contains(&b'|');
    let candidate = |c: u8| c.is_ascii_alphanumeric() || matches!(c, b'+' | b'/' | b'=');
    let mut i = 0;
    while i < bytes.len() {
        if !candidate(bytes[i]) {
            i += 1;
            continue;
        }
        let start = i;
        while i < bytes.len() && candidate(bytes[i]) {
            i += 1
        }
        let run = &bytes[start..i];
        if run.len() < ENCODED {
            continue;
        }
        let left = start.checked_sub(1).map(|j| bytes[j]);
        let right = bytes.get(i).copied();
        let closes = matches!(right, Some(34 | 39));
        let quoted = closes && left == right;
        let whole = start == 0 && i == bytes.len() && run.contains(&b'+') && run.contains(&b'/');
        if (quoted || (closes && left == Some(b',')) || whole) && encoded(run) {
            drop_span(start, i);
            continue;
        }
        let field = matches!(
            (left, right),
            (Some(b'\t'), None | Some(b'\t')) | (None, Some(b'\t'))
        ) || (pipe && left == Some(b' ') && right == Some(b' '));
        if run.len() >= PADDING && (quoted || field) {
            let mut offset = start;
            for group in run.chunk_by(|a, b| a == b) {
                if group.len() >= PADDING && group[0].is_ascii_alphanumeric() {
                    drop_span(offset, offset + group.len());
                }
                offset += group.len();
            }
        }
    }
}

pub(crate) fn changes(source: &str) -> bool {
    source.lines().any(|line| {
        let mut changed = false;
        excluded(line, |_, _| changed = true);
        changed
    })
}

pub(super) fn project(source: &str) -> Cow<'_, str> {
    let mut output = String::new();
    let mut copied = 0;
    for line in source.lines() {
        let base = line.as_ptr() as usize - source.as_ptr() as usize;
        excluded(line, |start, end| {
            output.push_str(&source[copied..base + start]);
            output.push(' ');
            copied = base + end;
        });
    }
    if copied == 0 {
        return Cow::Borrowed(source);
    }
    output.push_str(&source[copied..]);
    Cow::Owned(output)
}

#[cfg(test)]
mod tests {
    use super::*;
    const ALPHABET: &str = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    #[test]
    fn protects_identifiers_digests_and_visible_literals() {
        let long = "abcdefXYZ123".repeat(500);
        for s in [
            format!("let {} = 1;", "a".repeat(5000)),
            format!("hash = '{long}'"),
            "aB3456789".repeat(500),
            format!("'{}'", &ALPHABET.repeat(32)[..2047]),
            format!("'{}=ABC'", ALPHABET.repeat(32)),
            "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789".repeat(48),
            "let word = \"a\u{200b}b\";".into(),
        ] {
            assert!(!changes(&s));
            assert_eq!(project(&s), s);
        }
    }
    #[test]
    fn projects_whole_runs_before_chunking() {
        let blob = ALPHABET.repeat(32);
        let s = format!("α(\"{blob}\");β();\r\n\u{200b}\r\n{blob}\nlast();");
        assert_eq!(project(&s), "α(\" \");β();\r\n \r\n \nlast();");
        assert!(changes(&s));
        let chunks = super::super::chunk_file(&s, &[], 16);
        assert_eq!(chunks.first().unwrap().range.start, 1);
        assert!(chunks.last().unwrap().content.contains("last();"));
        assert_eq!(chunks.last().unwrap().range.end, 4);
        assert!(chunks.iter().all(|c| !c.content.trim().is_empty()));
        assert!(super::super::chunk_file(&blob, &[], 1500).is_empty());
        assert_eq!(
            project(&format!("data:x;base64,{blob}\"")),
            "data:x;base64, \""
        );
    }
    #[test]
    fn padding_keeps_delimiters_and_adjacent_text() {
        let pad = "x".repeat(PADDING);
        assert_eq!(
            project(&format!("a| name{pad} |b\nkey\t{pad}\n'{pad}'")),
            "a| name  |b\nkey\t \n' '"
        );
        assert!(!changes(&format!("'{}'", &pad[1..])));
    }
}
