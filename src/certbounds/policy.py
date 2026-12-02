"""Venue-free and domain-safe neutral-tone policy linter (Agent Protocol Part 2, R3-03)."""

from __future__ import annotations

import hashlib
from html.parser import HTMLParser
from pathlib import Path
import re
from typing import Any, Iterable, TextIO

from certbounds.diagnostics import Diagnostic, json_pointer

VENUE_HASH_SALT = "certbounds-venue-v1:"
MIN_VENUE_NGRAM = 2
MAX_VENUE_NGRAM = 6

# §2.2.3: single-word mathematical nouns explicitly excluded from 1-gram matching
EXCLUDED_SINGLE_MATH_NOUNS = frozenset(
    {
        "quantum",
        "entropy",
        "codes",
        "designs",
        "symmetry",
        "information",
        "physics",
        "mathematics",
    }
)

_TOKEN_RE = re.compile(r"[a-z0-9]+")
_HEX64_RE = re.compile(r"^[0-9a-f]{64}$")

# §2.2.2: BibTeX & bibliographic volume/issue/page/ISSN markers
BIBTEX_ENTRY_RE = re.compile(
    r"@(?:article|inproceedings|incollection|proceedings|misc|book|phdthesis|mastersthesis|techreport|unpublished)\s*\{",
    re.IGNORECASE,
)
ISSN_RE = re.compile(r"\be?ISSN\b", re.IGNORECASE)
VOLUME_MARKER_RE = re.compile(
    r"\bvol(?:ume)?\.?\s*\d+\s*,\s*(?:no(?:\.|\b)|issue\b|pp?(?:\.|\b))",
    re.IGNORECASE,
)
COLON_VOLUME_PAGES_RE = re.compile(
    r"\b\d{1,4}\(\s*\d{1,4}\s*\)\s*:\s*(?:\d{2,7}(?:\s*[–-]\s*\d{1,7})?|\d{1,7}\s*[–-]\s*\d{1,7})\b"
)
PAGES_MARKER_RE = re.compile(r"\bpp\.?\s*\d+\s*[–-]\s*\d+\b", re.IGNORECASE)

# R3-03 + S2-01: Scoped case-insensitivity on verb prefix & allowlist; [A-Z] stays case-SENSITIVE.
VENUE_LEADIN_RE = re.compile(
    r"\b(?i:(?:published|appeared|appears|forthcoming)\s+(?:in|at)|"
    r"accepted\s+(?:in|at|to)|to\s+appear\s+(?:in|at)|"
    r"submitted\s+to|presented\s+at|published\s+by)\s+"
    r"(?:(?i:the|a|an)\s+)?"
    r"[*_\[(\"'`]*"
    r"(?!(?i:CodeTables|GitHub|Zenodo|CertBounds|Palomar|arXiv|DOI)\b)"
    r"(?!(?:(?i:Tables?|Sections?|Appendix|Appendices|Figures?|Theorems?|Lemmas?|"
    r"Propositions?|Corollar(?:y|ies)|Definitions?|Remarks?|Equations?)\b|(?i:Examples?)\s+\d)"
    r"(?!(?:\s*[0-9A-Za-z.-]+)?\s+(?i:of|in)\s+(?:(?i:the|a|an)\s+)?[*_\[(\"'`]*"
    r"(?!(?i:CodeTables|GitHub|Zenodo|CertBounds|Palomar|arXiv|DOI)\b)[A-Z]))"
    r"[A-Z]"
)
PROC_LEADIN_RE = re.compile(
    r"\b(?i:proc(?:eedings)?\.?\s+(?:of\s+)?(?:(?:the|a|an)\s+)?(?:\d+(?:st|nd|rd|th)?\s+)?)[*_\[(\"'`]*[A-Z]"
)
TRANS_LEADIN_RE = re.compile(
    r"\b(?:(?i:trans(?:actions)?\.?)\s+(?:(?i:on)\s+(?:(?i:the)\s+)?|[A-Z][a-z]+\.\s+))[*_\[(\"'`]*[A-Z]"
)
JOURNAL_LEADIN_RE = re.compile(
    r"\b(?i:journal\s+of\s+(?:the\s+)?)[*_\[(\"'`]*[A-Z]"
)

STRUCTURAL_VENUE_RULES: tuple[tuple[str, re.Pattern[str], str], ...] = (
    ("policy_bibtex_marker", BIBTEX_ENTRY_RE, "BibTeX entry marker is forbidden by venue-free policy"),
    ("policy_issn_marker", ISSN_RE, "ISSN bibliographic marker is forbidden by venue-free policy"),
    ("policy_volume_marker", VOLUME_MARKER_RE, "Volume/issue/page citation marker is forbidden by venue-free policy"),
    ("policy_volume_marker", COLON_VOLUME_PAGES_RE, "Volume(issue):pages citation marker is forbidden by venue-free policy"),
    ("policy_pages_marker", PAGES_MARKER_RE, "Page-range citation marker is forbidden by venue-free policy"),
    ("policy_venue_leadin", VENUE_LEADIN_RE, "Venue-attribution lead-in outside allowlist is forbidden"),
    ("policy_proc_leadin", PROC_LEADIN_RE, "Proceedings-of venue lead-in is forbidden"),
    ("policy_trans_leadin", TRANS_LEADIN_RE, "Transactions-on venue lead-in is forbidden"),
    ("policy_journal_leadin", JOURNAL_LEADIN_RE, "Journal-of venue lead-in is forbidden"),
)

# §2.3 + S2-01: Hard-blocked accusatory, hostile, and promotional/overclaim vocabulary
HARD_BLOCKED_VOCAB_RE = re.compile(
    r"(?:\b100%\s+(?:formally\s+)?certified\b|\b(?:"
    # Integrity / intent accusations
    r"fraud\w*|fabricat\w*|plagiari\w*|dishonest\w*|decepti\w*|hoax\w*|fake\w*|"
    r"forged|bogus|sham|misconduct|"
    # Competence / pejorative / hostile terms
    r"sloppy|careless\w*|incompetent\w*|reckless\w*|amateur(?:ish)?|"
    r"junk|garbage|trash|nonsense|absurd\w*|ridiculous\w*|useless|worthless|embarrassing|"
    r"botch\w*|blunder\w*|bungl\w*|"
    # Promotional / hype / overclaim terms
    r"breakthrough\w*|world[-\s]+record\w*|landmark|revolutionary|groundbreaking|"
    r"triumph\w*|unprecedented|zero[-\s]+solver[-\s]+trust|"
    # Overclaiming verdict verbs (falsif* excludes falsifiable/falsifiability)
    r"debunk\w*|falsif(?:y|ied|ies|ying|ication)|retract\w*"
    r")\b)",
    re.IGNORECASE,
)

# Separate refut* regex: LRAT/LPR/SAT/UNSAT/clausal ONLY exempts noun refutation(s), never transitive verbs
REFUT_RE = re.compile(r"\brefut(?:e|es|ed|ing|ations?)\b", re.IGNORECASE)
REFUT_EXEMPT_PREFIX_RE = re.compile(
    r"(?:^|[^A-Za-z0-9_])(?:lrat|lpr|sat|unsat|clausal)[\s/-]+$",
    re.IGNORECASE,
)

# §2.3 + S2-01: Context-paired Subject+Judgment regex (multiline + -ly adverbs + erred / fails completely)
SUBJECT_JUDGMENT_RE = re.compile(
    r"(?i)\b(paper|preprint|manuscript|author|authors|work|study|claim|theorem|lemma|table|result)\b"
    r"(?:[^.;]|\.(?=\S)){0,80}"
    r"\b(?:"
    r"(?:is|are|was|were|seems|appears)\s+(?:[a-z]+ly\s+){0,2}"
    r"(?:wrong|incorrect|broken|flawed|mistaken|erroneous|untrue)"
    r"|erred"
    r"|fails\s+completely"
    r")\b"
)

# §2.4: Quantified evidence anchor on DisputeEntry.diagnostic_note
DIAGNOSTIC_NOTE_ANCHOR_RE = re.compile(
    r"(sha256:[0-9a-f]{8,64}|\b(?:rank|weight|exit code)\s*(?:=|==|:)?\s*\d+\b|\b(?:UNSAT|SAT)\b|\bchecksum\s+[0-9a-f]{8,64}\b)"
)


def default_venue_hashes_path() -> Path:
    """Return the default path to checkers/venue_hashes.txt."""
    return Path(__file__).resolve().parents[2] / "checkers" / "venue_hashes.txt"


def tokenize_for_venue_hash(text: str) -> list[str]:
    """Normalize text into lowercase alphanumeric tokens for salted n-gram matching."""
    return _TOKEN_RE.findall(text.lower())


def hash_venue_phrase(phrase: str) -> str:
    """Compute the salted SHA-256 digest of a 2-to-6-token phrase.

    Raises ValueError if the normalized phrase has fewer than 2 or more than 6 tokens
    (1-grams, including single-word mathematical nouns, are strictly excluded).
    """
    tokens = tokenize_for_venue_hash(phrase)
    if len(tokens) < MIN_VENUE_NGRAM or len(tokens) > MAX_VENUE_NGRAM:
        raise ValueError(
            f"Venue hash phrases must contain between {MIN_VENUE_NGRAM} and {MAX_VENUE_NGRAM} tokens "
            f"(got {len(tokens)} token(s))."
        )
    normalized = " ".join(tokens)
    return hashlib.sha256((VENUE_HASH_SALT + normalized).encode("utf-8")).hexdigest()


def hash_phrases_stream(stdin: TextIO, stdout: TextIO) -> int:
    """Read plaintext phrases from stdin and write ONLY salted SHA-256 hex digests to stdout.

    Never echoes plaintext inputs back to stdout or stderr.
    Returns 0 on success, or 1 if any non-empty, non-comment input line fails validation.
    """
    had_error = False
    for line_no, raw_line in enumerate(stdin, 1):
        stripped = raw_line.strip()
        if not stripped or stripped.startswith("#"):
            continue
        try:
            digest = hash_venue_phrase(stripped)
        except ValueError:
            had_error = True
            raise ValueError(
                f"Input line {line_no} does not have {MIN_VENUE_NGRAM}..{MAX_VENUE_NGRAM} tokens"
            ) from None
        stdout.write(digest + "\n")
    return 1 if had_error else 0


def load_venue_hashes(path: Path | None = None) -> frozenset[str]:
    """Load lowercase 64-hex salted SHA-256 digests from venue_hashes.txt (fail-closed)."""
    target = path if path is not None else default_venue_hashes_path()
    hashes: set[str] = set()
    raw = target.read_text(encoding="utf-8")
    for line_no, line in enumerate(raw.splitlines(), 1):
        stripped = line.strip()
        if not stripped or stripped.startswith("#"):
            continue
        if not _HEX64_RE.fullmatch(stripped):
            raise ValueError(
                f"Invalid venue hash entry at {target}:{line_no} (expected 64 lowercase hex characters)"
            )
        hashes.add(stripped)
    return frozenset(hashes)


def check_diagnostic_note(
    note: str,
    display_path: str = "<diagnostic_note>",
    location: str = "/diagnostic_note",
) -> list[Diagnostic]:
    """Verify DisputeEntry.diagnostic_note carries a §2.4 quantified evidence anchor."""
    if not DIAGNOSTIC_NOTE_ANCHOR_RE.search(note):
        return [
            Diagnostic(
                display_path,
                location,
                "policy_unanchored_diagnostic_note",
                "DisputeEntry.diagnostic_note must include a quantified evidence anchor "
                "(sha256:<hex>, rank/weight/exit code <N>, UNSAT/SAT, or checksum <hex>)",
            )
        ]
    return []


def _is_exempt_refut_match(text: str, match: re.Match[str]) -> bool:
    """Only noun refutation(s) immediately preceded by LRAT/LPR/SAT/UNSAT/clausal is exempt."""
    word = match.group(0).lower()
    if not word.startswith("refutation"):
        return False
    prefix = text[: match.start()]
    return bool(REFUT_EXEMPT_PREFIX_RE.search(prefix))


def lint_text(
    text: str,
    *,
    display_path: str = "<text>",
    location: str = "1",
    venue_hashes: frozenset[str] = frozenset(),
    check_structural_and_tone: bool = True,
) -> list[Diagnostic]:
    """Run venue-free and neutral-tone policy checks on a single text string."""
    diagnostics: list[Diagnostic] = []

    if check_structural_and_tone:
        for code, pattern, message in STRUCTURAL_VENUE_RULES:
            for match in pattern.finditer(text):
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        location,
                        code,
                        f"{message}: matched {match.group(0)!r}",
                    )
                )

        for match in HARD_BLOCKED_VOCAB_RE.finditer(text):
            diagnostics.append(
                Diagnostic(
                    display_path,
                    location,
                    "policy_accusatory_vocab",
                    f"Blocked non-neutral vocabulary matched {match.group(0)!r}",
                )
            )

        for match in REFUT_RE.finditer(text):
            if not _is_exempt_refut_match(text, match):
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        location,
                        "policy_accusatory_vocab",
                        f"Blocked overclaiming verdict verb matched {match.group(0)!r} "
                        "(only noun 'refutation(s)' immediately after LRAT/LPR/SAT/UNSAT/clausal is allowed)",
                    )
                )

        for match in SUBJECT_JUDGMENT_RE.finditer(text):
            diagnostics.append(
                Diagnostic(
                    display_path,
                    location,
                    "policy_subject_judgment",
                    f"Non-neutral subject+judgment phrasing matched {match.group(0)!r}",
                )
            )

    if venue_hashes:
        tokens = tokenize_for_venue_hash(text)
        num_tokens = len(tokens)
        seen_digests: set[str] = set()
        for width in range(MIN_VENUE_NGRAM, min(MAX_VENUE_NGRAM, num_tokens) + 1):
            for start in range(0, num_tokens - width + 1):
                ngram = " ".join(tokens[start : start + width])
                digest = hashlib.sha256((VENUE_HASH_SALT + ngram).encode("utf-8")).hexdigest()
                if digest in venue_hashes and digest not in seen_digests:
                    seen_digests.add(digest)
                    diagnostics.append(
                        Diagnostic(
                            display_path,
                            location,
                            "policy_venue_hash",
                            f"Matched blocked salted venue n-gram hash sha256:{digest[:12]}... ({width}-gram)",
                        )
                    )

    return diagnostics


def lint_markdown_text(
    text: str,
    *,
    display_path: str,
    venue_hashes: frozenset[str] = frozenset(),
    check_structural_and_tone: bool = True,
) -> list[Diagnostic]:
    """Lint Markdown or plain-text documents, reporting 1-based line numbers."""
    diagnostics: list[Diagnostic] = []

    def _line_of(offset: int) -> str:
        return str(text.count("\n", 0, offset) + 1)

    if check_structural_and_tone:
        for code, pattern, message in STRUCTURAL_VENUE_RULES:
            for match in pattern.finditer(text):
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        _line_of(match.start()),
                        code,
                        f"{message}: matched {match.group(0)!r}",
                    )
                )

        for match in HARD_BLOCKED_VOCAB_RE.finditer(text):
            diagnostics.append(
                Diagnostic(
                    display_path,
                    _line_of(match.start()),
                    "policy_accusatory_vocab",
                    f"Blocked non-neutral vocabulary matched {match.group(0)!r}",
                )
            )

        for match in REFUT_RE.finditer(text):
            if not _is_exempt_refut_match(text, match):
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        _line_of(match.start()),
                        "policy_accusatory_vocab",
                        f"Blocked overclaiming verdict verb matched {match.group(0)!r} "
                        "(only noun 'refutation(s)' immediately after LRAT/LPR/SAT/UNSAT/clausal is allowed)",
                    )
                )

        for match in SUBJECT_JUDGMENT_RE.finditer(text):
            diagnostics.append(
                Diagnostic(
                    display_path,
                    _line_of(match.start()),
                    "policy_subject_judgment",
                    f"Non-neutral subject+judgment phrasing matched {match.group(0)!r}",
                )
            )

    if venue_hashes:
        token_with_line: list[tuple[str, int]] = []
        for line_no, line in enumerate(text.splitlines(), 1):
            for tok in tokenize_for_venue_hash(line):
                token_with_line.append((tok, line_no))

        seen_line_digests: set[tuple[int, str]] = set()
        total = len(token_with_line)
        for width in range(MIN_VENUE_NGRAM, min(MAX_VENUE_NGRAM, total) + 1):
            for start in range(0, total - width + 1):
                first_line = token_with_line[start][1]
                ngram = " ".join(tok for tok, _ in token_with_line[start : start + width])
                digest = hashlib.sha256((VENUE_HASH_SALT + ngram).encode("utf-8")).hexdigest()
                if digest in venue_hashes:
                    msg = f"Matched blocked salted venue n-gram hash sha256:{digest[:12]}... ({width}-gram)"
                    key = (first_line, msg)
                    if key not in seen_line_digests:
                        seen_line_digests.add(key)
                        diagnostics.append(
                            Diagnostic(display_path, str(first_line), "policy_venue_hash", msg)
                        )

    return diagnostics


def _extract_yaml_line_comment(line: str) -> str | None:
    """Extract an unquoted `#` comment from a single YAML line, or None if absent.

    In YAML 1.2, `#` introduces a comment only outside `'...'` and `"..."` scalars
    when at column 0 or preceded by space/tab (`doi:...#frag` is not a comment).
    """
    in_single = False
    in_double = False
    i = 0
    n = len(line)
    while i < n:
        ch = line[i]
        if in_single:
            if ch == "'":
                if i + 1 < n and line[i + 1] == "'":
                    i += 2
                    continue
                in_single = False
        elif in_double:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_double = False
        else:
            if ch == "'":
                in_single = True
            elif ch == '"':
                in_double = True
            elif ch == "#" and (i == 0 or line[i - 1] in (" ", "\t")):
                return line[i + 1 :]
        i += 1
    return None


def lint_yaml_comments(
    text: str,
    *,
    display_path: str,
    venue_hashes: frozenset[str] = frozenset(),
    check_structural_and_tone: bool = True,
) -> list[Diagnostic]:
    """Lint raw `#` comment blocks in YAML/CFF text, preserving 1-based line numbers."""
    diagnostics: list[Diagnostic] = []
    block_lines: list[str] = []
    block_start_line = 1

    def _flush_block() -> None:
        if not block_lines:
            return
        block_text = "\n".join(block_lines)
        for d in lint_markdown_text(
            block_text,
            display_path=display_path,
            venue_hashes=venue_hashes,
            check_structural_and_tone=check_structural_and_tone,
        ):
            rel_line = int(d.location) if d.location.isdigit() else 1
            diagnostics.append(
                Diagnostic(
                    display_path,
                    str(block_start_line + rel_line - 1),
                    d.code,
                    d.message,
                )
            )
        block_lines.clear()

    for line_no, raw_line in enumerate(text.splitlines(), 1):
        comment = _extract_yaml_line_comment(raw_line)
        if comment is not None:
            if not block_lines:
                block_start_line = line_no
            block_lines.append(comment)
        else:
            _flush_block()
    _flush_block()
    return diagnostics


def _iter_json_strings(
    node: Any, path_parts: tuple[str | int, ...] = ()
) -> Iterable[tuple[tuple[str | int, ...], str, bool]]:
    if isinstance(node, str):
        yield path_parts, node, False
    elif isinstance(node, dict):
        for key, value in node.items():
            key_str = str(key)
            yield path_parts + (key_str,), key_str, True
            yield from _iter_json_strings(value, path_parts + (key_str,))
    elif isinstance(node, list):
        for idx, value in enumerate(node):
            yield from _iter_json_strings(value, path_parts + (idx,))


def lint_record_policy(
    data: Any,
    *,
    display_path: str,
    venue_hashes: frozenset[str] = frozenset(),
) -> list[Diagnostic]:
    """Lint all dict keys and string values in a parsed YAML/JSON record plus DisputeEntry.diagnostic_note."""
    diagnostics: list[Diagnostic] = []
    for parts, value, is_key in _iter_json_strings(data):
        ptr = json_pointer(parts)
        location = f"{ptr}<key>" if is_key else ptr
        diagnostics.extend(
            lint_text(
                value,
                display_path=display_path,
                location=location,
                venue_hashes=venue_hashes,
            )
        )
        if (
            not is_key
            and len(parts) >= 3
            and parts[-3] == "disputes"
            and parts[-1] == "diagnostic_note"
        ):
            diagnostics.extend(check_diagnostic_note(value, display_path=display_path, location=ptr))
    return diagnostics


_HTML_BLOCK_TAGS = frozenset(
    {
        "address",
        "article",
        "aside",
        "blockquote",
        "br",
        "caption",
        "changefreq",
        "dd",
        "defs",
        "desc",
        "details",
        "div",
        "dl",
        "dt",
        "figcaption",
        "figure",
        "footer",
        "g",
        "h1",
        "h2",
        "h3",
        "h4",
        "h5",
        "h6",
        "header",
        "hr",
        "lastmod",
        "li",
        "loc",
        "main",
        "nav",
        "ol",
        "option",
        "p",
        "pre",
        "priority",
        "section",
        "summary",
        "svg",
        "table",
        "tbody",
        "td",
        "text",
        "tfoot",
        "th",
        "thead",
        "title",
        "tr",
        "tspan",
        "ul",
        "url",
        "urlset",
    }
)


class _HtmlPolicyTextExtractor(HTMLParser):
    """Extract visible text, all attribute values (preserving duplicates), comments, and inline script/style."""

    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.visible_parts: list[str] = []
        self.attr_entries: list[tuple[int, str]] = []
        self.comment_entries: list[tuple[int, str]] = []
        self.embedded_entries: list[tuple[int, str]] = []
        self.pi_entries: list[tuple[int, str]] = []
        self.decl_entries: list[tuple[int, str]] = []
        self._embedded_depth = 0

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        tag_l = tag.lower()
        line_no = self.getpos()[0]
        if tag_l in ("script", "style"):
            self._embedded_depth += 1
            self.visible_parts.append("\n")
        elif tag_l in _HTML_BLOCK_TAGS:
            self.visible_parts.append("\n")

        for _key, value in attrs:
            if value is not None and value.strip():
                self.attr_entries.append((line_no, value))

    def handle_endtag(self, tag: str) -> None:
        tag_l = tag.lower()
        if tag_l in ("script", "style"):
            if self._embedded_depth > 0:
                self._embedded_depth -= 1
            self.visible_parts.append("\n")
        elif tag_l in _HTML_BLOCK_TAGS:
            self.visible_parts.append("\n")

    def handle_data(self, data: str) -> None:
        if self._embedded_depth > 0:
            if data.strip():
                self.embedded_entries.append((self.getpos()[0], data))
            return
        self.visible_parts.append(data)

    def handle_comment(self, data: str) -> None:
        if data.strip():
            self.comment_entries.append((self.getpos()[0], data))

    def handle_pi(self, data: str) -> None:
        if data.strip():
            self.pi_entries.append((self.getpos()[0], data))

    def unknown_decl(self, data: str) -> None:
        payload = data
        if payload.upper().startswith("CDATA["):
            payload = payload[6:]
        if payload.strip():
            self.decl_entries.append((self.getpos()[0], payload))


def extract_html_text(html_text: str) -> str:
    """Extract normalized visible text from an HTML/SVG document for policy scanning."""
    parser = _HtmlPolicyTextExtractor()
    parser.feed(html_text)
    parser.close()
    return "".join(parser.visible_parts)


def lint_html_text(
    html_text: str,
    *,
    display_path: str,
    venue_hashes: frozenset[str] = frozenset(),
    check_structural_and_tone: bool = True,
) -> list[Diagnostic]:
    """Run full venue-free and neutral-tone policy checks on an HTML or SVG document.

    Scans extracted visible text (with entities decoded), all HTML/SVG attribute values
    (including data-* and duplicate attributes), comments, and any inline script/style blocks.
    """
    parser = _HtmlPolicyTextExtractor()
    parser.feed(html_text)
    parser.close()

    diagnostics: list[Diagnostic] = []
    visible = "".join(parser.visible_parts)
    if visible.strip():
        diagnostics.extend(
            lint_markdown_text(
                visible,
                display_path=display_path,
                venue_hashes=venue_hashes,
                check_structural_and_tone=check_structural_and_tone,
            )
        )

    for line_no, attr_val in parser.attr_entries:
        diagnostics.extend(
            lint_text(
                attr_val,
                display_path=display_path,
                location=str(line_no),
                venue_hashes=venue_hashes,
                check_structural_and_tone=check_structural_and_tone,
            )
        )

    for line_no, comment_val in parser.comment_entries:
        diagnostics.extend(
            lint_text(
                comment_val,
                display_path=display_path,
                location=str(line_no),
                venue_hashes=venue_hashes,
                check_structural_and_tone=check_structural_and_tone,
            )
        )

    for line_no, embedded_val in parser.embedded_entries:
        diagnostics.extend(
            lint_text(
                embedded_val,
                display_path=display_path,
                location=str(line_no),
                venue_hashes=venue_hashes,
                check_structural_and_tone=check_structural_and_tone,
            )
        )

    for line_no, pi_val in parser.pi_entries:
        diagnostics.extend(
            lint_text(
                pi_val,
                display_path=display_path,
                location=str(line_no),
                venue_hashes=venue_hashes,
                check_structural_and_tone=check_structural_and_tone,
            )
        )

    for line_no, decl_val in parser.decl_entries:
        diagnostics.extend(
            lint_text(
                decl_val,
                display_path=display_path,
                location=str(line_no),
                venue_hashes=venue_hashes,
                check_structural_and_tone=check_structural_and_tone,
            )
        )

    return diagnostics
