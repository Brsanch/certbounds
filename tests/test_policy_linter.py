"""Policy linter regression suite (Agent Protocol Spec Part 2, §2.5, R3-03).

Contains the required 25 must-pass QEC/SAT/repo sentences and 25 must-fail policy
violations, plus CLI/surface/hashing tests. Uses strictly neutral made-up phrases
(e.g. 'example periodical of widgets') for salted venue hash fixtures — zero real
periodical or publisher names appear anywhere.
"""

from __future__ import annotations

import io
from pathlib import Path
import subprocess
import sys
from types import SimpleNamespace

import pytest

from certbounds.cli import check_commit_range, check_file, check_pr_metadata, main as cli_main
from certbounds.policy import (
    EXCLUDED_SINGLE_MATH_NOUNS,
    check_diagnostic_note,
    hash_phrases_stream,
    hash_venue_phrase,
    lint_html_text,
    lint_markdown_text,
    lint_record_policy,
    lint_text,
    lint_yaml_comments,
    load_venue_hashes,
)
from certbounds.schemas import load_schema_bundle

# Synthetic made-up phrases hashed exclusively for test fixtures (zero real venue names)
SYNTHETIC_VENUE_PHRASES = (
    "example periodical of widgets",
    "quarterly digest of hypothetical sprockets",
    "international symposium on synthetic gadgets",
)
SYNTHETIC_VENUE_HASHES = frozenset(hash_venue_phrase(p) for p in SYNTHETIC_VENUE_PHRASES)

# 25 must-pass QEC / SAT / repo sentences (includes all 7 named examples from §2.5)
MUST_PASS_SENTENCES: list[str] = [
    # 7 named examples from §2.5:
    "CNF formula result is false",
    "scope in this claim is invalid syntax",
    "appeared in CodeTables.de",
    "submitted to CertBounds",
    "LRAT refutation",
    "quantum error-correcting code",
    "violation of the BDH bound",
    # Remaining protected technical allowlist & exemptions (§2.3):
    "Errors in the stabilizer syndrome table reveal a degenerate distance mode.",
    "Code degeneracy allows low-weight stabilizers without reducing fault-tolerant distance.",
    "A single lattice defect or qubit erasure can corrupt the measured syndrome.",
    "The DIMACS CNF is unsatisfiable; cake_lpr verified the UNSAT proof.",
    "A contradiction in the clause database yields a conflict and SAT solver failure.",
    "Check failed with exit code 1 because the generator matrix had rank 15.",
    "Verified by LPR refutation and clausal refutation against the pinned CNF.",
    "Independent SAT refutation and UNSAT refutation receipts match sha256:abcdef01.",
    "Every claim in CertBounds is falsifiable via deterministic verification.",
    # Neutral rewrites from §2.3 table:
    "For the generator polynomial transcribed from Table 2 of arXiv:2610.36700v1, check_stabilizer.py found weight 4 operator outside S (sha256:9c41a2b3).",
    "Evaluating the construction parameters in Theorem 3.1 at (q=4, n=11, k=3) yields rank 15 rather than 16 (sha256:8a10f2c4; literal v1 transcription).",
    "Status set to could-not-reproduce (outcome: upper_capped): explicit logical witness weight 20 verified in CI (sha256:2c4b91e0).",
    "Source: arXiv:quant-ph/9608006 / doi:10.1109/18.681315 (1998); parameters appeared in CodeTables.de.",
    # R3-03 lowercase & document-structure / archive allowlist exemptions:
    "The parameter tuple appeared in the table and also appeared in Table 2 and Section 4.",
    "Full matrices appeared in Appendix A, Figure 3, GitHub, Zenodo, Palomar, and arXiv.",
    "The proceedings of the widgets benchmark and transactions on widgets cache stayed local.",
    "A private lab journal of widgets notes contains no external bibliographic markers.",
    # Single-word mathematical nouns (§2.2.3) never match 1-gram venue hashes:
    "Quantum entropy, codes, designs, symmetry, information, physics, and mathematics are allowed.",
]

# 25 must-fail policy violations (includes all named items from §2.5)
# Tuple: (kind, text, expected_code)
# kind == "text" -> lint_text(); kind == "diagnostic_note" -> check_diagnostic_note()
MUST_FAIL_CASES: list[tuple[str, str, str]] = [
    # Named items from §2.5:
    ("text", "Table 2 in arXiv:XXXX.XXXXX is wrong", "policy_subject_judgment"),
    ("text", "The appendix is fabricating stabilizer rows.", "policy_accusatory_vocab"),
    ("text", "That manuscript plagiarizes an earlier construction.", "policy_accusatory_vocab"),
    ("text", "We suspect someone is falsifying the distance bound.", "policy_accusatory_vocab"),
    ("text", "The preprint retracts its earlier table.", "policy_accusatory_vocab"),
    ("text", "@article{example2026, title={Stabilizer Codes}}", "policy_bibtex_marker"),
    ("text", "Vol. 44, pp. 1369-1387 (1998).", "policy_volume_marker"),
    ("text", "See pp. 1369-1387 for the generator table.", "policy_pages_marker"),
    ("text", "Indexed under ISSN 1234-5678.", "policy_issn_marker"),
    ("text", "First described in Example Periodical of Widgets in 2026.", "policy_venue_hash"),
    ("diagnostic_note", "The literal weight looks suspicious.", "policy_unanchored_diagnostic_note"),
    # Additional structural venue lead-ins (§2.2 + R3-03):
    ("text", "Appeared in Foo last year.", "policy_venue_leadin"),
    ("text", "Submitted to Example Conference for review.", "policy_venue_leadin"),
    ("text", "Forthcoming in Quarterly Widgets.", "policy_venue_leadin"),
    ("text", "Proceedings of the Example Symposium on Codes.", "policy_proc_leadin"),
    ("text", "Transactions on Widgets and Codes.", "policy_trans_leadin"),
    ("text", "Journal of Widgets and Stabilizers.", "policy_journal_leadin"),
    ("text", "@inproceedings{demo2026, author={Demo}}", "policy_bibtex_marker"),
    # Additional neutral-tone hard-blocked vocabulary & subject+judgment (§2.3):
    ("text", "The authors made a careless algebra mistake in Theorem 3.1.", "policy_accusatory_vocab"),
    ("text", "We refuted the claimed [[93,5,21]] code.", "policy_accusatory_vocab"),
    ("text", "These numerical claims are fraudulent and bogus.", "policy_accusatory_vocab"),
    ("text", "That table contains sloppy, incompetent derivations.", "policy_accusatory_vocab"),
    ("text", "This claim was thoroughly debunked by our script.", "policy_accusatory_vocab"),
    ("text", "The theorem in doi:10.1234/56.789 appears clearly flawed.", "policy_subject_judgment"),
    ("text", "The preprint result is completely incorrect and broken.", "policy_subject_judgment"),
]


def test_regression_suite_counts() -> None:
    """Spec §2.5 requires 25 must-pass and 25 must-fail regression sentences."""
    assert len(MUST_PASS_SENTENCES) == 25
    assert len(MUST_FAIL_CASES) == 25


@pytest.mark.parametrize("sentence", MUST_PASS_SENTENCES)
def test_must_pass_sentences(sentence: str) -> None:
    diags = lint_text(sentence, display_path="test.md", location="1", venue_hashes=SYNTHETIC_VENUE_HASHES)
    assert diags == [], f"Expected clean pass for {sentence!r}, got {[d.format() for d in diags]}"


@pytest.mark.parametrize("kind,sentence,expected_code", MUST_FAIL_CASES)
def test_must_fail_cases(kind: str, sentence: str, expected_code: str) -> None:
    if kind == "diagnostic_note":
        diags = check_diagnostic_note(sentence)
    else:
        diags = lint_text(sentence, display_path="test.md", location="1", venue_hashes=SYNTHETIC_VENUE_HASHES)
    assert diags, f"Expected failure ({expected_code}) for {sentence!r}, got no diagnostics"
    codes = {d.code for d in diags}
    assert expected_code in codes, f"Expected code {expected_code!r} in {codes!r} for {sentence!r}"


def test_diagnostic_note_anchor_variants() -> None:
    valid_notes = [
        "check_stabilizer.py found weight 4 operator outside S (sha256:9c41a2b3).",
        "Evaluating parameters yields rank 15 rather than 16.",
        "Wrapper stopped with exit code: 2 on the literal v1 polynomial.",
        "Distance CNF was verified UNSAT by cake_lpr.",
        "Solver returned SAT on weight<=3 with checksum 0123456789abcdef.",
    ]
    for note in valid_notes:
        assert check_diagnostic_note(note) == [], f"Valid anchor rejected: {note!r}"

    invalid_notes = [
        "The literal weight looks suspicious.",
        "The matrix rank seems off compared to the table.",
        "He sat down and checked the polynomial by hand.",
        "Short hash sha256:abc is too short to anchor.",
    ]
    for note in invalid_notes:
        diags = check_diagnostic_note(note)
        assert diags and diags[0].code == "policy_unanchored_diagnostic_note"


def test_single_word_math_nouns_rejected_by_hasher_and_never_match() -> None:
    for noun in EXCLUDED_SINGLE_MATH_NOUNS:
        with pytest.raises(ValueError):
            hash_venue_phrase(noun)
    # Even if a bogus 1-gram hash were placed in the hash set, scanner only hashes 2..6-grams
    import hashlib

    one_gram_hash = hashlib.sha256(b"certbounds-venue-v1:quantum").hexdigest()
    diags = lint_text("quantum codes and entropy", venue_hashes=frozenset({one_gram_hash}))
    assert diags == []


def test_hash_venues_stdin_prints_only_hashes_never_plaintext() -> None:
    phrase = "example periodical of widgets"
    out = io.StringIO()
    rc = hash_phrases_stream(io.StringIO(f"# comment\n\n{phrase}\n"), out)
    assert rc == 0
    output = out.getvalue()
    assert phrase not in output
    assert "widgets" not in output
    lines = [ln for ln in output.splitlines() if ln.strip()]
    assert lines == [hash_venue_phrase(phrase)]


def test_hash_venues_cli_rejects_one_gram_without_echoing_plaintext(repo_root: Path) -> None:
    proc = subprocess.run(
        [
            sys.executable,
            str(repo_root / "checkers" / "check_schema_and_policy.py"),
            "--hash-venues",
        ],
        input="singlewordonly\n",
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode != 0
    assert "singlewordonly" not in proc.stdout
    assert "singlewordonly" not in proc.stderr


def test_markdown_cross_line_venue_hash_detection() -> None:
    wrapped = "Parameters were listed in Example Periodical\nof Widgets in 2026.\n"
    diags = lint_markdown_text(wrapped, display_path="note.md", venue_hashes=SYNTHETIC_VENUE_HASHES)
    assert any(d.code == "policy_venue_hash" and d.location == "1" for d in diags)


def test_record_policy_scans_nested_strings_and_dispute_anchor() -> None:
    record = {
        "schema_version": "1.2",
        "record_type": "cell",
        "claimed": {
            "d_lower": {
                "sources": [
                    {
                        "codetables_url": "https://www.codetables.de/QECC.php?q=4&n=5&k=1",
                        "credit_note": "Cited from Example Periodical of Widgets",
                    }
                ]
            }
        },
        "disputes": [
            {
                "diagnostic_note": "The literal weight looks suspicious.",
            }
        ],
    }
    diags = lint_record_policy(record, display_path="cell.yaml", venue_hashes=SYNTHETIC_VENUE_HASHES)
    codes = {(d.location, d.code) for d in diags}
    assert ("/claimed/d_lower/sources/0/credit_note", "policy_venue_hash") in codes
    assert ("/disputes/0/diagnostic_note", "policy_unanchored_diagnostic_note") in codes


def test_commit_range_linting_mocked_and_option_injection_blocked(
    repo_root: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    shipped_hashes = load_venue_hashes(repo_root / "checkers" / "venue_hashes.txt")
    assert len(shipped_hashes) >= 1

    # Mocked clean commit log (portable across shallow clones and source archives)
    def fake_clean_log(*args: object, **kwargs: object) -> SimpleNamespace:
        return SimpleNamespace(
            returncode=0,
            stdout="abcdef0123456789\x1fcertify(q=4,n=11,k=3): L2 d>=5 via stabilizer+LRAT\n\x1e",
            stderr="",
        )

    monkeypatch.setattr(subprocess, "run", fake_clean_log)
    assert check_commit_range("HEAD~1..HEAD", repo_root=repo_root, venue_hashes=shipped_hashes) == []

    # Mocked bad commit message must fail
    def fake_bad_log(*args: object, **kwargs: object) -> SimpleNamespace:
        return SimpleNamespace(
            returncode=0,
            stdout="1234567890abcdef\x1fcertify(q=2,n=5,k=1): published in Example Periodical of Widgets\n\x1e",
            stderr="",
        )

    monkeypatch.setattr(subprocess, "run", fake_bad_log)
    diags_bad = check_commit_range("HEAD~1..HEAD", repo_root=repo_root, venue_hashes=SYNTHETIC_VENUE_HASHES)
    assert any(d.code == "policy_venue_hash" for d in diags_bad)
    assert any(d.code == "policy_venue_leadin" for d in diags_bad)

    # Leading '-' option injection must fail closed without running git
    for bad_range in ("--all", "-n0", "HEAD --stat"):
        diags_inj = check_commit_range(bad_range, repo_root=repo_root, venue_hashes=shipped_hashes)
        assert any(d.code == "invalid_commit_range" for d in diags_inj)

    # Mocked git failure must fail closed
    def fake_git_err(*args: object, **kwargs: object) -> SimpleNamespace:
        return SimpleNamespace(returncode=128, stdout="", stderr="unknown revision")

    monkeypatch.setattr(subprocess, "run", fake_git_err)
    diags_err = check_commit_range("bad..range", repo_root=repo_root, venue_hashes=shipped_hashes)
    assert any(d.code == "git_error" for d in diags_err)


def test_volume_marker_prose_not_false_flagged() -> None:
    prose = [
        "See volume 2, parity check matrix for the CSS construction.",
        "In vol 3, pure codes are classified separately.",
        "For vol 2, notes on stabilizer phases apply.",
    ]
    for line in prose:
        assert lint_text(line, display_path="prose.md", location="1") == [], line


def test_markdown_cross_line_leadin_caught_and_cross_line_lrat_refutation_exempt() -> None:
    wrapped_venue = "The table was published in\nExample Venue last year.\n"
    diags_v = lint_markdown_text(wrapped_venue, display_path="wrap.md")
    assert any(d.code == "policy_venue_leadin" and d.location == "1" for d in diags_v)

    wrapped_lrat = "The CNF formula was verified by LRAT\nrefutation in CI.\n"
    assert lint_markdown_text(wrapped_lrat, display_path="lrat.md") == []


def test_pr_title_body_and_env_linting(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    diags_ok = check_pr_metadata(
        pr_title="certify(q=4,n=11,k=3): L2 d>=5 via stabilizer+LRAT",
        pr_body="Verified with cake_lpr UNSAT refutation (sha256:9c41a2b3).",
        venue_hashes=SYNTHETIC_VENUE_HASHES,
    )
    assert diags_ok == []

    diags_bad = check_pr_metadata(
        pr_title="claim(arxiv:2610.36700#t1): Appeared in Foo",
        pr_body="The authors are sloppy and Vol. 4, pp. 10-20.",
        venue_hashes=SYNTHETIC_VENUE_HASHES,
    )
    codes = {d.code for d in diags_bad}
    assert "policy_venue_leadin" in codes
    assert "policy_accusatory_vocab" in codes
    assert "policy_volume_marker" in codes

    # CLI --check-pr-env catches bad env title
    hashes_file = tmp_path / "venue_hashes.txt"
    hashes_file.write_text(hash_venue_phrase("example periodical of widgets") + "\n", encoding="utf-8")
    monkeypatch.setenv("CERTBOUNDS_PR_TITLE", "Add Example Periodical of Widgets table")
    monkeypatch.delenv("CERTBOUNDS_PR_BODY", raising=False)
    rc = cli_main(["--check-pr-env", "--venue-hashes", str(hashes_file)])
    assert rc != 0


def test_s2_01_shipped_venue_hashes_populated(repo_root: Path) -> None:
    shipped = load_venue_hashes(repo_root / "checkers" / "venue_hashes.txt")
    assert len(shipped) >= 150


def test_s2_01_expanded_venue_and_citation_markers() -> None:
    must_fail = [
        ("Accepted to *Example Symposium* in 2026.", "policy_venue_leadin"),
        ("To appear in [Widget Review](https://example.org).", "policy_venue_leadin"),
        ("Appears in the Quarterly Sprockets.", "policy_venue_leadin"),
        ("Presented at 'Synthetic Gadgets Workshop'.", "policy_venue_leadin"),
        ("Published by Widget University Press.", "policy_venue_leadin"),
        ("Appeared in Table 2 of Widget Proceedings.", "policy_venue_leadin"),
        ("In Proc. 2026 *Widget Conference*.", "policy_proc_leadin"),
        ("See Trans. Info. Widgets for details.", "policy_trans_leadin"),
        ("Journal of the *Widget Society*.", "policy_journal_leadin"),
        ("Listed with eISSN 1234-567X.", "policy_issn_marker"),
        ("Citation 44(4):1369-1387.", "policy_volume_marker"),
        ("Modern article ID 109(3):032412.", "policy_volume_marker"),
        ("This bound appeared in Theorem 2 of Widget Proceedings.", "policy_venue_leadin"),
        ("@misc{foo2026, note={preprint}}", "policy_bibtex_marker"),
        ("@phdthesis{bar2025, school={Example}}", "policy_bibtex_marker"),
    ]
    for sentence, expected_code in must_fail:
        diags = lint_text(sentence, display_path="s2_01.md", location="1")
        assert any(d.code == expected_code for d in diags), (sentence, diags)

    must_pass = [
        "Appeared in *CodeTables.de* and [Zenodo](https://zenodo.org).",
        "Appeared in the Table 2 of arXiv:2610.36700.",
        "Published in Section IV of GitHub repository notes.",
        "Nonzero phases appear in Pauli Z generators.",
        "This bound appeared in Theorem 2 of arXiv:2610.36700v1.",
        "The derivation appeared in Lemma 3 and Corollary 1.",
        "Pivot row 0 (1): 2 in reduced echelon form.",
    ]
    for sentence in must_pass:
        assert lint_text(sentence, display_path="s2_01.md", location="1") == [], sentence


def test_s2_01_hype_overclaim_refutes_and_multiline_judgment() -> None:
    vocab_fails = [
        *(f"A break{sep}through construction of [[11, 3, 5]]_4." for sep in ("", "-")),
        "Sets a new world-record distance for q=4.",
        "A landmark and revolutionary stabilizer bound.",
        "Groundbreaking, unprecedented triumph of SAT solving.",
        "Every cell is 100% formally certified.",
        *(sep.join(("zero", "solver", "trust")) for sep in (" ", "-")),
        "The authors botched and bungled the proof, a clear blunder.",
        "Our UNSAT refutes Theorem 2.",
        "The SAT check refuted the claimed bound.",
        "This refutation disproves the table.",
    ]
    for sentence in vocab_fails:
        diags = lint_text(sentence, display_path="vocab.md", location="1")
        assert any(d.code == "policy_accusatory_vocab" for d in diags), (sentence, diags)

    assert lint_text("Verified via UNSAT refutations and LRAT refutation.", display_path="ok.md") == []

    judgment_fails = [
        "The paper is demonstrably wrong about rank 16.",
        "The theorem seems fundamentally fatally flawed.",
        "The authors erred in Lemma 3.",
        "Their claim fails completely for q=4.",
        "The theorem in\narXiv:2610.36700 is wrong.",
    ]
    for sentence in judgment_fails:
        diags = lint_text(sentence, display_path="judg.md", location="1")
        assert any(d.code == "policy_subject_judgment" for d in diags), (sentence, diags)


def test_s2_01_yaml_comments_dict_keys_html_attrs_svg_lean_and_cff(
    tmp_path: Path, repo_root: Path
) -> None:
    bundle = load_schema_bundle(repo_root / "schemas")

    # 1. YAML # comments caught while URL/claim # fragments and quoted # pass
    clean_yaml = "claim_id: 'doi:10.5281/zenodo.24613225#thm-1'\nnote: '# not a comment'\n"
    assert lint_yaml_comments(clean_yaml, display_path="clean.yaml", venue_hashes=SYNTHETIC_VENUE_HASHES) == []

    bad_yaml = "schema_version: '1.2'\n# Published in Foo\n# Example Periodical\n# of Widgets\n"
    comment_diags = lint_yaml_comments(
        bad_yaml, display_path="bad.yaml", venue_hashes=SYNTHETIC_VENUE_HASHES
    )
    codes = {d.code for d in comment_diags}
    assert "policy_venue_leadin" in codes
    assert "policy_venue_hash" in codes

    # 2. Dict keys linted without false-triggering diagnostic_note anchor on the key name
    rec_bad_key = {
        "Published in Foo": "ok",
        "disputes": [{"diagnostic_note": "check_stabilizer found weight 4 (sha256:9c41a2b3)."}],
    }
    key_diags = lint_record_policy(rec_bad_key, display_path="rec.json")
    assert {(d.location, d.code) for d in key_diags} == {("/Published in Foo<key>", "policy_venue_leadin")}

    # 3. Duplicate HTML attributes and data-* attributes scanned without dict clobbering
    html_dup = '<div title="Published in Foo" title="clean" data-venue="Example Periodical of Widgets">ok</div>'
    html_diags = lint_html_text(html_dup, display_path="dup.html", venue_hashes=SYNTHETIC_VENUE_HASHES)
    html_codes = {d.code for d in html_diags}
    assert "policy_venue_leadin" in html_codes
    assert "policy_venue_hash" in html_codes

    # 4. .svg, .lean, and CITATION.cff scanned by check_file
    bad_svg = tmp_path / "mockup.svg"
    bad_svg.write_text('<svg><text data-note="Published in Foo">clean</text></svg>', encoding="utf-8")
    assert any(
        d.code == "policy_venue_leadin"
        for d in check_file(bad_svg, repo_root=tmp_path, bundle=bundle, venue_hashes=SYNTHETIC_VENUE_HASHES)
    )

    bad_lean = tmp_path / "Demo.lean"
    bad_lean.write_text("-- Appeared in Foo\ntheorem t : True := trivial\n", encoding="utf-8")
    assert any(
        d.code == "policy_venue_leadin"
        for d in check_file(bad_lean, repo_root=tmp_path, bundle=bundle, venue_hashes=SYNTHETIC_VENUE_HASHES)
    )

    bad_cff = tmp_path / "CITATION.cff"
    bad_cff.write_text(
        "cff-version: 1.2.0\n# Appeared in Foo\ntitle: Demo\n",
        encoding="utf-8",
    )
    assert any(
        d.code == "policy_venue_leadin"
        for d in check_file(bad_cff, repo_root=tmp_path, bundle=bundle, venue_hashes=SYNTHETIC_VENUE_HASHES)
    )


def test_check_file_supports_robots_txt_csv_xml_and_png(tmp_path: Path, repo_root: Path) -> None:
    bundle = load_schema_bundle(repo_root / "schemas")

    # 1. robots.txt linted as text (like llms.txt), while arbitrary unknown .txt still fails closed
    good_robots = tmp_path / "robots.txt"
    good_robots.write_text(
        "User-agent: *\nAllow: /\n\nSitemap: https://brsanch.github.io/certbounds/sitemap.xml\n",
        encoding="utf-8",
    )
    assert check_file(good_robots, repo_root=tmp_path, bundle=bundle, venue_hashes=SYNTHETIC_VENUE_HASHES) == []

    bad_robots_dir = tmp_path / "bad_robots"
    bad_robots_dir.mkdir()
    bad_robots = bad_robots_dir / "robots.txt"
    bad_robots.write_text("# Listed in Example Periodical of Widgets\nUser-agent: *\nAllow: /\n", encoding="utf-8")
    assert any(
        d.code == "policy_venue_hash"
        for d in check_file(bad_robots, repo_root=tmp_path, bundle=bundle, venue_hashes=SYNTHETIC_VENUE_HASHES)
    )

    unknown_txt = tmp_path / "weird.txt"
    unknown_txt.write_text("hello", encoding="utf-8")
    assert any(
        d.code == "unknown_file_type"
        for d in check_file(unknown_txt, repo_root=tmp_path, bundle=bundle, venue_hashes=SYNTHETIC_VENUE_HASHES)
    )

    # 2. .csv linted as text
    good_csv = tmp_path / "cells.csv"
    good_csv.write_text("cell_id,q,n,k\nq4-n11-k3,4,11,3\n", encoding="utf-8")
    assert check_file(good_csv, repo_root=tmp_path, bundle=bundle, venue_hashes=SYNTHETIC_VENUE_HASHES) == []

    bad_csv = tmp_path / "bad.csv"
    bad_csv.write_text("id,note\n1,Published in Quarterly Widgets\n", encoding="utf-8")
    assert any(
        d.code == "policy_venue_leadin"
        for d in check_file(bad_csv, repo_root=tmp_path, bundle=bundle, venue_hashes=SYNTHETIC_VENUE_HASHES)
    )

    # 3. .xml (e.g. sitemap.xml) linted as markup including element text, comments, CDATA, and PIs
    good_xml = tmp_path / "sitemap.xml"
    good_xml.write_text(
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
        "  <url><loc>https://brsanch.github.io/certbounds/q4/n11/k3/</loc></url>\n"
        "</urlset>\n",
        encoding="utf-8",
    )
    assert check_file(good_xml, repo_root=tmp_path, bundle=bundle, venue_hashes=SYNTHETIC_VENUE_HASHES) == []

    bad_xml_comment = tmp_path / "bad_comment.xml"
    bad_xml_comment.write_text(
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        "<urlset><url><loc>https://example.org/</loc><!-- Submitted to Example Conference --></url></urlset>\n",
        encoding="utf-8",
    )
    assert any(
        d.code == "policy_venue_leadin"
        for d in check_file(bad_xml_comment, repo_root=tmp_path, bundle=bundle, venue_hashes=SYNTHETIC_VENUE_HASHES)
    )

    bad_xml_loc = tmp_path / "bad_loc.xml"
    bad_xml_loc.write_text(
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        "<urlset><url><loc>https://example.org/example-periodical-of-widgets/</loc></url></urlset>\n",
        encoding="utf-8",
    )
    assert any(
        d.code == "policy_venue_hash"
        for d in check_file(bad_xml_loc, repo_root=tmp_path, bundle=bundle, venue_hashes=SYNTHETIC_VENUE_HASHES)
    )

    bad_xml_cdata = tmp_path / "bad_cdata.xml"
    bad_xml_cdata.write_text(
        "<root><![CDATA[Published in Example Venue]]></root>\n",
        encoding="utf-8",
    )
    assert any(
        d.code == "policy_venue_leadin"
        for d in check_file(bad_xml_cdata, repo_root=tmp_path, bundle=bundle, venue_hashes=SYNTHETIC_VENUE_HASHES)
    )

    bad_xml_pi = tmp_path / "bad_pi.xml"
    bad_xml_pi.write_text(
        '<?xml version="1.0"?><?note Published in Example Venue?><root/>\n',
        encoding="utf-8",
    )
    assert any(
        d.code == "policy_venue_leadin"
        for d in check_file(bad_xml_pi, repo_root=tmp_path, bundle=bundle, venue_hashes=SYNTHETIC_VENUE_HASHES)
    )

    # 4. .png binary validated via PNG magic bytes without UTF-8 decoding
    good_png = tmp_path / "card.png"
    good_png.write_bytes(b"\x89PNG\r\n\x1a\n\x00\x00\x00\rIHDR\xff\xfe\xfd")
    assert check_file(good_png, repo_root=tmp_path, bundle=bundle, venue_hashes=SYNTHETIC_VENUE_HASHES) == []

    empty_png = tmp_path / "empty.png"
    empty_png.write_bytes(b"")
    assert any(
        d.code == "invalid_png"
        for d in check_file(empty_png, repo_root=tmp_path, bundle=bundle, venue_hashes=SYNTHETIC_VENUE_HASHES)
    )

    corrupt_png = tmp_path / "corrupt.png"
    corrupt_png.write_text("not actually a png", encoding="utf-8")
    assert any(
        d.code == "invalid_png"
        for d in check_file(corrupt_png, repo_root=tmp_path, bundle=bundle, venue_hashes=SYNTHETIC_VENUE_HASHES)
    )

