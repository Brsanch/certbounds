# AI usage log

Logging began 2026-12-04. AI use before this date was not logged; this file makes no claims about earlier work. Disclosures for pre-2026-12-04 work must be written separately and confirmed by the author.

Rules for this log are in the repo's agent file (AGENTS.md / CLAUDE.md), section "AI usage and research integrity".

Entry format: date | model(s) / tool(s) | task | scope (files, sections, results touched) | commit(s)

## Entries
2026-12-06 | Claude Opus (contract, tests, review); local Qwen 4 via steward (importer and site citation changes); Codex gpt-6.2-sol (diff review of status/color test pins) | Import L0 literature bounds and Papers-page entries from the cited papers; cite Grassl-authored original papers; update tests so a cell takes its weakest link | scripts/import_literature.py, evidence/literature/, cells/, claims/arxiv/, src/certbounds/site/citations.py, src/certbounds/site/data.py, site/assets/app.js, tests/test_literature_import.py, tests/test_site.py, tests/test_left_to_solve.py, tests/test_site_colors.py | bc4bdca, 479ab48, and this commit
2026-12-06 | Gemini (Antigravity) | Primary-source bibliography audit (fix Scott 2003 Section III.A and HESG 2017 Section IX locators, split CRSS Table III lower/upper footnotes, remove unread secondary notes, mark skipped Feng 2002 [UNVERIFIED], fix CITATION.cff) and fix three post-import grid bugs (populate q=2 n=26..30 k=24..28 from CRSS Section 4, Rains quant-ph/9704043, and Yu 0901.1968; enforce certified L3 > L2 > computed > literature on equal-value ties; render L0 badge uniformly on propagated-only literature cells) | CITATION.cff, evidence/literature/papers.yaml, evidence/literature/records.csv, cells/, claims/arxiv/, src/certbounds/site/left_to_solve.py, src/certbounds/site/data.py, tests/test_literature_import.py, tests/test_left_to_solve.py, tests/test_site_colors.py, tests/test_site.py | this commit
