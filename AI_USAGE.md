# AI usage log

Logging began 2026-12-04. AI use before this date was not logged; this file makes no claims about earlier work. Disclosures for pre-2026-12-04 work must be written separately and confirmed by the author.

Rules for this log are in the repo's agent file (AGENTS.md / CLAUDE.md), section "AI usage and research integrity".

Entry format: date | model(s) / tool(s) | task | scope (files, sections, results touched) | commit(s)

## Entries
2026-12-06 | Claude Opus (contract, tests, review); local Qwen 4 via steward (importer and site citation changes); Codex gpt-6.2-sol (diff review of status/color test pins) | Import L0 literature bounds and Papers-page entries from the cited papers; cite Grassl-authored original papers; update tests so a cell takes its weakest link | scripts/import_literature.py, evidence/literature/, cells/, claims/arxiv/, src/certbounds/site/citations.py, src/certbounds/site/data.py, site/assets/app.js, tests/test_literature_import.py, tests/test_site.py, tests/test_left_to_solve.py, tests/test_site_colors.py | bc4bdca, 479ab48, and this commit
