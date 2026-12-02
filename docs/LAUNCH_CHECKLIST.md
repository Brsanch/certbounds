# CertBounds Go-Public Launch Checklist

> **STATUS: APPROVED AND BEING EXECUTED (2026-12-01).**
>
> Approved scope: make the repository public, publish the site on free GitHub Pages at `https://brsanch.github.io/certbounds/`, set the description and topics, request a Software Heritage archive, enable the Zenodo DOI (needs a one-time sign-in by the owner), submit the sitemap to Google Search Console, and cross-link from the two companion paper repositories and the profile site.
>
> **Not approved:** any domain purchase, paid infrastructure, or social posting. The "Publish release announcement" and "Optional Follow-Ups" items below remain unexecuted.

## Pre-Flight Verification (Local / Private)

- [ ] Confirm all tests and offline gates pass on the exact commit to release:
  - `.venv/bin/python -m pytest -q`
  - `.venv/bin/python checkers/check_schema_and_policy.py --all --require-certificates`
  - `./certify verify-diff`
  - `./certify site --out site/_build`
  - `.venv/bin/python checkers/check_schema_and_policy.py site/_build`
- [x] `DEFAULT_SITE_BASE_URL` in `src/certbounds/site/config.py` is `https://brsanch.github.io/certbounds/` and `DEFAULT_SITE_BASE_URL_IS_PLACEHOLDER` is `False`.
- [ ] Confirm existing proof release tags (`proofs-v1`, `proofs-v2`) remain intact and unmoved.

## Go-Public Actions

- [ ] **Set GitHub repository description and topics** on `Brsanch/certbounds`:
  - Suggested description: `Machine-checked [[n, k, d]]_q quantum error-correcting code bounds (SAT/LRAT + Lean 4) and identifier-indexed per-paper claims.`
  - Suggested topics: `quantum-error-correction`, `stabilizer-codes`, `qudits`, `quantum-codes`, `lean4`, `sat`, `lrat`, `codetables`
- [ ] **Change repository visibility from private to public** on GitHub (only when Bryan explicitly says yes).
- [ ] **Enable GitHub Pages** (build type: GitHub Actions). `.github/workflows/pages.yml` rebuilds `site/_build` from `main` after `Verify PR and Main` succeeds and deploys it; it can also be started by hand with `workflow_dispatch`. It is skipped while the repository is private.
- [ ] **Mint a Zenodo DOI** via the GitHub–Zenodo integration (owner signs in at zenodo.org, enables the repository under GitHub settings; `.zenodo.json` supplies the metadata) on the first public GitHub release, then record the resulting Zenodo concept DOI in `CITATION.cff` (`identifiers` / `doi`) and rebuild the site metadata.
- [ ] **Register sitemap with search engines**: verify `robots.txt` and `sitemap.xml` are live over HTTPS, then add the sitemap URL to Google Search Console and Bing Webmaster Tools.
- [ ] **Archive the public repository in Software Heritage** via Save Code Now (`https://archive.softwareheritage.org/save/`) so the release commit has a persistent SWHID.
- [ ] **Add cross-links from companion repositories and profile site**:
  - `Brsanch/qutrit-stabilizer-ame`
  - `Brsanch/ququad-qmds-classification`
  - `https://brsanch.github.io`
- [ ] **Publish release announcement via `@Branchez7`** (Research Publisher) linking the public GitHub repository, static site URL, Zenodo DOI, and exact verified counts.

## Optional Follow-Ups (Only If Bryan Approves)

- [ ] **Create a Wikidata item** for CertBounds linking the repository URL, Zenodo concept DOI, creator ORCID (`https://orcid.org/0009-0000-6080-5407`), and licenses (`MIT` / `CC-BY-4.0`).
- [ ] **Open pull requests to relevant community awesome-lists** covering quantum error correction, formal verification, or open scientific datasets.
