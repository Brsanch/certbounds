# CertBounds Go-Public Launch Checklist

> **STATUS: CHECKLIST ONLY — NOT APPROVED AND NOT EXECUTED.**
>
> None of the steps in this document have been approved or executed. The repository `Brsanch/certbounds` remains **private**, GitHub Pages is **not** enabled, no custom domain has been purchased, and `DEFAULT_SITE_BASE_URL` (`https://brsanch.github.io/certbounds/`) in `src/certbounds/site/config.py` is a **TBD placeholder** only. Every action below requires **Bryan's explicit approval** before execution.

## Pre-Flight Verification (Local / Private)

- [ ] Confirm all tests and offline gates pass on the exact commit to release:
  - `.venv/bin/python -m pytest -q`
  - `.venv/bin/python checkers/check_schema_and_policy.py --all --require-certificates`
  - `./certify verify-diff`
  - `./certify site --out site/_build`
  - `.venv/bin/python checkers/check_schema_and_policy.py site/_build`
- [ ] Confirm `DEFAULT_SITE_BASE_URL` in `src/certbounds/site/config.py` matches the approved public URL (keep `https://brsanch.github.io/certbounds/` or replace it with an approved custom domain) and flip `DEFAULT_SITE_BASE_URL_IS_PLACEHOLDER` to `False` only after the URL is confirmed live.
- [ ] Confirm existing proof release tags (`proofs-v1`, `proofs-v2`) remain intact and unmoved.

## Go-Public Actions (Each Requires Bryan's Explicit Approval)

- [ ] **Set GitHub repository description and topics** on `Brsanch/certbounds`:
  - Suggested description: `Machine-checked [[n, k, d]]_q quantum error-correcting code bounds (SAT/LRAT + Lean 4) and identifier-indexed per-paper claims.`
  - Suggested topics: `quantum-error-correction`, `stabilizer-codes`, `qudits`, `quantum-codes`, `lean4`, `sat`, `lrat`, `codetables`
- [ ] **Change repository visibility from private to public** on GitHub (only when Bryan explicitly says yes).
- [ ] **Enable GitHub Pages** serving the generated `site/_build` output via a documented, approval-gated Pages deployment workflow, and confirm or replace the TBD base URL `https://brsanch.github.io/certbounds/` once the live URL resolves cleanly.
- [ ] **Mint a Zenodo DOI** via the GitHub–Zenodo integration on the first public release tag, then record the resulting Zenodo concept DOI in `CITATION.cff` (`identifiers` / `doi`) and rebuild the site metadata.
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
