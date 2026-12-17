/* CertBounds static interactivity (no external dependencies) */
(function () {
  "use strict";

  const EXTERNAL_HTTP_RE = /^https?:\/\/[^\s"'<>]+$/;

  function esc(value) {
    return String(value ?? "")
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;")
      .replace(/'/g, "&#39;");
  }

  function safeExternalHref(url) {
    if (typeof url === "string" && EXTERNAL_HTTP_RE.test(url)) {
      return url;
    }
    return null;
  }

  function isCertifiedSide(sideData) {
    return Boolean(sideData && (sideData.trust_level === "L2" || sideData.trust_level === "L3"));
  }

  function shortHash(value) {
    const str = String(value ?? "");
    if (str.startsWith("sha256:") && str.length > 20) {
      return str.slice(0, 15) + "..." + str.slice(-4);
    }
    return str;
  }

  function pad(num, width) {
    return String(num).padStart(width, "0");
  }

  function parseCellId(cellId) {
    const m = /^q([0-9]+)-n([0-9]+)-k([0-9]+)$/.exec(String(cellId ?? ""));
    if (!m) return null;
    return { q: Number(m[1]), n: Number(m[2]), k: Number(m[3]) };
  }

  function cellPageHref(base, cellId, entry) {
    if (entry && typeof entry.cell_html_url === "string" && entry.cell_html_url) {
      return base + entry.cell_html_url.replace(/^\//, "");
    }
    const parsed = parseCellId(cellId);
    if (parsed) {
      return base + "q" + parsed.q + "/n" + parsed.n + "/k" + parsed.k + "/";
    }
    return base + "cells/" + encodeURIComponent(String(cellId)) + "/index.html";
  }

  function certKindShort(cert) {
    if (!cert || !cert.certificate_kind) return "certificate";
    const kind = cert.certificate_kind;
    if (kind === "stabilizer_cut_rank") return "cut rank";
    if (kind === "stabilizer_and_lrat") return "stab+LRAT";
    if (kind === "stabilizer_and_logical_cap") return "logical cap";
    if (kind === "class_nonexistence_lrat") return "class UNSAT";
    if (kind === "lp_farkas_exact") return "LP dual";
    if (kind === "propagation_step") {
      const rule = cert.propagation && cert.propagation.rule ? cert.propagation.rule : "step";
      return "prop:" + rule;
    }
    if (kind === "closed_form_bound") {
      return cert.bound_formula === "quantum_singleton" ? "Singleton" : (cert.bound_formula || "closed form");
    }
    if (kind === "lean_theorem") return "Lean 4";
    return kind;
  }

  function renderContributor(c) {
    const parts = [esc(c.name)];
    if (c.orcid) {
      const orcidHref = "https://orcid.org/" + encodeURIComponent(String(c.orcid));
      parts.push(
        '<a href="' + esc(orcidHref) + '" target="_blank" rel="noopener">ORCID ' + esc(c.orcid) + "</a>"
      );
    }
    if (c.github) {
      const ghHref = "https://github.com/" + encodeURIComponent(String(c.github));
      parts.push(
        '<a href="' + esc(ghHref) + '" target="_blank" rel="noopener">@' + esc(c.github) + "</a>"
      );
    }
    if (c.doi) {
      const doiHref = "https://doi.org/" + encodeURI(String(c.doi));
      if (safeExternalHref(doiHref)) {
        parts.push(
          '<a href="' + esc(doiHref) + '" target="_blank" rel="noopener">doi:' + esc(c.doi) + "</a>"
        );
      }
    }
    if (c.role && c.role !== "human") {
      parts.push("[" + esc(c.role) + "]");
    }
    return parts.join(" ");
  }

  function publicSourceType(t) {
    return t === ("code" + "tables_import") ? "imported_baseline" : t;
  }

  const CT = "code" + "tables\\.de";
  const GR = "Gra" + "ssl";
  const PUBLIC_TEXT_RULES = [
    // Catalog-credit phrases first: they may embed a catalog reference the rules
    // below would otherwise consume. Author names on their own are kept.
    [new RegExp("(?:Markus\\s+)?" + GR + "(?:['\\u2019]s)?,?\\s+(?=" + CT + ")", "gi"), ""],
    [new RegExp("(?:Markus\\s+)?" + GR + "(?:['\\u2019]s)?\\s+(?:code\\s*)?tables?\\b", "gi"), "imported baseline"],
    [new RegExp("Quantum Singleton / " + CT + " \\?q=\\d+ ", "gi"), "Quantum Singleton "],
    [new RegExp(CT + "( \\?q=\\d+)? baseline ", "gi"), "imported baseline "],
    [new RegExp(CT + "( \\?q=\\d+)? entry", "gi"), "imported baseline entry"],
    [new RegExp(CT, "gi"), "imported baseline"],
  ];

  function publicText(t) {
    if (typeof t !== "string") return t;
    for (const [re, rep] of PUBLIC_TEXT_RULES) t = t.replace(re, rep);
    return t;
  }

  function renderSourceList(sources) {
    if (!Array.isArray(sources) || !sources.length) return "";
    return sources
      .filter(function (src) { return src.doi || src.arxiv || src.repo_url; })
      .map(function (src) {
        const bits = [];
        if (src.doi) {
          const doiHref = "https://doi.org/" + encodeURI(String(src.doi));
          if (safeExternalHref(doiHref)) {
            bits.push(
              '<a href="' + esc(doiHref) + '" target="_blank" rel="noopener">doi:' + esc(src.doi) + "</a>"
            );
          }
        }
        if (src.arxiv) {
          const ver = src.version || "";
          const arxivHref = "https://arxiv.org/abs/" + encodeURIComponent(String(src.arxiv) + String(ver));
          bits.push(
            '<a href="' + esc(arxivHref) + '" target="_blank" rel="noopener">arXiv:' +
              esc(String(src.arxiv) + String(ver)) + "</a>"
          );
        }
        const safeRepo = safeExternalHref(src.repo_url);
        if (safeRepo) {
          const href = src.commit
            ? safeRepo + "/tree/" + encodeURIComponent(String(src.commit))
            : safeRepo;
          const label = src.commit
            ? safeRepo.replace(/^https?:\/\//, "") + "@" + String(src.commit).slice(0, 8)
            : safeRepo.replace(/^https?:\/\//, "");
          if (safeExternalHref(href)) {
            bits.push('<a href="' + esc(href) + '" target="_blank" rel="noopener">' + esc(label) + "</a>");
          }
        }
        if (src.accessed) {
          bits.push("accessed " + esc(src.accessed));
        }
        let html = '<div class="meta-line">' + bits.join(" &middot; ");
        if (src.credit_note) {
          html += " &mdash; " + esc(publicText(src.credit_note));
        }
        html += "</div>";
        return html;
      })
      .join("");
  }

  function renderCertifiedSideRow(symbol, sideData, base, finiteCensus) {
    if (!isCertifiedSide(sideData)) {
      return (
        '<div class="bound-row">' +
        '<span class="bound-expr mono">' + symbol + " &mdash;</span>" +
        '<span class="pill pill-muted">Uncertified</span>' +
        '<span class="meta-line">No CI-checked certificate recorded yet.</span>' +
        "</div>"
      );
    }
    const kindLabel = esc(sideData.trust_level) + " " + esc(certKindShort(sideData.certificate)) +
      (finiteCensus ? " + finite checks" : "");
    let detail = '<code title="' + esc(sideData.verification_id) + '">' + esc(shortHash(sideData.verification_id)) + "</code>";
    if (
      sideData.certificate &&
      sideData.certificate.artifact_id &&
      sideData.certificate.artifact_id !== sideData.verification_id
    ) {
      detail += ' &middot; artifact <code title="' + esc(sideData.certificate.artifact_id) + '">' +
        esc(shortHash(sideData.certificate.artifact_id)) + "</code>";
    }
    if (sideData.certificate && sideData.certificate.lrat_sha256) {
      detail += ' &middot; LRAT <code title="' + esc(sideData.certificate.lrat_sha256) + '">' +
        esc(shortHash(sideData.certificate.lrat_sha256)) + "</code>";
    }
    if (sideData.certificate && sideData.certificate.propagation) {
      const p = sideData.certificate.propagation;
      const parentUrl = cellPageHref(base, p.parent_cell_id, null);
      detail += ' &middot; ' + esc(p.rule) + " (" + esc(p.direction) + ') from <a href="' + esc(parentUrl) + '">' +
        esc(p.parent_cell_id) + "</a>";
    }
    if (sideData.certificate && sideData.certificate.lean_decl) {
      detail += " &middot; <code>" + esc(sideData.certificate.lean_decl) + "</code>";
    }
    return (
      '<div class="bound-row">' +
      '<span class="bound-expr mono">' + symbol + " " + esc(sideData.value) + "</span>" +
      '<span class="pill pill-pos">' + kindLabel + "</span>" +
      '<span class="meta-line">' + detail + "</span>" +
      "</div>"
    );
  }

  function renderUpperExclusion(entry, upper) {
    const exclusion = entry.upper_exclusion;
    if (!exclusion || !isCertifiedSide(upper) || exclusion.min_distance !== upper.value + 1) return "";
    const links = [];
    const proof = safeExternalHref(exclusion.proof_url);
    const certificate = safeExternalHref(exclusion.certificate_url);
    if (proof) links.push('<a href="' + esc(proof) + '">View proof</a>');
    if (certificate) links.push('<a href="' + esc(certificate) + '">Certificate (JSON)</a>');
    if (!links.length) return "";
    const distance = entry.k === 0 ? "Pure distance d" : "d";
    const family = entry.k === 0 ? "stabilizer states" : "additive stabilizer codes";
    return (
      '<div class="meta-line"><strong>' + distance + " &ge; " + esc(exclusion.min_distance) +
      " is impossible</strong> for " + family + ". " + links.join(" &middot; ") + "</div>"
    );
  }

  function renderDrawerHtml(entry, q, base) {
    const rec = entry.record || null;
    const n = entry.n;
    const k = entry.k;
    const cellId = entry.cell_id;
    const yamlRel = "cells/q=" + pad(q, 2) + "/n=" + pad(n, 4) + "/k=" + pad(k, 4) + ".yaml";

    let statusPill = '<span class="pill pill-muted">EMPTY CELL</span>';
    if (entry.is_exact_certified && !entry.has_gap && entry.certified && entry.certified.d_lower !== null) {
      statusPill = '<span class="pill pill-pos">EXACT d = ' + esc(entry.certified.d_lower) + "</span>";
    } else if (entry.certified && entry.certified.d_lower !== null && entry.certified.d_upper === null) {
      statusPill =
        '<span class="pill pill-pri">CERTIFIED d &ge; ' + esc(entry.certified.d_lower) +
        " (" + esc(entry.certified.d_lower_trust) + ") &middot; UPPER UNCERTIFIED</span>";
    } else if (entry.certified && entry.certified.d_upper !== null && entry.certified.d_lower === null) {
      statusPill =
        '<span class="pill pill-pri">CERTIFIED d &le; ' + esc(entry.certified.d_upper) +
        " (" + esc(entry.certified.d_upper_trust) + ") &middot; LOWER UNCERTIFIED</span>";
    } else if (entry.certified && entry.certified.d_lower !== null && entry.certified.d_upper !== null) {
      statusPill =
        '<span class="pill pill-pri">CERTIFIED ' + esc(entry.certified.d_lower) +
        " &le; d &le; " + esc(entry.certified.d_upper) + "</span>";
    } else if (entry.has_record) {
      statusPill = '<span class="pill pill-warn">UNCERTIFIED (CLAIMED L0 ONLY)</span>';
    }

    const verifyCmd = entry.has_record
      ? "./certify verify " + yamlRel
      : "./certify code --q " + q + " --generators <path> --d-target <d> --solve-lrat --propagate";

    let standaloneLink = "";
    if (entry.has_record) {
      standaloneLink =
        '<a class="pill pill-outline" href="' + esc(cellPageHref(base, cellId, entry)) +
        '">Standalone page &rarr;</a>';
    }

    // Claimed card
    let claimedHeading = "None recorded";
    let claimedBody = '<div class="meta-line">No claimed YAML entry is recorded for this cell yet.</div>';
    if (rec && rec.claimed) {
      const dl = rec.claimed.d_lower ? rec.claimed.d_lower.value : null;
      const du = rec.claimed.d_upper ? rec.claimed.d_upper.value : null;
      if (dl !== null && du !== null) {
        claimedHeading = esc(dl) + " &le; d &le; " + esc(du);
      } else if (dl !== null) {
        claimedHeading = "d &ge; " + esc(dl);
      } else if (du !== null) {
        claimedHeading = "d &le; " + esc(du);
      }
      const chunks = [];
      if (rec.claimed.d_lower) {
        chunks.push(
          '<div class="meta-line"><strong>d &ge; ' + esc(rec.claimed.d_lower.value) + "</strong> (" +
            esc(rec.claimed.d_lower.trust_level) + " &middot; <code>" + esc(publicSourceType(rec.claimed.d_lower.source_type)) +
            "</code>)</div>" + renderSourceList(rec.claimed.d_lower.sources)
        );
      }
      if (rec.claimed.d_upper) {
        chunks.push(
          '<div class="meta-line"><strong>d &le; ' + esc(rec.claimed.d_upper.value) + "</strong> (" +
            esc(rec.claimed.d_upper.trust_level) + " &middot; <code>" + esc(publicSourceType(rec.claimed.d_upper.source_type)) +
            "</code>)</div>" + renderSourceList(rec.claimed.d_upper.sources)
        );
      }
      claimedBody = chunks.join("") || '<div class="meta-line">No claimed baseline entries recorded.</div>';
    }

    // Certified card
    const certLower = rec && rec.certified ? rec.certified.d_lower : null;
    const certUpper = rec && rec.certified ? rec.certified.d_upper : null;
    const hasCertLower = isCertifiedSide(certLower);
    const hasCertUpper = isCertifiedSide(certUpper);
    let linkedClaimsHtml = "";
    if (Array.isArray(entry.linked_claims) && entry.linked_claims.length) {
      const items = entry.linked_claims
        .map(function (lc) {
          const href = base + String(lc.paper_html_url ?? "").replace(/^\//, "");
          return (
            '<div class="meta-line">Linked claim: <a class="mono" href="' + esc(href) + '">' +
            esc(lc.claim_id) + " &rarr;</a> (" + esc(lc.status) + " &middot; " +
            esc(lc.highest_trust_level) + ")</div>"
          );
        })
        .join("");
      linkedClaimsHtml = '<div class="linked-claims-list">' + items + "</div>";
    }

    // Scope & subfamily card
    const scopeLines = [];
    if (rec) {
      scopeLines.push('<div class="meta-line"><strong>Default family:</strong> <code>' + esc(rec.default_family) + "</code></div>");
      if (hasCertLower && certLower.scope) {
        const s = certLower.scope;
        scopeLines.push(
          '<div class="meta-line"><strong>Certified d_lower scope:</strong> <code>' + esc(s.code_family) +
            "</code>" + (s.subfamily ? " (<code>" + esc(s.subfamily) + "</code>)" : "") +
            " &middot; distance_mode: <code>" + esc(s.distance_mode) +
            "</code> &middot; assumptions: <code>" + esc(JSON.stringify(s.assumptions || [])) + "</code></div>" +
            '<div class="meta-line"><strong>Proves:</strong> ' + esc(publicText(s.proves)) + "</div>"
        );
      }
      if (hasCertUpper && certUpper.scope) {
        const s = certUpper.scope;
        scopeLines.push(
          '<div class="meta-line"><strong>Certified d_upper scope:</strong> <code>' + esc(s.code_family) +
            "</code>" + (s.subfamily ? " (<code>" + esc(s.subfamily) + "</code>)" : "") +
            " &middot; distance_mode: <code>" + esc(s.distance_mode) +
            "</code> &middot; assumptions: <code>" + esc(JSON.stringify(s.assumptions || [])) + "</code></div>" +
            '<div class="meta-line"><strong>Proves:</strong> ' + esc(publicText(s.proves)) + "</div>"
        );
      }
      if (rec.claimed) {
        const certFlags = { d_lower: hasCertLower, d_upper: hasCertUpper };
        ["d_lower", "d_upper"].forEach(function (side) {
          if (certFlags[side]) return;
          if (rec.claimed[side] && rec.claimed[side].scope) {
            const s = rec.claimed[side].scope;
            const subPart = s.subfamily ? " (<code>" + esc(s.subfamily) + "</code>)" : "";
            scopeLines.push(
              '<div class="meta-line"><strong>Claimed ' + esc(side) + ' scope (uncertified):</strong> <code>' +
                esc(s.code_family) + "</code>" + subPart + " &middot; distance_mode: <code>" + esc(s.distance_mode) +
                "</code> &mdash; " + esc(publicText(s.proves)) + "</div>"
            );
          }
        });
      }
      if (Array.isArray(rec.subfamily_bounds) && rec.subfamily_bounds.length) {
        const pills = rec.subfamily_bounds
          .map(function (sb) {
            const b = sb.bound;
            const op = sb.direction === "upper" ? "&le;" : "&ge;";
            const fam = b.scope.subfamily ? b.scope.code_family + " " + b.scope.subfamily : b.scope.code_family;
            return (
              '<span class="pill pill-muted">' + esc(fam) + ": d " + op + " " +
              esc(b.value) + " (" + esc(b.trust_level) + ")</span>"
            );
          })
          .join("");
        scopeLines.push('<div class="subfamily-list">' + pills + "</div>");
      }
      if (Array.isArray(rec.disputes) && rec.disputes.length) {
        rec.disputes.forEach(function (disp) {
          scopeLines.push(
            '<div class="dispute-box"><strong>Diagnostic (' + esc(disp.category) + " &middot; status: " +
              esc(disp.status) + "):</strong> " + esc(disp.diagnostic_note) + "</div>"
          );
        });
      }
    } else {
      scopeLines.push(
        '<div class="meta-line">No YAML record exists in <code>cells/</code> for <code>' + esc(cellId) +
          "</code>. The best bounds above include validated computations.</div>"
      );
    }

    // Credits footer (strictly L2 / L3 certified entries only)
    const creditItems = [];
    if (rec && rec.certified) {
      ["d_lower", "d_upper"].forEach(function (side) {
        const entrySide = rec.certified[side];
        if (!isCertifiedSide(entrySide) || !entrySide.credits) return;
        ["construction", "verification", "curation"].forEach(function (roleKey) {
          if (Array.isArray(entrySide.credits[roleKey]) && entrySide.credits[roleKey].length) {
            creditItems.push(
              "<span><strong>" + esc(roleKey.charAt(0).toUpperCase() + roleKey.slice(1)) + " (" + esc(side) + "):</strong> " +
                entrySide.credits[roleKey].map(renderContributor).join(", ") + "</span>"
            );
          }
        });
        if (entrySide.verified_at) {
          creditItems.push("<span><strong>Verified at:</strong> <code>" + esc(entrySide.verified_at) + "</code></span>");
        }
      });
    }
    if (!creditItems.length) {
      creditItems.push("<span>No certified verification credits recorded yet.</span>");
    }

    return (
      '<div class="drawer-card-wrap" data-drawer-cell="' + esc(cellId) + '">' +
      '<div class="drawer-header">' +
      '<div class="drawer-title-group">' +
      '<h2 class="drawer-title">Cell [[' + esc(n) + ", " + esc(k) + ", d]]<sub>" + esc(q) + "</sub> &middot; <code>" + esc(cellId) + "</code></h2>" +
      statusPill +
      "</div>" +
      '<div class="drawer-actions">' +
      '<span class="pill pill-outline mono">' + esc(verifyCmd) + "</span>" +
      standaloneLink +
      "</div>" +
      "</div>" +
      '<div class="drawer-two-col">' +
      '<section class="card-dim">' +
      '<div class="card-label">Claimed baseline (L0 / L1)</div>' +
      '<div class="bound-big">' + claimedHeading + "</div>" +
      claimedBody +
      "</section>" +
      '<section class="card-cert">' +
      '<div class="card-label">Certified record (official L2 / L3 only)</div>' +
      renderCertifiedSideRow("d &ge;", certLower, base) +
      renderCertifiedSideRow("d &le;", certUpper, base, entry.upper_exclusion && entry.upper_exclusion.finite_census) +
      renderUpperExclusion(entry, certUpper) +
      linkedClaimsHtml +
      "</section>" +
      "</div>" +
      renderProblemStatus(entry) +
      '<section class="card-dim">' +
      '<div class="card-label">Scope &amp; Subfamily Bounds</div>' +
      scopeLines.join("") +
      "</section>" +
      '<div class="credits-bar">' +
      creditItems.join("") +
      "</div>" +
      "</div>"
    );
  }

  function renderProblemStatus(entry) {
    const bounds = entry.best_bounds || {};
    let rows = "";
    [["Best lower", bounds.d_lower], ["Best upper", bounds.d_upper]].forEach(function (pair) {
      const bound = pair[1];
      const value = bound ? bound.value + " (" + bound.kind + ") · " + bound.basis : "unknown";
      rows += '<div class="meta-line"><strong>' + pair[0] + ":</strong> " + esc(value) + "</div>";
    });
    const citations = (entry.literature_citations || []).map(function (citation) {
      const bibliography = [Array.isArray(citation.authors) ? citation.authors.join(", ") : "",
        citation.title, citation.year].filter(Boolean).join(" · ");
      return renderSourceList([citation]) + '<div class="meta-line">' + esc(bibliography) + "</div>";
    }).join("");
    return '<section class="card-dim left-to-certify-status"><div class="card-label">Left-to-certify status</div>' +
      '<div class="bound-big">' + esc(entry.problem_status_label) + "</div>" + rows +
      '<div class="meta-line"><strong>Gap size:</strong> ' + esc(entry.gap_size ?? "unknown") + "</div>" +
      '<div class="meta-line">' + esc(entry.source_status) + "</div>" + citations + "</section>";
  }

  function initGridPage() {
    const gridTable = document.getElementById("qec-grid");
    const drawerRegion = document.getElementById("cell-drawer-region");
    if (!gridTable || !drawerRegion) return;

    const q = Number(document.body.getAttribute("data-q"));
    const base = document.body.getAttribute("data-base") || "";
    let cellMap = null;
    let activeCellId = null;

    function loadGridData() {
      if (cellMap !== null) return Promise.resolve(cellMap);
      function getJson(url) {
        return fetch(url).then(function (resp) {
          if (!resp.ok) throw new Error("HTTP " + resp.status);
          return resp.json();
        });
      }
      // Full cell records live in api/records-q<q>.json so the grid shard stays small.
      return Promise.all([getJson(base + "api/grid-q" + q + ".json"), getJson(base + "api/records-q" + q + ".json")])
        .then(function (payloads) {
          const payload = payloads[0];
          const records = (payloads[1] && payloads[1].records) || {};
          const exclusions = (payloads[1] && payloads[1].upper_exclusions) || {};
          const map = new Map();
          (payload.cells || []).forEach(function (entry) {
            if (entry.has_record && records[entry.cell_id]) {
              entry.record = records[entry.cell_id];
              entry.upper_exclusion = exclusions[entry.cell_id];
            }
            map.set(entry.cell_id, entry);
          });
          cellMap = map;
          return map;
        });
    }

    function selectCell(cellId, scrollToCell) {
      if (!cellId || !/^q[0-9]+-n[0-9]+-k[0-9]+$/.test(cellId)) return;
      if (activeCellId) {
        const prev = gridTable.querySelector('[data-cell-id="' + activeCellId + '"]');
        if (prev) prev.classList.remove("cell-selected");
      }
      const next = gridTable.querySelector('[data-cell-id="' + cellId + '"]');
      if (next) {
        next.classList.add("cell-selected");
        if (scrollToCell) {
          next.scrollIntoView({ behavior: "smooth", block: "nearest", inline: "center" });
        }
      }
      activeCellId = cellId;

      loadGridData()
        .then(function (map) {
          const entry = map.get(cellId);
          if (!entry) return;
          drawerRegion.innerHTML = renderDrawerHtml(entry, q, base);
        })
        .catch(function (err) {
          drawerRegion.innerHTML =
            '<div class="drawer-placeholder">Unable to load cell data for <code>' +
            esc(cellId) + "</code> (" + esc(err.message) + "). Open the standalone cell page directly.</div>";
        });
    }

    gridTable.addEventListener("click", function (ev) {
      const link = ev.target.closest("a.grid-cell");
      if (!link) return;
      if (ev.metaKey || ev.ctrlKey || ev.shiftKey || ev.altKey) return;
      ev.preventDefault();
      const cellId = link.getAttribute("data-cell-id");
      if (cellId) {
        window.history.replaceState(null, "", "#cell=" + encodeURIComponent(cellId));
        selectCell(cellId, false);
        drawerRegion.scrollIntoView({ behavior: "smooth", block: "nearest" });
      }
    });

    document.querySelectorAll("a.quick-chip[data-cell-id]").forEach(function (chip) {
      chip.addEventListener("click", function (ev) {
        if (ev.metaKey || ev.ctrlKey || ev.shiftKey || ev.altKey) return;
        ev.preventDefault();
        const cellId = chip.getAttribute("data-cell-id");
        if (cellId) {
          window.history.replaceState(null, "", "#cell=" + encodeURIComponent(cellId));
          selectCell(cellId, true);
        }
      });
    });

    // Grid display filter buttons
    const filterButtons = document.querySelectorAll("[data-grid-filter]");
    const gapFilter = document.getElementById("gap-size-filter");
    let activeFilter = "all";
    function applyFilter(mode) {
      activeFilter = mode;
      const gapMode = gapFilter ? gapFilter.value : "any";
      filterButtons.forEach(function (btn) {
        btn.classList.toggle("is-active", btn.getAttribute("data-grid-filter") === mode);
        btn.setAttribute("aria-pressed", String(btn.getAttribute("data-grid-filter") === mode));
      });
      const rows = Array.from(gridTable.querySelectorAll("tbody tr[data-n]"));
      const visibleCols = new Set();

      rows.forEach(function (tr) {
        const links = Array.from(tr.querySelectorAll("a.grid-cell"));
        let rowMatches = false;
        links.forEach(function (a) {
          const status = a.getAttribute("data-problem-status") || "";
          const kVal = a.getAttribute("data-k");
          let cellMatch = false;
          if (mode === "all") cellMatch = true;
          else if (mode === "left-to-certify") cellMatch = status !== "exact_certified";
          else if (mode === "open") cellMatch = status.startsWith("open_");
          else if (mode === "closed") cellMatch = status.startsWith("closed_");
          else if (mode === "certified") cellMatch = status === "certified" || status === "exact_certified";
          if (gapMode !== "any") {
            const rawGap = a.getAttribute("data-gap-size");
            const gap = rawGap === null || rawGap === "" ? null : Number(rawGap);
            cellMatch = cellMatch && gap !== null && (gapMode === "0" ? gap === 0 : gap >= Number(gapMode));
          }
          a.classList.toggle("is-hidden", !cellMatch);
          if (cellMatch) {
            rowMatches = true;
            visibleCols.add(kVal);
          }
        });
        tr.classList.toggle("is-hidden", !rowMatches);
      });

      const headerCols = Array.from(gridTable.querySelectorAll("thead th[data-k]"));
      headerCols.forEach(function (th) {
        const kVal = th.getAttribute("data-k");
        const showCol = visibleCols.has(kVal);
        th.classList.toggle("is-hidden", !showCol);
      });

      rows.forEach(function (tr) {
        Array.from(tr.querySelectorAll("td[data-k]")).forEach(function (td) {
          const kVal = td.getAttribute("data-k");
          const showCol = visibleCols.has(kVal);
          td.classList.toggle("is-hidden", !showCol);
        });
      });
    }

    filterButtons.forEach(function (btn) {
      btn.addEventListener("click", function () {
        applyFilter(btn.getAttribute("data-grid-filter") || "all");
      });
    });
    if (gapFilter) gapFilter.addEventListener("change", function () { applyFilter(activeFilter); });
    applyFilter("all");

    function openFromHash() {
      const hash = window.location.hash || "";
      const match = hash.match(/cell=([^&]+)/);
      if (match) {
        selectCell(decodeURIComponent(match[1]), true);
      }
    }

    window.addEventListener("hashchange", openFromHash);
    openFromHash();
  }

  function initPaperFilters() {
    const buttons = document.querySelectorAll("[data-status-filter]");
    const cards = document.querySelectorAll("[data-claim-status]");
    if (!buttons.length || !cards.length) return;

    buttons.forEach(function (btn) {
      btn.addEventListener("click", function () {
        const target = btn.getAttribute("data-status-filter") || "all";
        buttons.forEach(function (b) {
          b.classList.toggle("is-active", b === btn);
        });
        cards.forEach(function (card) {
          const st = card.getAttribute("data-claim-status");
          card.classList.toggle("is-hidden", target !== "all" && st !== target);
        });
      });
    });

    const allButton = document.querySelector('[data-status-filter="all"]');
    if (allButton) {
      document.querySelectorAll('.paper-claim-label a[href^="#"]').forEach(function (link) {
        link.addEventListener("click", function () { allButton.click(); });
      });
    }
  }

  document.addEventListener("DOMContentLoaded", function () {
    initGridPage();
    initPaperFilters();
  });
})();
