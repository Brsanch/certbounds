// The explorer selects the parameters. Evidence combines the n <= 60 proof graph
// with expanded-archive bounds and published shadow / quotient-hyperplane proofs.
(() => {
  "use strict";
  const archive = "https://github.com/Brsanch/certbounds/blob/1e0ff3f3ad8c5ff287f59bfc051411587e21616c/";
  const atlas = "https://github.com/Brsanch/stabilizer-distance-atlas/blob/7e26af4c575fcc1a8eac3fb7b53842ba145ba5a7/";
  const repairs = "https://github.com/Brsanch/three-site-repairs/blob/0059b72fc92c380617e4b28736326730dbf8f565/";
  const proof = document.getElementById("dx-proof");
  const panel = document.getElementById("dx-evidence");
  const labels = {
    trivial: "Standard stabilizer construction", singleton: "Quantum Singleton bound",
    closed_form_bound: "Quantum Singleton bound", lean_theorem: "Lean theorem",
    class_nonexistence_lrat: "Nonexistence certificate (LRAT)",
    stabilizer_and_lrat: "Stabilizer matrix and LRAT proof", stabilizer_cut_rank: "Stabilizer cut ranks",
    lp_farkas_exact: "Exact rational infeasibility certificate",
    matrix: "Stabilizer check matrix", dual: "Exact rational Farkas dual",
    short: "Pure shortening", shortening: "Pure shortening", puncture: "Puncturing", puncturing: "Puncturing",
    sub: "Subcode", subcode: "Subcode", extend: "Lengthening", lengthening: "Lengthening",
    sum: "Direct sum", direct_sum: "Direct sum", concat: "Concatenation",
    lengthening_upper: "Lengthening contrapositive", subcode_upper: "Subcode contrapositive",
    puncturing_upper: "Puncturing contrapositive",
    base: "Earlier construction", basepure: "Earlier construction with verified purity",
    binary: "Binary distance-eight exclusion", ternary: "Ternary distance-eight exclusion",
    holes: "Ten-hole obstruction", pairing: "Odd-field pairing obstruction",
    arc: "Projected-line obstruction", singleton_shortening: "Shortening at Singleton equality",
  };
  const kinds = {
    hermitian_grs: "Hermitian generalized Reed–Solomon code",
    frob_pfaffian_r1: "Frobenius construction", frob_hybrid_r1: "Hybrid Frobenius construction",
    elliptic_hermitian: "Hermitian elliptic code", hyperelliptic_ag: "Hyperelliptic curve code",
    elliptic_ag_g1: "Elliptic curve code", closed_form_theorem: "Closed-form construction",
    css_general: "CSS code", css_grs_proj: "Projected Reed–Solomon CSS code",
    steane_enlargement: "Steane enlargement", constacyclic_cyclotomic: "Cyclotomic constacyclic code",
    constacyclic_51: "Length-51 constacyclic code", native_cayley_graph: "Cayley graph construction",
    pure_site_rank: "Site rank construction", logical_reference: "Logical reference construction",
    weighted_cyclic: "Weighted cyclic code", hermitian_fiber_ag: "Hermitian fiber construction",
    kummer_as_ag: "Algebraic curve construction", hz_antipodal: "Antipodal construction",
    hz_shortened: "Shortened construction",
  };
  const exclusions = {binary: "binary.py", ternary: "mds11.py", holes: "packing.py", pairing: "packing.py", arc: "ququint_arc.py"};
  const cache = new Map();
  const paperCache = new Map();

  function load(file) {
    if (!cache.has(file)) {
      cache.set(file, fetch("api/evidence/" + file + ".json").then(response => {
        if (!response.ok) throw Error("Missing evidence file");
        return response.json();
      }).catch(error => { cache.delete(file); throw error; }));
    }
    return cache.get(file);
  }

  function loadPaperProof(cid, generation) {
    const key = cid + ":" + (generation || "");
    if (!paperCache.has(key)) {
      const version = generation ? "?v=" + encodeURIComponent(generation) : "";
      paperCache.set(key, fetch("api/expanded/paper/" + cid + ".json" + version).then(response => {
        if (!response.ok) throw Error("Missing paper proof");
        return response.json();
      }).catch(error => { paperCache.delete(key); throw error; }));
    }
    return paperCache.get(key);
  }

  function tag(name, text, cls) {
    const item = document.createElement(name);
    if (cls) item.className = cls;
    if (text) item.textContent = text;
    return item;
  }

  function link(name, href) {
    const a = tag("a", name);
    a.href = href;
    a.target = "_blank";
    a.rel = "noopener";
    return a;
  }

  const fmt = n => Number(n).toLocaleString("en-US");
  const formula = r => "d " + (r.side === "lower" ? "≥ " : "≤ ") + r.d;
  const formulaVal = (side, d) => "d " + (side === "lower" ? "≥ " : "≤ ") + d;
  const parameters = r => "q=" + r.q + ", n=" + r.n + ", k=" + r.k;

  function method(r) {
    const name = r.finite_census ? "Finite checks and exact rational dual" :
      r.proof_title || kinds[r.kind] || labels[r.rule] || r.rule;
    return (r.tier ? r.tier + " · " : "") + name;
  }

  function fold(title, fill) {
    const details = tag("details");
    details.append(tag("summary", title));
    details.addEventListener("toggle", () => {
      if (details.open && details.childElementCount === 1) fill(details);
    });
    return details;
  }

  function inputs(q, id, title) {
    return fold(title, details => {
      const text = tag("pre", "Loading…");
      details.append(text);
      load("inputs-q" + q).then(data => {
        if (typeof data[id] !== "string") throw Error("Missing input");
        // Preserve the decimal representation of arbitrarily large coefficients.
        text.textContent = data[id];
        const a = tag("a", "Download JSON");
        a.download = id + ".json";
        a.href = "data:application/json;charset=utf-8," + encodeURIComponent(data[id]);
        details.append(a);
      }).catch(() => {
        text.textContent = "Input unavailable. Reopen the evidence panel to retry.";
      });
    });
  }

  function renderNode(q, nodes, id, r = nodes[id]) {
    const box = tag("section", null, "ev-node"), sources = tag("div", null, "ev-links");
    box.append(tag("h4", method(r)));
    if (r.tier) {
      box.append(tag("p", r.statement));
      const pad = (n, size) => String(n).padStart(size, "0");
      sources.append(link("Source record", archive + "cells/q=" + pad(r.q, 2) + "/n=" + pad(r.n, 4) + "/k=" + pad(r.k, 4) + ".yaml"));
      if (r.proof_doc) sources.append(link(r.finite_census ? "Finite checks" : "Proof", archive + r.proof_doc));
      if (r.artifact) sources.append(link("Certificate JSON", archive + r.artifact));
      for (const path of r.lrat || []) {
        sources.append(link("LRAT proof", path.startsWith("https://") ? path : archive + path));
      }
      if (r.lean) sources.append(link("Lean declaration", archive + r.lean));
      sources.append(link("Reproduce checks", archive + "CONTRIBUTING.md"));
      box.append(fold("Verification ID and certificate fields", d => {
        d.append(tag("pre", r.verification + "\n" + JSON.stringify(r.certificate, null, 2)));
      }));
    } else if (r.rule === "trivial" || r.rule === "singleton") {
      box.append(tag("p", r.rule === "trivial"
        ? "Fix n − k sites with single-site Z checks and leave k sites free. This gives distance at least one."
        : "The inequality 2(d − 1) ≤ n − k gives d ≤ ⌊(" + r.n + " − " + r.k + ") / 2⌋ + 1 = " + r.d + "."));
      sources.append(link("Bound definitions", archive + "tables/extended/verify.py#L834-L842"));
      sources.append(link("Distance and propagation rules", atlas + "sections/propagation.tex"));
    } else if (id.startsWith("atlas-")) {
      const file = exclusions[r.rule];
      if (file) {
        box.append(tag("p", "The finite checks and the argument in the paper exclude distance " + (r.d + 1) + "."));
        sources.append(link("Finite check", atlas + "verify/exclusions/" + file));
        if (r.rule === "ternary") sources.append(link("Ternary frames", atlas + "verify/exclusions/purity.py"));
        if (r.rule === "binary") sources.append(link("Dual coefficients", atlas + "verify/exclusions/n" + r.n + "k" + r.k + ".json"));
        if (r.rule === "arc") sources.append(link("Enumeration", atlas + "verify/exclusions/ququint_arc.cpp"));
      } else {
        const parent = nodes[r.parents[0]];
        box.append(tag("p", "Distance " + (r.d + 1) + " would attain Singleton equality. Shortening would give distance at least " + r.d + " at n=" + parent.n + ", k=" + parent.k + ", where the upper bound is " + parent.d + "."));
      }
      const section = !file ? "propagation" : r.q >= 5 ? "geometry" : "small";
      sources.append(link("Proof", atlas + "sections/" + section + ".tex"), link("Upper-bound replay", atlas + "verify/check.py#L159-L205"));
    } else if (r.index !== undefined) {
      box.append(tag("p", "Atlas step " + r.index + " (zero-based)" + (r.witness ? " · " + r.witness : "") + (r.pure ? " · pure to " + r.pure : "")));
      if (r.witness) {
        box.append(inputs(q, id, "Construction inputs"));
        sources.append(link("Construction checks", atlas.replace("/blob/", "/tree/") + "verify/algebra"));
      }
      if (r.rule === "basepure") sources.append(link("Purity reference", atlas + "verify/data/purity.csv"));
      sources.append(link("Proof ledger", atlas + "verify/data/lower.json"), link("Lower-bound replay", atlas + "verify/check.py#L90-L157"));
    } else {
      const witness = id.startsWith("w-"), dual = id.startsWith("u-");
      const repair = witness && Number(id.slice(2)) >= 1425 && Number(id.slice(2)) <= 1451;
      box.append(tag("p", id + (witness ? " · Rank, commutation and distance checks" :
        dual ? " · Excludes distance " + (r.d + 1) : " · Verified propagation step")));
      if (repair) sources.append(link("Three-site paper and appendix", repairs + "paper.pdf"), link("Construction checks", repairs + "verify.py"));
      box.append(inputs(q, id, witness ? "Check matrix" : dual ? "Exact dual coefficients" : "Propagation record"));
      sources.append(link("Archive verifier", archive + "tables/extended/verify.py"), link("Replay instructions", archive + "tables/extended/README.md"));
    }
    if (r.index !== undefined || id.startsWith("atlas-")) {
      sources.append(link("Distance atlas", atlas + "paper.pdf"), link("Replay instructions", atlas + "README.md"));
    }
    box.append(sources);
    for (const parent of r.parents || []) {
      const p = nodes[parent];
      box.append(fold("Uses " + parameters(p) + " · " + formula(p) + " · " + method(p), d => d.append(renderNode(q, nodes, parent))));
    }
    return box;
  }

  function renderPaperNode(cell, side) {
    const {q, n, k, paper, generation, expandedSummary} = cell;
    const cid = "q" + q + "-n" + n + "-k" + k;
    const paperMeta = expandedSummary?.paper;
    const box = tag("section", null, "ev-node");
    const sources = tag("div", null, "ev-links");
    const version = generation ? "?v=" + encodeURIComponent(generation) : "";

    if (side === "lower") {
      box.append(tag("h4", "Attaining stabilizer matrix (batch " + paper.batch + ")"));
      box.append(tag("p", "An explicit stabilizer check matrix in the published verification archive attains distance " + paper.upper + "."));
    } else {
      const methodName = paper.batch === 33 ? "Quotient hyperplane proof" : "Binary shadow proof";
      box.append(tag("h4", methodName + " (batch " + paper.batch + ")"));
      box.append(tag("p", "Excludes distance " + (paper.upper + 1) + " or higher." +
        (paper.matched ? " Matched by an attaining distance-" + paper.upper + " check matrix." : "")));
    }

    const foldTitle = side === "lower" ? "Attaining matrix JSON" :
      (paper.matched ? "Certificate and matrix JSON" : "Certificate JSON");
    box.append(fold(foldTitle, details => {
      const pre = tag("pre", "Loading…");
      details.append(pre);
      loadPaperProof(cid, generation).then(data => {
        const payload = side === "lower" && data.matrix ? data.matrix : data;
        const formatted = JSON.stringify(payload, null, 2);
        pre.textContent = formatted;
        const dl = tag("a", "Download JSON");
        dl.download = cid + (side === "lower" ? "-matrix.json" : "-proof.json");
        dl.href = "data:application/json;charset=utf-8," + encodeURIComponent(formatted + "\n");
        details.append(dl);
      }).catch(() => {
        pre.textContent = "Certificate unavailable. Reopen the evidence panel to retry.";
      });
    }));

    sources.append(link(paper.matched ? "Certificate + matrix (JSON)" : "Certificate (JSON)",
      "api/expanded/paper/" + cid + ".json" + version));
    if (paperMeta) {
      const repoBlob = paperMeta.repo_url + "/blob/" + paperMeta.commit;
      sources.append(
        link("Comparison table row " + paper.line, repoBlob + "/data/comparison.csv?plain=1#L" + paper.line),
        link("Exact verifier", repoBlob + "/verify.py"),
        link("DOI " + paperMeta.doi, "https://doi.org/" + paperMeta.doi)
      );
    }
    box.append(sources);
    return box;
  }

  function renderExpandedNode(cell, side, value) {
    const {q, n, k, atlasLo, atlasHi, generation, expandedSummary} = cell;
    const repoUrl = (expandedSummary?.repo_url || "https://github.com/Brsanch/certbounds").replace(/\/+$/, "");
    const version = generation ? "?v=" + encodeURIComponent(generation) : "";
    const box = tag("section", null, "ev-node");
    const sources = tag("div", null, "ev-links");

    if (side === "lower" && value === 1) {
      box.append(tag("h4", "Standard stabilizer construction"));
      box.append(tag("p", "Fix n − k sites with single-site Z checks and leave k sites free. This gives distance at least one."));
    } else if (side === "upper" && value === Math.floor((n - k) / 2) + 1) {
      box.append(tag("h4", "Quantum Singleton bound"));
      box.append(tag("p", "The inequality 2(d − 1) ≤ n − k gives d ≤ ⌊(" + n + " − " + k + ") / 2⌋ + 1 = " + value + "."));
    } else {
      const isTightened = n <= 60 && (side === "lower" ? atlasLo !== null && value > atlasLo : atlasHi !== null && value < atlasHi);
      box.append(tag("h4", side === "lower" ? "Expanded archive lower bound" : "Expanded archive upper bound"));
      if (isTightened) {
        const oldVal = side === "lower" ? atlasLo : atlasHi;
        box.append(tag("p", "Tightened from " + formulaVal(side, oldVal) + " in the n ≤ 60 atlas by the manifest-verified tables/expanded/ archive."));
      } else {
        const detail = side === "lower"
          ? "Verified in the standalone tables/expanded/ archive from explicit stabilizer constructions and propagation steps."
          : "Verified in the standalone tables/expanded/ archive from exact rational duals, finite exclusions, and propagation steps.";
        box.append(tag("p", detail));
      }
    }

    if (expandedSummary) {
      const counts = fmt(expandedSummary.lower_witnesses) + " native + " +
        fmt(expandedSummary.algebraic_witnesses || 0) + " construction lower records · " +
        fmt(expandedSummary.upper_certificates) + " upper records · " +
        fmt(expandedSummary.propagation_edges) + " propagation edges";
      box.append(fold("Expanded archive verification summary", d => {
        d.append(tag("p", counts));
        if (expandedSummary.manifest_sha256) {
          d.append(tag("pre", "manifest_sha256: " + expandedSummary.manifest_sha256));
        }
      }));
    }

    sources.append(
      link("q" + q + ".json", "api/expanded/q" + q + ".json" + version),
      link("Standalone archive", repoUrl + "/tree/main/tables/expanded"),
      link("Replay verifier", repoUrl + "/blob/main/tables/expanded/verify.py"),
      link("Table view", "expanded/?q=" + q + "&n=" + n + "&k=" + k + "#evidence")
    );
    box.append(sources);
    return box;
  }

  let selection;
  async function show() {
    const cell = selection;
    if (!cell) return;
    const {q, n, k, lo, hi, atlasLo, atlasHi, paper, hasExpanded, generation, expandedSummary} = cell;
    if (!proof.open) proof.showModal();
    try { history.replaceState(null, "", "#evidence"); } catch { /* Local copies. */ }
    panel.replaceChildren(tag("p", "Loading verification evidence…"));
    proof.scrollTop = 0;

    try {
      const content = document.createDocumentFragment();
      if (!hasExpanded || (n <= 60 && atlasLo !== null && atlasHi !== null)) {
        const {cells, nodes} = await load("q" + q);
        if (cell !== selection || !proof.open) return;
        const entry = cells[n + "-" + k];
        if (!entry) throw Error("Missing atlas entry");

        const sideSpecs = [
          ["lower", lo, hasExpanded ? atlasLo : lo],
          ["upper", hi, hasExpanded ? atlasHi : hi],
        ];
        for (const [side, value, atlasValue] of sideSpecs) {
          const ids = entry[side];
          if (!ids.length || ids.some(id => {
            const r = nodes[id];
            return r.q !== q || r.n !== n || r.k !== k || r.d !== atlasValue || r.side !== side;
          })) throw Error("Mismatched evidence");

          const block = tag("section", null, "ev-bound");
          block.append(tag("h3", (side === "lower" ? "Lower bound" : "Upper bound") + " · " + formulaVal(side, value)));
          const paperApplies = Boolean(paper && (
            (side === "upper" && paper.upper === value) ||
            (side === "lower" && paper.matched && paper.upper === value)
          ));

          if (value === atlasValue) {
            block.append(renderNode(q, nodes, ids[0]));
            for (const id of ids.slice(1)) {
              block.append(fold("Also verified by " + method(nodes[id]), d => d.append(renderNode(q, nodes, id))));
            }
            if (paperApplies) {
              const paperFoldTitle = side === "lower"
                ? "Also verified by published attaining stabilizer matrix"
                : "Also verified by published shadow / quotient-hyperplane proof";
              block.append(fold(paperFoldTitle, d => {
                d.append(renderPaperNode(cell, side));
              }));
            }
          } else {
            block.append(paperApplies ? renderPaperNode(cell, side) : renderExpandedNode(cell, side, value));
            block.append(fold("Earlier n ≤ 60 atlas bound (" + formulaVal(side, atlasValue) + ")", d => {
              d.append(renderNode(q, nodes, ids[0]));
              for (const id of ids.slice(1)) {
                d.append(fold("Also verified by " + method(nodes[id]), sub => sub.append(renderNode(q, nodes, id))));
              }
            }));
          }
          content.append(block);
        }

        if (entry.previous.length) {
          content.append(fold("Earlier evidence for this cell", d => {
            for (const id of entry.previous) {
              d.append(tag("h3", formula(nodes[id])), renderNode(q, nodes, id));
            }
          }));
        }
        for (const [key, name] of [["scoped", "Code family results"], ["history", "Superseded certificates"]]) {
          if (!entry[key]?.length) continue;
          content.append(fold(name + " (" + entry[key].length + ")", d => {
            d.append(tag("p", key === "scoped"
              ? "These bounds apply to the named family. Its upper bounds may be stricter than the general upper bound."
              : "These records have been replaced. The source record preserves the earlier statements and proof references."));
            for (const r of entry[key]) {
              const family = [r.family, r.subfamily].filter(Boolean).join(" · ");
              const date = r.superseded ? " · superseded " + r.superseded.slice(0, 10) : "";
              d.append(tag("h3", family + " · " + formula(r) + date), renderNode(q, nodes, r.verification, r));
            }
          }));
        }

        const foot = tag("div", null, "ev-links");
        foot.append(link("Version history", "atlas/?q=" + q + "&n=" + n + "&k=" + k));
        if (entry.record) foot.append(link("Citations and claims", "q" + q + "/n" + n + "/k" + k + "/"));
        if (hasExpanded) foot.append(link("Table view", "expanded/?q=" + q + "&n=" + n + "&k=" + k + "#evidence"));
        foot.append(link("How verification works", "atlas/#verification"));
        content.append(foot);
      } else {
        for (const [side, value] of [["lower", lo], ["upper", hi]]) {
          const block = tag("section", null, "ev-bound");
          block.append(tag("h3", (side === "lower" ? "Lower bound" : "Upper bound") + " · " + formulaVal(side, value)));
          const paperApplies = Boolean(paper && (
            (side === "upper" && paper.upper === value) ||
            (side === "lower" && paper.matched && paper.upper === value)
          ));
          block.append(paperApplies ? renderPaperNode(cell, side) : renderExpandedNode(cell, side, value));
          content.append(block);
        }
        const version = generation ? "?v=" + encodeURIComponent(generation) : "";
        const repoUrl = (expandedSummary?.repo_url || "https://github.com/Brsanch/certbounds").replace(/\/+$/, "");
        const foot = tag("div", null, "ev-links");
        foot.append(
          link("Table view", "expanded/?q=" + q + "&n=" + n + "&k=" + k + "#evidence"),
          link("q" + q + ".json", "api/expanded/q" + q + ".json" + version),
          link("Standalone archive", repoUrl + "/tree/main/tables/expanded"),
          link("How verification works", "atlas/#verification")
        );
        content.append(foot);
      }
      panel.replaceChildren(content);
    } catch {
      if (cell !== selection) return;
      const retry = tag("button", "Try again");
      retry.onclick = show;
      panel.replaceChildren(tag("p", "Evidence for this selection could not be loaded."), retry);
    }
  }

  function prefetchSelection() {
    const cell = selection;
    if (!cell) return;
    if (!cell.hasExpanded || (cell.n <= 60 && cell.atlasLo !== null && cell.atlasHi !== null)) {
      load("q" + cell.q).catch(() => {});
    }
    if (cell.paper) {
      loadPaperProof("q" + cell.q + "-n" + cell.n + "-k" + cell.k, cell.generation).catch(() => {});
    }
  }

  proof.onclose = () => {
    if (location.hash === "#evidence") {
      try { history.replaceState(null, "", location.pathname + location.search); } catch { /* Local copies. */ }
    }
  };
  document.getElementById("dx-close").onclick = () => proof.close();
  const openBtn = document.getElementById("dx-open-proof");
  const readoutBtn = document.getElementById("dx-readout");
  openBtn.onclick = show;
  readoutBtn.onclick = show;
  for (const btn of [openBtn, readoutBtn]) {
    btn.addEventListener("pointerenter", prefetchSelection);
    btn.addEventListener("focus", prefetchSelection);
  }
  document.getElementById("dx").addEventListener("distance-selection", event => {
    selection = event.detail;
    document.getElementById("dx-proof-label").textContent = parameters(selection) + " · d = " +
      (selection.lo === selection.hi ? selection.lo : selection.lo + "–" + selection.hi);
    if (selection.open) show();
    else if (!(navigator.connection && navigator.connection.saveData)) {
      if (typeof requestIdleCallback === "function") requestIdleCallback(prefetchSelection, {timeout: 1500});
      else setTimeout(prefetchSelection, 400);
    }
  });
})();
