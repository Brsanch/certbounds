(function () {
  "use strict";

  const main = document.querySelector(".exp-main");
  if (!main) return;
  const base = main.dataset.extBase || "../";
  const generation = main.dataset.generation;
  const version = "?v=" + encodeURIComponent(generation);
  const byId = id => document.getElementById(id);
  const qSelect = byId("exp-q-select");
  const range = byId("exp-n-range");
  const status = byId("exp-status-filter");
  const source = byId("exp-source-filter");
  const nInput = byId("exp-n-filter");
  const kInput = byId("exp-k-filter");
  const tbody = byId("exp-table-body");
  const statusText = byId("exp-status-text");
  const evidence = byId("evidence");
  const pages = byId("exp-pages");
  const pageInput = byId("exp-page");
  const prev = byId("exp-previous");
  const next = byId("exp-next");
  const labels = {v1_core: "Core", union: "Tightened", atlas: "Atlas", expanded_tier1: "Expanded"};
  const pageSize = 100;
  const cache = new Map();
  const inFlight = new Map();
  let activeFetchToken = 0;
  let page = 1;

  function element(tag, text, className) {
    const el = document.createElement(tag);
    if (text !== undefined) el.textContent = text;
    if (className) el.className = className;
    return el;
  }

  function link(url, text) {
    const a = element("a", text);
    a.href = url;
    return a;
  }

  function selectIfValid(control, value) {
    if (Array.from(control.options).some(opt => opt.value === value && !opt.disabled)) {
      control.value = value;
      return true;
    }
    return false;
  }

  function updateLimits() {
    const max = Number(qSelect.selectedOptions[0].dataset.maxN);
    nInput.max = kInput.max = String(max);
    for (const option of range.options) {
      if (option.value === "all") {
        option.textContent = "All · 1–" + max;
      } else {
        const [lo, hi] = option.value.split("-").map(Number);
        option.hidden = option.disabled = lo > max;
        option.textContent = lo + "–" + Math.min(hi, max);
      }
    }
    if (range.selectedOptions[0].disabled) range.value = "all";
    for (const input of [nInput, kInput]) {
      if (input.valueAsNumber > max) input.value = "";
    }
  }

  function applyQueryParams() {
    const params = new URLSearchParams(location.search);
    selectIfValid(qSelect, params.get("q"));
    updateLimits();
    selectIfValid(range, params.get("range"));
    const legacy = params.get("status");
    if (!selectIfValid(status, legacy) && !params.has("source")) selectIfValid(source, legacy);
    selectIfValid(source, params.get("source"));
    for (const [key, input] of [["n", nInput], ["k", kInput]]) {
      const value = params.get(key);
      if (/^\d+$/.test(value)) input.value = value;
    }
    if (nInput.value) range.value = "all";
    const requested = Number(params.get("page"));
    if (Number.isSafeInteger(requested) && requested > 0) page = requested;
  }

  function syncUrlFromControls() {
    const params = new URLSearchParams({q: qSelect.value});
    if (range.value !== "all") params.set("range", range.value);
    if (status.value !== "all") params.set("status", status.value);
    if (source.value !== "all") params.set("source", source.value);
    if (nInput.value) params.set("n", nInput.value);
    if (kInput.value) params.set("k", kInput.value);
    if (page > 1) params.set("page", page);
    try {
      history.replaceState(null, "", "?" + params + (evidence.hidden ? "" : "#evidence"));
    } catch (_) {
      // Browsers can restrict history changes in sandboxed previews.
    }
  }

  function showPlaceholderRow(msg) {
    const row = element("tr");
    const td = element("td", msg, "ext-empty");
    td.colSpan = 8;
    row.append(td);
    tbody.replaceChildren(row);
    evidence.hidden = pages.hidden = true;
    statusText.textContent = msg;
  }

  function cellQuery(q, n, k) {
    return "?q=" + q + "&n=" + n + "&k=" + k + "#evidence";
  }

  function showEvidence(q, n, k, cid, entry, paper) {
    const [lo, hi, tag] = entry;
    const result = lo === hi ? "Exact distance " + lo : "Distance between " + lo + " and " + hi;
    const title = element("h3", cid + " · " + result);
    const links = element("div", undefined, "exp-links");
    evidence.replaceChildren(title);
    if (paper) {
      const method = paper.batch === 33 ? "The quotient hyperplane proof" : "The binary shadow proof";
      const lower = paper.matched ? " The supplied matrix attains distance " + paper.upper + "." : "";
      evidence.append(element("p", method + " (batch " + paper.batch + ") excludes distance " +
        (paper.upper + 1) + " or higher." + lower));
      links.append(
        link(base + "api/expanded/paper/" + cid + ".json" + version,
          paper.matched ? "Certificate + matrix (JSON)" : "Certificate (JSON)"),
        link(byId("exp-comparison").href + "?plain=1#L" + paper.line, "Table row " + paper.line),
        link(byId("exp-verifier").href, "Exact verifier"),
        link(byId("exp-doi").href, byId("exp-doi").textContent)
      );
    } else {
      evidence.append(element("p", labels[tag] + " · Lower bound " + lo + " · Upper bound " + hi));
    }
    if (n <= 30 && q <= 9) links.append(link(base + "q" + q + "/n" + n + "/k" + k + "/", "Core record"));
    if (main.dataset.hasAtlas === "1") {
      links.append(link(base + cellQuery(q, n, k), n <= 60 ? "Grid & atlas evidence" : "Open in 2D grid"));
    }
    links.append(link(base + "api/expanded/q" + q + ".json" + version, "q" + q + ".json"),
      link(byId("exp-archive").href, "Standalone archive"));
    evidence.append(links);
    evidence.hidden = false;
  }

  function rowFor(q, n, k, cid, entry, paper) {
    const [lo, hi, tag] = entry;
    const row = element("tr", undefined, lo === hi ? "ext-row-exact" : "");
    const cell = element("td", undefined, "mono");
    cell.append(link(cellQuery(q, n, k), cid));
    row.append(cell);
    for (const value of [n, k, lo, hi, hi - lo]) row.append(element("td", value, "mono"));
    row.append(element("td", lo === hi ? "Exact" : "Open", "exp-state"));
    const label = element("td");
    label.append(element("span", labels[tag], "ext-tag ext-tag-" + tag));
    if (paper) label.append(" ", link(cellQuery(q, n, k), "Proof"));
    row.append(label);
    return row;
  }

  function render(data) {
    const q = data.q;
    const max = data.max_n;
    let [first, last] = range.value === "all" ? [1, max] : range.value.split("-").map(Number);
    last = Math.min(last, max);
    if (!nInput.validity.valid) return showPlaceholderRow("Enter a length from 1 to " + max + ".");
    if (nInput.value) first = last = nInput.valueAsNumber;
    if (!kInput.validity.valid || kInput.valueAsNumber > last) {
      return showPlaceholderRow("Enter a dimension from 0 to " + last + ".");
    }
    const dimension = kInput.value ? kInput.valueAsNumber : null;
    const proofs = data.paper_bounds || {};
    const rows = [];
    for (let n = last; n >= first; n -= 1) {
      for (let k = dimension ?? 0; k <= (dimension ?? n) && k <= n; k += 1) {
        const cid = "q" + q + "-n" + n + "-k" + k;
        const [lo, hi, tag] = data.cells[cid];
        if (status.value === "exact" && lo !== hi) continue;
        if (status.value === "open" && lo === hi) continue;
        if (source.value === "paper" ? !proofs[cid] : source.value !== "all" && tag !== source.value) continue;
        rows.push([n, k, cid]);
      }
    }

    if (!rows.length) {
      const message = source.value === "paper" && !data.paper_bounds
        ? "The paper covers q = 2 and q = 3. Choose one of these alphabets."
        : "No cells match. Reset filters to see all lengths.";
      return showPlaceholderRow(message);
    }
    const totalPages = Math.ceil(rows.length / pageSize);
    page = Math.min(page, totalPages);
    pageInput.value = String(page);
    pageInput.max = String(totalPages);
    pages.hidden = totalPages <= 1;
    prev.disabled = page === 1;
    next.disabled = page === totalPages;
    byId("exp-page-count").textContent = "of " + totalPages;
    const start = (page - 1) * pageSize;
    const stop = Math.min(start + pageSize, rows.length);
    const frag = document.createDocumentFragment();
    for (const [n, k, cid] of rows.slice(start, stop)) {
      frag.append(rowFor(q, n, k, cid, data.cells[cid], proofs[cid]));
    }
    tbody.replaceChildren(frag);
    tbody.closest(".exp-scroll").scrollTop = 0;
    evidence.hidden = true;
    if (rows.length === 1) {
      const [n, k, cid] = rows[0];
      showEvidence(q, n, k, cid, data.cells[cid], proofs[cid]);
    }
    const prefix = totalPages > 1 ? (start + 1).toLocaleString() + "–" + stop.toLocaleString() + " of " : "";
    statusText.textContent = "q = " + q + " · " + prefix + rows.length.toLocaleString() +
      (rows.length === 1 ? " cell" : " cells");
  }

  async function loadAndRender(sync = true) {
    const token = ++activeFetchToken;
    const key = qSelect.value;
    try {
      if (!cache.has(key)) {
        showPlaceholderRow("Loading q = " + key + "…");
        if (!inFlight.has(key)) {
          inFlight.set(key, fetch(base + "api/expanded/q" + key + ".json" + version)
            .then(response => {
              if (!response.ok) throw new Error("HTTP " + response.status);
              return response.json();
            }).finally(() => inFlight.delete(key)));
        }
        const data = await inFlight.get(key);
        if (token !== activeFetchToken) return;
        const max = Number(nInput.max);
        if (!generation || data.generation !== generation) {
          throw new Error("page and data versions differ");
        }
        if (data.q !== Number(key) || data.max_n !== max ||
            Object.keys(data.cells).length !== max * (max + 3) / 2) {
          throw new Error("inconsistent bounds feed");
        }
        cache.set(key, data);
      }
      render(cache.get(key));
    } catch (err) {
      if (token !== activeFetchToken) return;
      cache.delete(key);
      showPlaceholderRow("Failed to load q = " + key + " (" + err.message + "). Reload to retry.");
    }
    if (sync) syncUrlFromControls();
    else if (location.hash === "#evidence" && !evidence.hidden) {
      evidence.scrollIntoView({block: "nearest"});
    }
  }

  function changeFilter(event) {
    if (event.target === qSelect) updateLimits();
    if (event.target === nInput && nInput.value) range.value = "all";
    if (event.target === range) nInput.value = "";
    page = 1;
    loadAndRender();
  }

  applyQueryParams();
  for (const control of [qSelect, range, source, status]) control.addEventListener("change", changeFilter);
  for (const input of [nInput, kInput]) input.addEventListener("input", changeFilter);
  byId("exp-reset").addEventListener("click", () => {
    range.value = source.value = status.value = "all";
    nInput.value = kInput.value = "";
    page = 1;
    loadAndRender();
  });
  prev.addEventListener("click", () => { page -= 1; loadAndRender(); });
  next.addEventListener("click", () => { page += 1; loadAndRender(); });
  pageInput.addEventListener("change", () => {
    if (pageInput.value && pageInput.validity.valid) page = pageInput.valueAsNumber;
    loadAndRender();
  });
  loadAndRender(false);
})();
