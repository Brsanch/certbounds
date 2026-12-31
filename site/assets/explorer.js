// The current grid covers all alphabets through the expanded horizon and resolves legacy links.
(() => {
  "use strict";
  const BAND_SIZE = 60;
  const el = id => document.getElementById("dx-" + id);
  const root = document.getElementById("dx");
  const grid = el("grid"), scroller = el("scroll"), map = el("map");
  const bandSelect = el("band"), filter = el("filter");
  const fmt = n => n.toLocaleString("en-US");
  const distance = (lo, hi) => lo === hi ? String(lo) : lo + "–" + hi;
  const cellKey = (row, logical) => row * 1024 + logical;

  const atlasGroups = new Map();
  for (const line of el("data").textContent.trim().split("\n").slice(1)) {
    const [qv, nv, kv, , b, c, d, e] = line.split(",").map(Number);
    if (!atlasGroups.has(qv)) atlasGroups.set(qv, []);
    const rows = atlasGroups.get(qv);
    if (!rows[nv]) rows[nv] = [];
    rows[nv][kv] = {n: nv, k: kv, previous: [c, b], atlas: [d, e]};
  }

  let expandedSummary = null;
  const expandedEl = el("expanded");
  if (expandedEl && expandedEl.textContent.trim()) {
    try {
      const parsed = JSON.parse(expandedEl.textContent);
      if (parsed && parsed.generation && parsed.by_q && parsed.max_n_by_q && Array.isArray(parsed.qs)) {
        expandedSummary = parsed;
      }
    } catch {
      expandedSummary = null;
    }
  }
  const hasExpanded = expandedSummary !== null;
  const alphabets = hasExpanded ? expandedSummary.qs.map(Number) : Array.from(atlasGroups.keys());
  const alphabetSet = new Set(alphabets);
  const maxNFor = alphabet => hasExpanded ? Number(expandedSummary.max_n_by_q[String(alphabet)]) : 60;
  const bandStartFor = row => Math.floor((row - 1) / BAND_SIZE) * BAND_SIZE + 1;

  const paperOption = filter.querySelector('option[value="paper"]');
  if (paperOption) {
    const hasPaper = Boolean(hasExpanded && expandedSummary.paper);
    paperOption.hidden = !hasPaper;
    paperOption.disabled = !hasPaper;
  }

  const params = new URLSearchParams(location.search);
  const initial = (name, fallback) => /^\d+$/.test(params.get(name)) ? Number(params.get(name)) : fallback;
  const defaultQ = alphabetSet.has(5) ? 5 : alphabets[0];
  let q = alphabetSet.has(initial("q", defaultQ)) ? initial("q", defaultQ) : defaultQ;
  let n = Math.min(maxNFor(q), Math.max(1, initial("n", 28)));
  let k = Math.min(n, Math.max(0, initial("k", 19)));
  let bandStart = bandStartFor(n);
  let bandEnd = Math.min(maxNFor(q), bandStart + BAND_SIZE - 1);
  const state = {
    axis: params.get("axis") === "r" ? "r" : "k",
    size: params.get("size") === "fit" ? "fit" : "numbers",
  };
  if (Array.from(filter.options).some(opt => opt.value === params.get("filter") && !opt.hidden && !opt.disabled)) {
    filter.value = params.get("filter");
  }

  const column = (row, value) => state.axis === "r" ? row - value : value;
  const pct = (part, total) => total > 0 ? (part * 100 / total).toFixed(1) + "%" : "0.0%";
  const mark = (node, pressed) => node.setAttribute("aria-pressed", String(pressed));
  const brush = document.createElement("canvas");
  brush.width = map.width;
  brush.height = map.height;
  const paint = brush.getContext("2d");
  const ctx = map.getContext("2d");
  const styles = getComputedStyle(root);
  const colors = Object.fromEntries(["exact", "new", "open", "wide"].map(key => [key, styles.getPropertyValue("--" + key)]));
  const cells = new Map();
  const expandedCache = new Map();
  const expandedInFlight = new Map();
  let activeFetchToken = 0;
  let activeFeed = null;
  let selected = null;

  function syncLimits() {
    const maxN = maxNFor(q);
    el("n").max = String(maxN);
    el("k").max = String(maxN);
    if (n > maxN) n = maxN;
    if (n < 1) n = 1;
    if (k > n) k = n;
    if (k < 0) k = 0;
  }

  function syncBandOptions() {
    const maxN = maxNFor(q);
    bandStart = bandStartFor(n);
    bandEnd = Math.min(maxN, bandStart + BAND_SIZE - 1);
    if (!hasExpanded || maxN <= BAND_SIZE) {
      bandSelect.hidden = true;
      bandSelect.replaceChildren();
      return;
    }
    const frag = document.createDocumentFragment();
    for (let start = 1; start <= maxN; start += BAND_SIZE) {
      const end = Math.min(maxN, start + BAND_SIZE - 1);
      const opt = document.createElement("option");
      opt.value = String(start);
      opt.textContent = "n " + start + "–" + end;
      frag.append(opt);
    }
    bandSelect.replaceChildren(frag);
    bandSelect.value = String(bandStart);
    bandSelect.hidden = false;
  }

  function coverage() {
    let exact = 0, total = 0;
    for (const alphabet of alphabets) {
      let count, countTotal, maxN;
      if (hasExpanded) {
        const stats = expandedSummary.by_q[String(alphabet)];
        count = stats.union_exact;
        countTotal = stats.total_cells;
        maxN = stats.max_n;
      } else {
        const items = atlasGroups.get(alphabet).flat();
        count = items.filter(c => c.atlas[0] === c.atlas[1]).length;
        countTotal = items.length;
        maxN = 60;
      }
      exact += count;
      total += countTotal;
      const ratio = pct(count, countTotal);
      const text = fmt(count) + " of " + fmt(countTotal) + " exact";
      let button = el("qs").querySelector('[data-q="' + alphabet + '"]');
      if (!button) {
        button = document.createElement("button");
        button.textContent = alphabet;
        button.dataset.q = alphabet;
        button.onclick = () => {
          q = alphabet;
          syncLimits();
          render();
        };
        el("qs").append(button);
      }
      mark(button, q === alphabet);
      button.title = "q = " + alphabet + " (n ≤ " + maxN + ") · " + text + " (" + ratio + ")";
      button.setAttribute("aria-label", button.title);
      button.style.setProperty("--portion", ratio);
      if (q === alphabet) {
        el("summary").textContent = "q = " + q + " (n ≤ " + maxN + ") · " + ratio + " exact";
        el("bar").style.setProperty("--portion", ratio);
        el("percent").textContent = text + " · " + fmt(countTotal - count) + " open";
      }
    }
    el("exact").textContent = fmt(hasExpanded ? expandedSummary.all_union_exact : exact);
    el("open").textContent = fmt(hasExpanded ? expandedSummary.all_union_open : total - exact);
  }

  function cellInfo(alphabet, row, logical, feed) {
    const atlasCell = row <= 60 ? atlasGroups.get(alphabet)?.[row]?.[logical] || null : null;
    if (hasExpanded) {
      const cid = "q" + alphabet + "-n" + row + "-k" + logical;
      const [lo, hi, tag] = feed.cells[cid];
      const paper = feed.paper_bounds?.[cid] || null;
      const atlasLo = atlasCell ? atlasCell.atlas[0] : null;
      const atlasHi = atlasCell ? atlasCell.atlas[1] : null;
      const better = atlasCell !== null && (lo > atlasLo || hi < atlasHi);
      const exact = lo === hi;
      return {lo, hi, tag, paper, atlasLo, atlasHi, better, exact, closed: exact && better};
    }
    const [lo, hi] = atlasCell.atlas;
    const [prevLo, prevHi] = atlasCell.previous;
    const exact = lo === hi;
    const better = lo > prevLo || hi < prevHi;
    return {lo, hi, tag: null, paper: null, atlasLo: lo, atlasHi: hi, better, exact, closed: exact && better};
  }

  function matchesFilter(info) {
    switch (filter.value) {
      case "open": return !info.exact;
      case "exact": return info.exact;
      case "better": return info.better;
      case "closed": return info.closed;
      case "paper": return Boolean(info.paper);
      default: return true;
    }
  }

  function drawMap() {
    if (root.hidden || !grid.offsetWidth) return;
    ctx.drawImage(brush, 0, 0);
    const maxN = maxNFor(q);
    const cellW = map.width / (maxN + 1);
    const cellH = map.height / maxN;
    if (maxN > BAND_SIZE) {
      const by0 = (bandStart - 1) * cellH;
      const bh = (bandEnd - bandStart + 1) * cellH;
      ctx.fillStyle = "rgba(130, 170, 255, 0.10)";
      ctx.fillRect(0, by0, map.width, bh);
      ctx.strokeStyle = "rgba(130, 170, 255, 0.35)";
      ctx.lineWidth = 1;
      ctx.beginPath();
      ctx.moveTo(0, by0 + 0.5);
      ctx.lineTo(map.width, by0 + 0.5);
      ctx.moveTo(0, by0 + bh - 0.5);
      ctx.lineTo(map.width, by0 + bh - 0.5);
      ctx.stroke();
    }
    const corner = grid.rows[0]?.cells[0];
    if (corner && cells.size) {
      const bandCols = bandEnd + 1;
      const bandRows = bandEnd - bandStart + 1;
      const colPx = (grid.offsetWidth - corner.offsetWidth) / bandCols;
      const rowPx = (grid.offsetHeight - corner.offsetHeight) / bandRows;
      if (colPx > 0 && rowPx > 0) {
        const visColStart = Math.max(0, scroller.scrollLeft / colPx);
        const visColSpan = Math.min(bandCols - visColStart, Math.max(0, scroller.clientWidth - corner.offsetWidth) / colPx);
        const visRowStart = (bandStart - 1) + Math.max(0, scroller.scrollTop / rowPx);
        const visRowSpan = Math.min(bandEnd - visRowStart, Math.max(0, scroller.clientHeight - corner.offsetHeight) / rowPx);
        ctx.strokeStyle = "#bcd3ee";
        ctx.lineWidth = 2;
        ctx.strokeRect(
          visColStart * cellW + 1,
          visRowStart * cellH + 1,
          Math.max(4, visColSpan * cellW - 2),
          Math.max(4, visRowSpan * cellH - 2)
        );
      }
      const mx = (column(n, k) + 0.5) * cellW;
      const my = (n - 0.5) * cellH;
      ctx.fillStyle = "white";
      ctx.fillRect(Math.round(mx - 4), Math.round(my - 4), 8, 8);
      ctx.strokeStyle = "#0c111b";
      ctx.lineWidth = 1;
      ctx.strokeRect(Math.round(mx - 4.5), Math.round(my - 4.5), 9, 9);
    }
  }

  function provenanceText(row, info) {
    if (!hasExpanded) return "";
    if (info.paper) {
      const method = info.paper.batch === 33 ? "Quotient hyperplane proof" : "Binary shadow proof";
      const suffix = info.paper.matched ? " + attaining matrix" : "";
      const delta = info.better && info.atlasLo !== null
        ? " · tightened from " + distance(info.atlasLo, info.atlasHi)
        : "";
      return method + suffix + " (batch " + info.paper.batch + ")" + delta + ".";
    }
    if (info.better && info.atlasLo !== null) {
      return "Tightened from " + distance(info.atlasLo, info.atlasHi) + " in the n ≤ 60 atlas.";
    }
    if (row <= 30 && info.tag === "v1_core") {
      return "Core registry (n ≤ 30) · full certificate trace available.";
    }
    if (row <= 60) {
      return "Distance atlas (n ≤ 60) · full proof trace available.";
    }
    return "Expanded archive (n > 60) · verified standalone table.";
  }

  function select(row, logical, center = false, open = false) {
    const maxN = maxNFor(q);
    n = Math.min(maxN, Math.max(1, row));
    k = Math.min(n, Math.max(0, logical));
    if (hasExpanded && !activeFeed) return;
    if (n < bandStart || n > bandEnd) {
      syncBandOptions();
      renderTable(activeFeed, open, false);
      return;
    }
    if (selected) selected.removeAttribute("aria-current");
    for (const th of grid.querySelectorAll(".dx-axis")) th.classList.remove("dx-axis");
    selected = cells.get(cellKey(n, k));
    if (!selected) return;
    selected.setAttribute("aria-current", "true");
    const rowEl = grid.rows[n - bandStart + 1];
    if (rowEl && rowEl.cells[0]) rowEl.cells[0].classList.add("dx-axis");
    const colTh = grid.rows[0]?.cells[1 + column(n, k)];
    if (colTh) colTh.classList.add("dx-axis");

    const info = cellInfo(q, n, k, activeFeed);
    const {lo, hi} = info;
    const label = "q = " + q + "   ·   n = " + n + "   ·   k = " + k;
    el("label").textContent = label;
    el("readout").textContent = label + "  ·  d = " + distance(lo, hi) + "  ·  Evidence →";
    el("distance").textContent = "d = " + distance(lo, hi);
    el("meaning").textContent = lo === hi
      ? "Exact distance. The lower and upper bounds agree."
      : "The best distance is at least " + lo + " and at most " + hi + ".";

    const prov = provenanceText(n, info);
    const provEl = el("provenance");
    if (provEl) {
      provEl.textContent = prov;
      provEl.hidden = !prov;
    }
    el("open-proof").disabled = false;
    el("readout").disabled = false;

    el("history").href = n <= 60 ? "atlas/?q=" + q + "&n=" + n + "&k=" + k : "atlas/";
    el("history").textContent = n <= 60 ? "Version history ↗" : "n ≤ 60 history ↗";
    const tableLink = el("table-link");
    if (tableLink) {
      if (hasExpanded) {
        tableLink.href = "expanded/?q=" + q + "&n=" + n + "&k=" + k + "#evidence";
        tableLink.hidden = false;
      } else {
        tableLink.hidden = true;
      }
    }

    el("n").value = n;
    el("k").value = k;
    el("k").setCustomValidity("");
    if (center && state.size !== "fit") {
      scroller.scrollTop = selected.offsetTop - scroller.clientHeight / 2;
      scroller.scrollLeft = selected.offsetLeft - scroller.clientWidth / 2;
    }
    drawMap();
    if (root.hidden) return;
    const url = new URL(location.href);
    url.searchParams.delete("source");
    url.hash = "";
    for (const [key, value] of Object.entries({q, n, k, ...state, filter: filter.value})) {
      url.searchParams.set(key, value);
    }
    try { history.replaceState(null, "", url); } catch { /* Local copies may disallow URL changes. */ }
    root.dispatchEvent(new CustomEvent("distance-selection", {
      detail: {
        q, n, k, lo, hi,
        tag: info.tag,
        atlasLo: info.atlasLo,
        atlasHi: info.atlasHi,
        paper: info.paper,
        hasExpanded,
        generation: hasExpanded ? expandedSummary.generation : null,
        expandedSummary,
        open,
      }
    }));
  }

  function showStatus(message, retryable = false) {
    cells.clear();
    selected = null;
    grid.classList.remove("dx-fit", "dx-wide-cols");
    const body = document.createElement("tbody");
    const tr = body.insertRow();
    const td = tr.insertCell();
    td.className = "dx-status-msg";
    td.textContent = message;
    if (retryable) {
      const btn = document.createElement("button");
      btn.type = "button";
      btn.textContent = "Retry";
      btn.onclick = () => render();
      td.append(btn);
    }
    grid.replaceChildren(body);
    el("count").textContent = "q = " + q + (retryable ? " · unavailable" : " · loading…");
    el("label").textContent = "q = " + q + "   ·   n = " + n + "   ·   k = " + k;
    el("distance").textContent = retryable ? "—" : "Loading…";
    el("meaning").textContent = message;
    const provEl = el("provenance");
    if (provEl) provEl.hidden = true;
    el("open-proof").disabled = true;
    el("readout").disabled = true;
    el("readout").textContent = "q = " + q + " · " + message;
    paint.fillStyle = "#0c111b";
    paint.fillRect(0, 0, brush.width, brush.height);
    drawMap();
  }

  function renderTable(feed, open = false, jumpToFirstMatch = false) {
    activeFeed = feed;
    const maxN = maxNFor(q);
    syncBandOptions();
    const bandRows = bandEnd - bandStart + 1;

    grid.classList.toggle("dx-fit", state.size === "fit");
    grid.classList.toggle("dx-wide-cols", bandEnd > 100);
    grid.style.setProperty("--rows", String(bandRows));
    cells.clear();
    selected = null;

    const cellW = map.width / (maxN + 1);
    const cellH = map.height / maxN;
    paint.fillStyle = "#0c111b";
    paint.fillRect(0, 0, brush.width, brush.height);

    let shownTotal = 0;
    let shownBand = 0;
    let firstMatch = null;
    for (let i = 1; i <= maxN; i++) {
      const y0 = Math.floor((i - 1) * cellH);
      const y1 = Math.ceil(i * cellH);
      const ph = Math.max(1, y1 - y0);
      const inBand = i >= bandStart && i <= bandEnd;
      for (let j = 0; j <= i; j++) {
        const logical = column(i, j);
        const info = cellInfo(q, i, logical, feed);
        const show = matchesFilter(info);
        if (show) {
          shownTotal++;
          if (inBand) shownBand++;
          if (!firstMatch) firstMatch = [i, logical];
        }
        paint.fillStyle = show
          ? colors[info.closed ? "new" : info.exact ? "exact" : info.hi - info.lo === 1 ? "open" : "wide"]
          : "#1b2639";
        const x0 = Math.floor(j * cellW);
        const x1 = Math.ceil((j + 1) * cellW);
        paint.fillRect(x0, y0, Math.max(1, x1 - x0), ph);
      }
    }

    if (jumpToFirstMatch && shownTotal > 0 && shownBand === 0 && firstMatch) {
      n = firstMatch[0];
      k = firstMatch[1];
      renderTable(feed, open, false);
      return;
    }

    const header = document.createElement("thead");
    const body = document.createElement("tbody");
    function heading(tr, text, scope) {
      const node = document.createElement("th");
      const label = document.createElement("span");
      label.textContent = text;
      node.append(label);
      node.scope = scope;
      tr.append(node);
    }
    const head = header.insertRow();
    heading(head, "n / " + state.axis, "col");
    for (let j = 0; j <= bandEnd; j++) heading(head, j, "col");

    for (let i = bandStart; i <= bandEnd; i++) {
      const tr = body.insertRow();
      heading(tr, i, "row");
      for (let j = 0; j <= i; j++) {
        const logical = column(i, j);
        const info = cellInfo(q, i, logical, feed);
        const show = matchesFilter(info);
        const td = tr.insertCell();
        td.textContent = distance(info.lo, info.hi);
        td.title = "q = " + q + ", n = " + i + ", k = " + logical + ", r = " + (i - logical) + " · d = " + td.textContent;
        td.setAttribute("aria-label", td.title);
        td.className = info.closed ? "dx-c" : info.exact ? "dx-e" : info.hi - info.lo === 1 ? "dx-o" : "dx-w";
        td.classList.toggle("dx-dim", !show);
        td.dataset.n = i;
        td.dataset.k = logical;
        cells.set(cellKey(i, logical), td);
      }
    }

    if (maxN > BAND_SIZE) {
      if (filter.value === "all") {
        el("count").textContent = "q = " + q + " · n " + bandStart + "–" + bandEnd + " (" + fmt(shownTotal) + " cells)";
      } else if (filter.value === "paper" && shownTotal === 0) {
        el("count").textContent = "q = " + q + " · 0 paper proofs (paper covers q = 2, 3)";
      } else {
        el("count").textContent = "q = " + q + " · " + fmt(shownTotal) + " highlighted (" + fmt(shownBand) + " in n " + bandStart + "–" + bandEnd + ")";
      }
    } else {
      el("count").textContent = "q = " + q + " · " + fmt(shownTotal) + (filter.value === "all" ? " cells" : " highlighted");
    }

    grid.replaceChildren(header, body);
    select(n, k, true, open === true);
  }

  async function render(open = false, jumpToFirstMatch = false) {
    const token = ++activeFetchToken;
    syncLimits();
    coverage();
    for (const name of Object.keys(state)) {
      for (const button of root.querySelectorAll("[data-" + name + "]")) {
        mark(button, button.dataset[name] === state[name]);
      }
    }
    syncBandOptions();
    if (!hasExpanded) {
      renderTable(null, open, jumpToFirstMatch);
      return;
    }
    const alphabet = q;
    const maxN = maxNFor(alphabet);
    if (expandedCache.has(alphabet)) {
      renderTable(expandedCache.get(alphabet), open, jumpToFirstMatch);
      return;
    }
    activeFeed = null;
    showStatus("Loading q = " + alphabet + " bounds (n ≤ " + maxN + ")…", false);
    const version = "?v=" + encodeURIComponent(expandedSummary.generation);
    try {
      if (!expandedInFlight.has(alphabet)) {
        expandedInFlight.set(alphabet, fetch("api/expanded/q" + alphabet + ".json" + version)
          .then(response => {
            if (!response.ok) throw new Error("HTTP " + response.status);
            return response.json();
          })
          .finally(() => expandedInFlight.delete(alphabet)));
      }
      const data = await expandedInFlight.get(alphabet);
      if (token !== activeFetchToken) return;
      if (data.generation !== expandedSummary.generation) {
        throw new Error("page and data versions differ");
      }
      if (data.q !== alphabet || data.max_n !== maxN ||
          Object.keys(data.cells).length !== maxN * (maxN + 3) / 2) {
        throw new Error("inconsistent bounds feed");
      }
      expandedCache.set(alphabet, data);
      renderTable(data, open, jumpToFirstMatch);
    } catch (err) {
      if (token !== activeFetchToken) return;
      expandedCache.delete(alphabet);
      showStatus("Failed to load q = " + alphabet + " (" + err.message + ").", true);
    }
  }

  for (const key of Object.keys(state)) {
    for (const btn of root.querySelectorAll("[data-" + key + "]")) {
      btn.onclick = () => { state[key] = btn.dataset[key]; render(); };
    }
  }
  filter.onchange = () => render(false, true);
  bandSelect.onchange = () => {
    const start = Number(bandSelect.value);
    const maxN = maxNFor(q);
    const end = Math.min(maxN, start + BAND_SIZE - 1);
    if (n < start) n = start;
    else if (n > end) n = end;
    if (k > n) k = n;
    bandStart = start;
    bandEnd = end;
    if (!hasExpanded || activeFeed) renderTable(activeFeed, false, false);
    else render();
  };
  el("jump").oninput = () => el("k").setCustomValidity("");
  el("jump").onsubmit = event => {
    event.preventDefault();
    const row = el("n").valueAsNumber, logical = el("k").valueAsNumber;
    if (logical > row) {
      el("k").setCustomValidity("Choose k from 0 through n.");
      el("k").reportValidity();
    } else select(row, logical, true);
  };
  grid.onclick = event => {
    const td = event.target.closest("td[data-n]");
    if (td) {
      scroller.focus({preventScroll: true});
      select(Number(td.dataset.n), Number(td.dataset.k), false, true);
    }
  };
  scroller.onkeydown = event => {
    if (event.key === "Enter" || event.key === " ") {
      event.preventDefault();
      if (!el("open-proof").disabled) el("open-proof").click();
      return;
    }
    const delta = {ArrowLeft: [0, -1], ArrowRight: [0, 1], ArrowUp: [-1, 0], ArrowDown: [1, 0]}[event.key];
    if (!delta) return;
    event.preventDefault();
    const maxN = maxNFor(q);
    const i = Math.max(1, Math.min(maxN, n + delta[0]));
    const j = Math.max(0, Math.min(i, column(n, k) + delta[1]));
    select(i, column(i, j), true);
  };
  map.onclick = event => {
    if (!map.clientWidth || !map.clientHeight) return;
    const maxN = maxNFor(q);
    const i = Math.max(1, Math.min(maxN, 1 + Math.floor(maxN * event.offsetY / map.clientHeight)));
    const j = Math.max(0, Math.min(i, Math.floor((maxN + 1) * event.offsetX / map.clientWidth)));
    select(i, column(i, j), true);
  };
  scroller.addEventListener("scroll", drawMap, {passive: true});
  window.addEventListener("resize", drawMap);

  function route() {
    const legacy = location.hash.match(/^#cell=q(\d+)-n(\d+)-k(\d+)$/);
    if (legacy) {
      const [a, b, c] = legacy.slice(1).map(Number);
      if (alphabetSet.has(a) && b >= 1 && b <= maxNFor(a) && c >= 0 && c <= b) [q, n, k] = [a, b, c];
    }
    root.hidden = false;
    render(Boolean(legacy) || location.hash === "#evidence");
  }

  // Old archive bookmarks open the same selection in version history.
  if (params.get("source") === "archive" && (!location.hash || location.hash === "#grid")) {
    const historyParams = new URLSearchParams();
    for (const key of ["q", "n", "k"]) {
      if (params.has(key)) historyParams.set(key, String({q, n, k}[key]));
    }
    historyParams.set("scope", "all");
    location.replace("atlas/?" + historyParams);
    return;
  }
  window.addEventListener("hashchange", route);
  route();
})();
