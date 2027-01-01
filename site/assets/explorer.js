// The current grid covers all alphabets through the expanded horizon and resolves legacy links.
(() => {
  "use strict";
  const FIRST_BAND = 60;
  const UPPER_BAND = 40;
  const el = id => document.getElementById("dx-" + id);
  const root = document.getElementById("dx");
  const grid = el("grid"), scroller = el("scroll"), map = el("map");
  const bandSelect = el("band"), filter = el("filter");
  const fmt = n => n.toLocaleString("en-US");
  const distance = (lo, hi) => lo === hi ? String(lo) : lo + "–" + hi;
  const cellKey = (row, logical) => row * 1024 + logical;
  const triIdx = (row, logical) => ((row - 1) * (row + 2)) / 2 + logical;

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

  // Only parse inline atlas.csv in n <= 60 fallback mode (when expanded feeds are absent).
  const atlasGroups = new Map();
  if (!hasExpanded) {
    const rawCsv = el("data")?.textContent.trim() || "";
    if (rawCsv) {
      for (const line of rawCsv.split("\n").slice(1)) {
        const [qv, nv, kv, , b, c, d, e] = line.split(",").map(Number);
        if (!atlasGroups.has(qv)) atlasGroups.set(qv, []);
        const rows = atlasGroups.get(qv);
        if (!rows[nv]) rows[nv] = [];
        rows[nv][kv] = {n: nv, k: kv, previous: [c, b], atlas: [d, e]};
      }
    }
  }

  const alphabets = hasExpanded ? expandedSummary.qs.map(Number) : Array.from(atlasGroups.keys());
  const alphabetSet = new Set(alphabets);
  const maxNFor = alphabet => hasExpanded ? Number(expandedSummary.max_n_by_q[String(alphabet)]) : 60;

  function bandsFor(maxN) {
    const out = [[1, Math.min(FIRST_BAND, maxN)]];
    for (let s = FIRST_BAND + 1; s <= maxN; s += UPPER_BAND) {
      out.push([s, Math.min(maxN, s + UPPER_BAND - 1)]);
    }
    return out;
  }

  function bandForRow(row, maxN) {
    if (row <= FIRST_BAND) return [1, Math.min(FIRST_BAND, maxN)];
    const start = FIRST_BAND + 1 + Math.floor((row - FIRST_BAND - 1) / UPPER_BAND) * UPPER_BAND;
    return [start, Math.min(maxN, start + UPPER_BAND - 1)];
  }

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
  let [bandStart, bandEnd] = bandForRow(n, maxNFor(q));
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
  const brushImg = paint.createImageData(brush.width, brush.height);
  const brushU32 = new Uint32Array(brushImg.data.buffer);
  const isLE = new Uint8Array(new Uint32Array([1]).buffer)[0] === 1;

  function hexToU32(hex) {
    let h = String(hex || "").trim().replace(/^#/, "");
    if (h.length === 3) h = h[0] + h[0] + h[1] + h[1] + h[2] + h[2];
    const v = parseInt(h, 16) || 0;
    const r = (v >> 16) & 255, g = (v >> 8) & 255, b = v & 255;
    return isLE ? (0xff000000 | (b << 16) | (g << 8) | r) >>> 0 : ((r << 24) | (g << 16) | (b << 8) | 0xff) >>> 0;
  }

  const styles = getComputedStyle(root);
  const colorU32 = {
    exact: hexToU32(styles.getPropertyValue("--exact") || "#13483f"),
    new: hexToU32(styles.getPropertyValue("--new") || "#274684"),
    open: hexToU32(styles.getPropertyValue("--open") || "#593f20"),
    wide: hexToU32(styles.getPropertyValue("--wide") || "#502f4a"),
    dim: hexToU32("#1b2639"),
    bg: hexToU32("#0c111b"),
  };

  const cells = new Map();
  const expandedCache = new Map();
  const expandedInFlight = new Map();
  let activeFetchToken = 0;
  let activeFeed = null;
  let selected = null;
  let mapRaf = 0;
  let idleWarmed = false;
  let brushMeta = {key: "", shownTotal: 0, firstMatch: null};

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
    [bandStart, bandEnd] = bandForRow(n, maxN);
    if (!hasExpanded || maxN <= FIRST_BAND) {
      bandSelect.hidden = true;
      bandSelect.replaceChildren();
      return;
    }
    const bands = bandsFor(maxN);
    if (bandSelect.dataset.maxN !== String(maxN)) {
      const frag = document.createDocumentFragment();
      for (const [start, end] of bands) {
        const opt = document.createElement("option");
        opt.value = String(start);
        opt.textContent = "n " + start + "–" + end;
        frag.append(opt);
      }
      bandSelect.replaceChildren(frag);
      bandSelect.dataset.maxN = String(maxN);
    }
    bandSelect.value = String(bandStart);
    bandSelect.hidden = false;
  }

  function validateGridFeed(data, alphabet) {
    const maxN = maxNFor(alphabet);
    const expected = maxN * (maxN + 3) / 2;
    if (!data || data.generation !== expandedSummary.generation) {
      throw new Error("page and data versions differ");
    }
    if (
      data.q !== alphabet ||
      data.max_n !== maxN ||
      !Array.isArray(data.lo) ||
      !Array.isArray(data.hi) ||
      data.lo.length !== expected ||
      data.hi.length !== expected ||
      typeof data.tag !== "string" ||
      data.tag.length !== expected ||
      !Array.isArray(data.tags)
    ) {
      throw new Error("inconsistent bounds feed");
    }
    return data;
  }

  function fetchGridFeed(alphabet) {
    if (expandedCache.has(alphabet)) return Promise.resolve(expandedCache.get(alphabet));
    if (expandedInFlight.has(alphabet)) return expandedInFlight.get(alphabet);
    const pre = window.__dxPreload;
    let req;
    if (pre && pre.q === alphabet) {
      delete window.__dxPreload;
      req = pre.p.then(res => {
        if (!res || !res.ok) throw (res && res.e) || new Error("preload failed");
        return validateGridFeed(res.d, alphabet);
      });
    } else {
      const version = "?v=" + encodeURIComponent(expandedSummary.generation);
      req = fetch("api/expanded/grid-q" + alphabet + ".json" + version)
        .then(response => {
          if (!response.ok) throw new Error("HTTP " + response.status);
          return response.json();
        })
        .then(data => validateGridFeed(data, alphabet));
    }
    const wrapped = req.then(data => {
      expandedCache.set(alphabet, data);
      return data;
    }).finally(() => {
      expandedInFlight.delete(alphabet);
    });
    expandedInFlight.set(alphabet, wrapped);
    return wrapped;
  }

  function prefetchAlphabet(alphabet) {
    if (!hasExpanded || expandedCache.has(alphabet) || expandedInFlight.has(alphabet)) return;
    if (navigator.connection && navigator.connection.saveData) return;
    fetchGridFeed(alphabet).catch(() => {});
  }

  function warmCommonAlphabets() {
    if (idleWarmed || !hasExpanded) return;
    idleWarmed = true;
    if (navigator.connection && navigator.connection.saveData) return;
    const targets = [2, 3].filter(a => alphabetSet.has(a) && a !== q && !expandedCache.has(a));
    if (!targets.length) return;
    const run = () => { for (const a of targets) prefetchAlphabet(a); };
    if (typeof requestIdleCallback === "function") requestIdleCallback(run, {timeout: 1500});
    else setTimeout(run, 300);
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
        button.onpointerenter = () => prefetchAlphabet(alphabet);
        button.onfocus = () => prefetchAlphabet(alphabet);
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
    if (hasExpanded) {
      const idx = triIdx(row, logical);
      const lo = feed.lo[idx];
      const hi = feed.hi[idx];
      const tag = feed.tags[feed.tag.charCodeAt(idx) - 48] || "expanded_tier1";
      let atlasLo = null, atlasHi = null, better = false;
      if (row <= (feed.atlas_max_n || 0)) {
        const delta = feed.atlas_deltas && feed.atlas_deltas[idx];
        if (delta) {
          atlasLo = delta[0];
          atlasHi = delta[1];
          better = lo > atlasLo || hi < atlasHi;
        } else {
          atlasLo = lo;
          atlasHi = hi;
        }
      }
      const pRow = feed.paper && feed.paper[idx];
      const paper = pRow ? {upper: pRow[0], matched: Boolean(pRow[1]), batch: pRow[2], line: pRow[3]} : null;
      const exact = lo === hi;
      return {lo, hi, tag, paper, atlasLo, atlasHi, better, exact, closed: exact && better};
    }
    const atlasCell = atlasGroups.get(alphabet)[row][logical];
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

  function paintMinimap(feed) {
    const key = q + "|" + state.axis + "|" + filter.value;
    if (brushMeta.key === key) return brushMeta;
    const maxN = maxNFor(q);
    const W = brush.width, H = brush.height;
    const cellW = W / (maxN + 1);
    const cellH = H / maxN;
    brushU32.fill(colorU32.bg);

    let shownTotal = 0;
    let firstMatch = null;
    const fVal = filter.value;
    const isR = state.axis === "r";

    if (hasExpanded) {
      const loArr = feed.lo, hiArr = feed.hi;
      const atlasMaxN = feed.atlas_max_n || 0;
      const deltas = feed.atlas_deltas;
      const papers = feed.paper;
      let rowBase = 0;
      for (let i = 1; i <= maxN; i++) {
        const y0 = Math.floor((i - 1) * cellH);
        const y1 = Math.min(H, Math.ceil(i * cellH));
        const inAtlas = i <= atlasMaxN;
        for (let j = 0; j <= i; j++) {
          const logical = isR ? i - j : j;
          const idx = rowBase + logical;
          const lo = loArr[idx], hi = hiArr[idx];
          const exact = lo === hi;
          let better = false;
          if (inAtlas && deltas) {
            const d = deltas[idx];
            if (d) better = lo > d[0] || hi < d[1];
          }
          const closed = exact && better;
          let show = true;
          if (fVal === "open") show = !exact;
          else if (fVal === "exact") show = exact;
          else if (fVal === "better") show = better;
          else if (fVal === "closed") show = closed;
          else if (fVal === "paper") show = Boolean(papers && papers[idx]);
          if (show) {
            shownTotal++;
            if (!firstMatch) firstMatch = [i, logical];
          }
          const col = show
            ? (closed ? colorU32.new : exact ? colorU32.exact : hi - lo === 1 ? colorU32.open : colorU32.wide)
            : colorU32.dim;
          const x0 = Math.floor(j * cellW);
          const x1 = Math.min(W, Math.ceil((j + 1) * cellW));
          for (let y = y0; y < y1; y++) {
            const off = y * W;
            for (let x = x0; x < x1; x++) brushU32[off + x] = col;
          }
        }
        rowBase += i + 1;
      }
    } else {
      for (let i = 1; i <= maxN; i++) {
        const y0 = Math.floor((i - 1) * cellH);
        const y1 = Math.min(H, Math.ceil(i * cellH));
        for (let j = 0; j <= i; j++) {
          const logical = isR ? i - j : j;
          const info = cellInfo(q, i, logical, null);
          const show = matchesFilter(info);
          if (show) {
            shownTotal++;
            if (!firstMatch) firstMatch = [i, logical];
          }
          const col = show
            ? (info.closed ? colorU32.new : info.exact ? colorU32.exact : info.hi - info.lo === 1 ? colorU32.open : colorU32.wide)
            : colorU32.dim;
          const x0 = Math.floor(j * cellW);
          const x1 = Math.min(W, Math.ceil((j + 1) * cellW));
          for (let y = y0; y < y1; y++) {
            const off = y * W;
            for (let x = x0; x < x1; x++) brushU32[off + x] = col;
          }
        }
      }
    }
    paint.putImageData(brushImg, 0, 0);
    brushMeta = {key, shownTotal, firstMatch};
    return brushMeta;
  }

  function drawMap() {
    if (root.hidden || !grid.offsetWidth) return;
    ctx.drawImage(brush, 0, 0);
    const maxN = maxNFor(q);
    const cellW = map.width / (maxN + 1);
    const cellH = map.height / maxN;
    if (maxN > FIRST_BAND) {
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

  function scheduleDrawMap() {
    if (mapRaf) return;
    mapRaf = requestAnimationFrame(() => {
      mapRaf = 0;
      drawMap();
    });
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
    if (info.atlasLo !== null) {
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
    if (selected) {
      selected.removeAttribute("aria-current");
      selected.removeAttribute("aria-label");
    }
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
    const distText = distance(lo, hi);
    selected.setAttribute("aria-label", "q = " + q + ", n = " + n + ", k = " + k + ", r = " + (n - k) + " · d = " + distText);
    const label = "q = " + q + "   ·   n = " + n + "   ·   k = " + k;
    el("label").textContent = label;
    el("readout").textContent = label + "  ·  d = " + distText + "  ·  Evidence →";
    el("distance").textContent = "d = " + distText;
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

    const hasAtlas = info.atlasLo !== null;
    el("history").href = hasAtlas ? "atlas/?q=" + q + "&n=" + n + "&k=" + k : "atlas/";
    el("history").textContent = hasAtlas ? "Version history ↗" : "n ≤ 60 history ↗";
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
    brushMeta.key = "";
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
    brushU32.fill(colorU32.bg);
    paint.putImageData(brushImg, 0, 0);
    drawMap();
  }

  function renderTable(feed, open = false, jumpToFirstMatch = false) {
    activeFeed = feed;
    const maxN = maxNFor(q);
    syncBandOptions();
    const bandRows = bandEnd - bandStart + 1;

    const {shownTotal, firstMatch} = paintMinimap(feed);

    grid.classList.toggle("dx-fit", state.size === "fit");
    grid.classList.toggle("dx-wide-cols", bandEnd > 100);
    grid.style.setProperty("--rows", String(bandRows));
    cells.clear();
    selected = null;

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
    const head = document.createElement("tr");
    heading(head, "n / " + state.axis, "col");
    for (let j = 0; j <= bandEnd; j++) heading(head, j, "col");
    header.append(head);

    let shownBand = 0;
    const isR = state.axis === "r";
    for (let i = bandStart; i <= bandEnd; i++) {
      const tr = document.createElement("tr");
      tr.dataset.n = i;
      heading(tr, i, "row");
      for (let j = 0; j <= i; j++) {
        const logical = isR ? i - j : j;
        const info = cellInfo(q, i, logical, feed);
        const show = matchesFilter(info);
        if (show) shownBand++;
        const td = document.createElement("td");
        td.textContent = info.lo === info.hi ? String(info.lo) : info.lo + "–" + info.hi;
        td.className = (info.closed ? "dx-c" : info.exact ? "dx-e" : info.hi - info.lo === 1 ? "dx-o" : "dx-w") +
          (show ? "" : " dx-dim");
        td.dataset.k = logical;
        tr.append(td);
        cells.set(cellKey(i, logical), td);
      }
      body.append(tr);
    }

    if (jumpToFirstMatch && shownTotal > 0 && shownBand === 0 && firstMatch) {
      n = firstMatch[0];
      k = firstMatch[1];
      renderTable(feed, open, false);
      return;
    }

    if (maxN > FIRST_BAND) {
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
    warmCommonAlphabets();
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
    try {
      const data = await fetchGridFeed(alphabet);
      if (token !== activeFetchToken) return;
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
    const [, end] = bandForRow(start, maxN);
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
    const td = event.target.closest("td[data-k]");
    if (td) {
      scroller.focus({preventScroll: true});
      select(Number(td.parentElement.dataset.n), Number(td.dataset.k), false, true);
    }
  };
  grid.addEventListener("pointerover", event => {
    const td = event.target.closest("td[data-k]");
    if (!td || td.title) return;
    const row = Number(td.parentElement.dataset.n);
    const logical = Number(td.dataset.k);
    td.title = "q = " + q + ", n = " + row + ", k = " + logical + ", r = " + (row - logical) + " · d = " + td.textContent;
  });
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
  scroller.addEventListener("scroll", scheduleDrawMap, {passive: true});
  window.addEventListener("resize", scheduleDrawMap);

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
