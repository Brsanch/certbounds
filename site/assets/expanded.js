(function () {
  "use strict";

  var mainEl = document.querySelector(".ext-main");
  if (!mainEl) return;

  var base = mainEl.getAttribute("data-ext-base") || "../";
  var qSelect = document.getElementById("exp-q-select");
  var nRangeSelect = document.getElementById("exp-n-range");
  var statusSelect = document.getElementById("exp-status-filter");
  var sourceSelect = document.getElementById("exp-source-filter");
  var kInput = document.getElementById("exp-k-filter");
  var tbody = document.getElementById("exp-table-body");
  var statusText = document.getElementById("exp-status-text");
  var truncNote = document.getElementById("exp-trunc-note");
  if (!qSelect || !nRangeSelect || !statusSelect || !kInput || !tbody || !statusText || !truncNote) return;

  var MAX_ROWS = 400;
  var SOURCE_VALUES = Object.create(null);
  SOURCE_VALUES.union = true;
  SOURCE_VALUES.expanded_tier1 = true;
  SOURCE_VALUES.atlas = true;
  SOURCE_VALUES.v1_core = true;
  var cacheByQ = Object.create(null);
  var inFlightByQ = Object.create(null);
  var activeFetchToken = 0;

  function hasOption(selectEl, value) {
    if (!selectEl || value === null || value === "") return false;
    for (var i = 0; i < selectEl.options.length; i += 1) {
      if (selectEl.options[i].value === value) return true;
    }
    return false;
  }

  function applyQueryParams() {
    var params = new URLSearchParams(window.location.search);
    var qParam = params.get("q");
    if (hasOption(qSelect, qParam)) {
      qSelect.value = qParam;
    }
    var rangeParam = params.get("range");
    if (hasOption(nRangeSelect, rangeParam)) {
      nRangeSelect.value = rangeParam;
    }
    var statusParam = params.get("status");
    var sourceParam = params.get("source");
    if (hasOption(statusSelect, statusParam)) {
      statusSelect.value = statusParam;
    } else if (statusParam && SOURCE_VALUES[statusParam] && !sourceParam && hasOption(sourceSelect, statusParam)) {
      sourceSelect.value = statusParam;
    }
    if (hasOption(sourceSelect, sourceParam)) {
      sourceSelect.value = sourceParam;
    }
    var kParam = params.get("k");
    if (kParam !== null && /^\d+$/.test(kParam)) {
      var kNum = parseInt(kParam, 10);
      var kMax = parseInt(kInput.getAttribute("max"), 10) || 256;
      if (kNum >= 0 && kNum <= kMax) {
        kInput.value = String(kNum);
      }
    }
  }

  function syncUrlFromControls() {
    if (!window.history || typeof window.history.replaceState !== "function") return;
    var params = new URLSearchParams();
    if (qSelect.value && qSelect.value !== "2") params.set("q", qSelect.value);
    if (nRangeSelect.value && nRangeSelect.value !== "all") params.set("range", nRangeSelect.value);
    if (statusSelect.value && statusSelect.value !== "all") params.set("status", statusSelect.value);
    if (sourceSelect && sourceSelect.value && sourceSelect.value !== "all") params.set("source", sourceSelect.value);
    var kRaw = kInput.value.trim();
    if (kRaw !== "" && /^\d+$/.test(kRaw)) {
      var kNum = parseInt(kRaw, 10);
      var kMax = parseInt(kInput.getAttribute("max"), 10) || 256;
      if (kNum >= 0 && kNum <= kMax) {
        params.set("k", String(kNum));
      }
    }
    var qs = params.toString();
    var nextUrl = window.location.pathname + (qs ? "?" + qs : "") + (window.location.hash || "");
    try {
      window.history.replaceState(null, "", nextUrl);
    } catch (_err) {
      // Ignore History API restrictions on sandboxed/file origins or rate limits.
    }
  }

  function parseRange(val, qMaxN) {
    if (!val || val === "all") {
      return [1, qMaxN];
    }
    var parts = val.split("-");
    var lo = parseInt(parts[0], 10) || 1;
    var hi = parseInt(parts[1], 10) || qMaxN;
    if (hi > qMaxN) hi = qMaxN;
    return [lo, hi];
  }

  function showPlaceholderRow(msg) {
    tbody.textContent = "";
    var trMsg = document.createElement("tr");
    var tdMsg = document.createElement("td");
    tdMsg.colSpan = 8;
    tdMsg.className = "ext-empty";
    tdMsg.textContent = msg;
    trMsg.appendChild(tdMsg);
    tbody.appendChild(trMsg);
    truncNote.hidden = true;
    truncNote.textContent = "";
  }

  function render() {
    var q = parseInt(qSelect.value, 10);
    var qData = cacheByQ[String(q)];
    if (!qData) return;
    var qMaxN = parseInt(qData.max_n, 10) || 60;
    var nr = parseRange(nRangeSelect.value, qMaxN);
    var nMin = nr[0];
    var nMax = nr[1];
    var status = statusSelect.value;
    var source = sourceSelect ? sourceSelect.value : "all";
    var kRaw = kInput.value.trim();
    var kFilter = null;
    if (kRaw !== "") {
      if (!/^\d+$/.test(kRaw)) {
        showPlaceholderRow("Enter a nonnegative integer for k.");
        statusText.textContent = "0 matching cells";
        return;
      }
      kFilter = parseInt(kRaw, 10);
    }

    var cells = qData.cells;
    var rows = [];
    var totalMatched = 0;

    for (var n = nMin; n <= nMax; n += 1) {
      var kStart = kFilter === null ? 0 : kFilter;
      var kEnd = kFilter === null ? n : kFilter;
      if (kStart < 0 || kStart > n) continue;
      for (var k = kStart; k <= kEnd; k += 1) {
        var cid = "q" + q + "-n" + n + "-k" + k;
        var entry = cells[cid];
        if (!entry) continue;
        var dLo = entry[0];
        var dHi = entry[1];
        var tag = entry[2];
        var isExact = dLo === dHi;

        if (status === "exact" && !isExact) continue;
        if (status === "open" && isExact) continue;
        if (SOURCE_VALUES[status] && tag !== status) continue;
        if (SOURCE_VALUES[source] && tag !== source) continue;

        totalMatched += 1;
        if (rows.length < MAX_ROWS) {
          rows.push({ cid: cid, q: q, n: n, k: k, dLo: dLo, dHi: dHi, tag: tag });
        }
      }
    }

    tbody.textContent = "";
    if (rows.length === 0) {
      showPlaceholderRow("No cells match the current filter.");
    } else {
      var frag = document.createDocumentFragment();
      for (var i = 0; i < rows.length; i += 1) {
        var r = rows[i];
        var tr = document.createElement("tr");
        if (r.dLo === r.dHi) tr.className = "ext-row-exact";

        var tdCell = document.createElement("td");
        tdCell.className = "mono";
        if (r.q <= 9 && r.n <= 30) {
          var a = document.createElement("a");
          a.href = base + "q" + r.q + "/n" + r.n + "/k" + r.k + "/index.html";
          a.textContent = r.cid;
          tdCell.appendChild(a);
        } else {
          tdCell.textContent = r.cid;
        }
        tr.appendChild(tdCell);

        var vals = [r.q, r.n, r.k, r.dLo, r.dHi, r.dHi - r.dLo];
        for (var j = 0; j < vals.length; j += 1) {
          var td = document.createElement("td");
          td.className = "mono";
          td.textContent = String(vals[j]);
          tr.appendChild(td);
        }

        var tdTag = document.createElement("td");
        var span = document.createElement("span");
        span.className = "ext-tag ext-tag-" + r.tag;
        span.textContent = r.tag;
        tdTag.appendChild(span);
        tr.appendChild(tdTag);

        frag.appendChild(tr);
      }
      tbody.appendChild(frag);
    }

    statusText.textContent = totalMatched.toLocaleString() + " matching cell" + (totalMatched === 1 ? "" : "s");
    if (totalMatched > MAX_ROWS) {
      truncNote.hidden = false;
      truncNote.textContent =
        "Showing first " + MAX_ROWS + " of " + totalMatched.toLocaleString() +
        " matching cells. Narrow n, k, or download " + base + "api/expanded/bounds.json for the complete table.";
    } else {
      truncNote.hidden = true;
      truncNote.textContent = "";
    }
  }

  function loadAndRender() {
    activeFetchToken += 1;
    var token = activeFetchToken;
    var qKey = String(parseInt(qSelect.value, 10));
    if (cacheByQ[qKey]) {
      render();
      return;
    }
    showPlaceholderRow("Loading q = " + qKey + " bounds feed\u2026");
    statusText.textContent = "Loading q = " + qKey + " bounds feed\u2026";
    if (!inFlightByQ[qKey]) {
      inFlightByQ[qKey] = fetch(base + "api/expanded/q" + qKey + ".json")
        .then(function (resp) {
          if (!resp.ok) throw new Error("HTTP " + resp.status);
          return resp.json();
        })
        .then(function (data) {
          cacheByQ[qKey] = data;
          delete inFlightByQ[qKey];
          return data;
        })
        .catch(function (err) {
          delete inFlightByQ[qKey];
          throw err;
        });
    }
    inFlightByQ[qKey]
      .then(function () {
        if (token === activeFetchToken && String(parseInt(qSelect.value, 10)) === qKey) {
          render();
        }
      })
      .catch(function (err) {
        if (token === activeFetchToken && String(parseInt(qSelect.value, 10)) === qKey) {
          showPlaceholderRow("Failed to load q = " + qKey + " bounds feed.");
          statusText.textContent = "Failed to load expanded bounds feed (" + err.message + ").";
        }
      });
  }

  function onFilterChange() {
    syncUrlFromControls();
    loadAndRender();
  }

  applyQueryParams();
  qSelect.addEventListener("change", onFilterChange);
  nRangeSelect.addEventListener("change", onFilterChange);
  statusSelect.addEventListener("change", onFilterChange);
  if (sourceSelect) sourceSelect.addEventListener("change", onFilterChange);
  kInput.addEventListener("input", onFilterChange);

  loadAndRender();
})();
