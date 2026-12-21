(function () {
  "use strict";

  var mainEl = document.querySelector(".ext-main");
  if (!mainEl) return;

  var base = mainEl.getAttribute("data-ext-base") || "../";
  var qSelect = document.getElementById("ext-q-select");
  var nRangeSelect = document.getElementById("ext-n-range");
  var statusSelect = document.getElementById("ext-status-filter");
  var sourceSelect = document.getElementById("ext-source-filter");
  var kInput = document.getElementById("ext-k-filter");
  var tbody = document.getElementById("ext-table-body");
  var statusText = document.getElementById("ext-status-text");
  var truncNote = document.getElementById("ext-trunc-note");

  var MAX_ROWS = 400;
  var SOURCE_VALUES = Object.create(null);
  SOURCE_VALUES.union = true;
  SOURCE_VALUES.extended_tier1 = true;
  SOURCE_VALUES.v1_core = true;
  var boundsData = null;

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
      var kMax = parseInt(kInput.getAttribute("max"), 10) || 60;
      if (kNum >= 0 && kNum <= kMax) {
        kInput.value = String(kNum);
      }
    }
  }

  function syncUrlFromControls() {
    if (!window.history || typeof window.history.replaceState !== "function") return;
    var params = new URLSearchParams();
    if (qSelect.value && qSelect.value !== "4") params.set("q", qSelect.value);
    if (nRangeSelect.value && nRangeSelect.value !== "1-60") params.set("range", nRangeSelect.value);
    if (statusSelect.value && statusSelect.value !== "all") params.set("status", statusSelect.value);
    if (sourceSelect && sourceSelect.value && sourceSelect.value !== "all") params.set("source", sourceSelect.value);
    var kRaw = kInput.value.trim();
    if (kRaw !== "" && /^\d+$/.test(kRaw)) {
      var kNum = parseInt(kRaw, 10);
      var kMax = parseInt(kInput.getAttribute("max"), 10) || 60;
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

  function parseRange(val) {
    var parts = (val || "1-60").split("-");
    return [parseInt(parts[0], 10) || 1, parseInt(parts[1], 10) || 60];
  }

  function render() {
    if (!boundsData) return;
    var q = parseInt(qSelect.value, 10);
    var nr = parseRange(nRangeSelect.value);
    var nMin = nr[0];
    var nMax = nr[1];
    var status = statusSelect.value;
    var source = sourceSelect ? sourceSelect.value : "all";
    var kRaw = kInput.value.trim();
    var kFilter = kRaw === "" ? null : parseInt(kRaw, 10);

    var cells = boundsData.cells;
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
      var trEmpty = document.createElement("tr");
      var tdEmpty = document.createElement("td");
      tdEmpty.colSpan = 8;
      tdEmpty.className = "ext-empty";
      tdEmpty.textContent = "No cells match the current filter.";
      trEmpty.appendChild(tdEmpty);
      tbody.appendChild(trEmpty);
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
        " matching cells. Narrow n, k, or download " + base + "api/extended/bounds.json for the complete table.";
    } else {
      truncNote.hidden = true;
      truncNote.textContent = "";
    }
  }

  function onFilterChange() {
    render();
    syncUrlFromControls();
  }

  applyQueryParams();
  qSelect.addEventListener("change", onFilterChange);
  nRangeSelect.addEventListener("change", onFilterChange);
  statusSelect.addEventListener("change", onFilterChange);
  if (sourceSelect) sourceSelect.addEventListener("change", onFilterChange);
  kInput.addEventListener("input", onFilterChange);

  fetch(base + "api/extended/bounds.json")
    .then(function (resp) {
      if (!resp.ok) throw new Error("HTTP " + resp.status);
      return resp.json();
    })
    .then(function (data) {
      boundsData = data;
      render();
    })
    .catch(function (err) {
      statusText.textContent = "Failed to load extended bounds feed (" + err.message + ").";
    });
})();
