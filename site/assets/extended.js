(function () {
  "use strict";

  var mainEl = document.querySelector(".ext-main");
  if (!mainEl) return;

  var base = mainEl.getAttribute("data-ext-base") || "../";
  var qSelect = document.getElementById("ext-q-select");
  var nRangeSelect = document.getElementById("ext-n-range");
  var statusSelect = document.getElementById("ext-status-filter");
  var kInput = document.getElementById("ext-k-filter");
  var tbody = document.getElementById("ext-table-body");
  var statusText = document.getElementById("ext-status-text");
  var truncNote = document.getElementById("ext-trunc-note");

  var MAX_ROWS = 400;
  var boundsData = null;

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
        if ((status === "union" || status === "extended_tier1" || status === "v1_core") && tag !== status) {
          continue;
        }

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

  qSelect.addEventListener("change", render);
  nRangeSelect.addEventListener("change", render);
  statusSelect.addEventListener("change", render);
  kInput.addEventListener("input", render);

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
