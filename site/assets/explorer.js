// The current grid also resolves legacy links to individual certificate records.
(() => {
  "use strict";
  const el = id => document.getElementById("dx-" + id);
  const root = document.getElementById("dx");
  const grid = el("grid"), scroller = el("scroll"), map = el("map");
  const fmt = n => n.toLocaleString("en-US");
  const distance = (lo, hi) => lo === hi ? String(lo) : lo + "–" + hi;
  const groups = new Map();
  for (const line of el("data").textContent.trim().split("\n").slice(1)) {
    const [q,n,k,,b,c,d,e] = line.split(",").map(Number);
    if (!groups.has(q)) groups.set(q, []);
    const rows = groups.get(q);
    if (!rows[n]) rows[n] = [];
    rows[n][k] = {n,k,previous:[c,b], current:[d,e]};
  }
  const params = new URLSearchParams(location.search);
  const initial = (name, fallback) => /^\d+$/.test(params.get(name)) ? Number(params.get(name)) : fallback;
  let q = groups.has(initial("q",5)) ? initial("q",5) : 5;
  let n = Math.min(60, Math.max(1, initial("n",28)));
  let k = Math.min(n, initial("k",19));
  const state = {
    axis:params.get("axis") === "r" ? "r" : "k",
    size:params.get("size") === "fit" ? "fit" : "numbers",
  };
  const filter = el("filter");
  if (Array.from(filter.options).some(opt => opt.value === params.get("filter"))) filter.value = params.get("filter");
  const column = (row, value) => state.axis === "r" ? row-value : value;
  const pct = (part, total) => (part * 100 / total).toFixed(1) + "%";
  const mark = (node, selected) => node.setAttribute("aria-pressed", String(selected));
  const brush = document.createElement("canvas");
  brush.width = map.width;
  brush.height = map.height;
  const paint = brush.getContext("2d");
  const ctx = map.getContext("2d");
  const styles = getComputedStyle(root);
  const colors = Object.fromEntries(["exact","new","open","wide"].map(key => [key,styles.getPropertyValue("--"+key)]));
  const cells = new Map();
  let selected;

  function coverage() {
    let exact = 0, total = 0;
    for (const [alphabet, rows] of groups) {
      const items = rows.flat();
      const count = items.filter(c => c.current[0] === c.current[1]).length;
      exact += count;
      total += items.length;
      const ratio = pct(count,items.length);
      const text = fmt(count) + " of " + fmt(items.length) + " exact";
      let button = el("qs").querySelector('[data-q="' + alphabet + '"]');
      if (!button) {
        button = document.createElement("button");
        button.textContent = alphabet;
        button.dataset.q = alphabet;
        button.onclick = () => { q = alphabet; render(); };
        el("qs").append(button);
      }
      mark(button,q === alphabet);
      button.title = "q = " + alphabet + " · " + text + " (" + ratio + ")";
      button.setAttribute("aria-label",button.title);
      button.style.setProperty("--portion",ratio);
      if (q === alphabet) {
        el("summary").textContent = "q = " + q + " · " + ratio + " exact";
        el("bar").style.setProperty("--portion",ratio);
        el("percent").textContent = text + " · " + fmt(items.length-count) + " open";
      }
    }
    el("exact").textContent = fmt(exact);
    el("open").textContent = fmt(total-exact);
  }

  function drawMap() {
    if (root.hidden || !grid.offsetWidth) return;
    ctx.drawImage(brush,0,0);
    const corner = grid.rows[0].cells[0];
    const w = (grid.offsetWidth - corner.offsetWidth) / 61;
    const h = (grid.offsetHeight - corner.offsetHeight) / 60;
    ctx.strokeStyle = "#bcd3ee";
    ctx.lineWidth = 2;
    ctx.strokeRect(scroller.scrollLeft*6/w+1,scroller.scrollTop*6/h+1,
      (scroller.clientWidth-corner.offsetWidth)*6/w-2,(scroller.clientHeight-corner.offsetHeight)*6/h-2);
    ctx.fillStyle = "white";
    ctx.fillRect(column(n,k)*6-2,(n-1)*6-2,10,10);
  }
  function select(row, logical, center=false, open=false) {
    n = row;
    k = logical;
    if (selected) selected.removeAttribute("aria-current");
    for (const th of grid.querySelectorAll(".dx-axis")) th.classList.remove("dx-axis");
    selected = cells.get(n*61+k);
    selected.setAttribute("aria-current","true");
    grid.rows[n].cells[0].classList.add("dx-axis");
    grid.rows[0].cells[1+column(n,k)].classList.add("dx-axis");
    const c = groups.get(q)[n][k];
    const label = "q = " + q + "   ·   n = " + n + "   ·   k = " + k;
    el("label").textContent = label;
    el("readout").textContent = label + "  ·  d = " + distance(...c.current)+"  ·  Evidence →";
    el("distance").textContent = "d = " + distance(...c.current);
    const [lo,hi] = c.current;
    el("meaning").textContent = lo === hi
      ? "Exact distance. The lower and upper bounds agree."
      : "The best distance is at least "+lo+" and at most "+hi+".";
    el("history").href = "atlas/?q="+q+"&n="+n+"&k="+k;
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
    for (const [key,value] of Object.entries({q,n,k,...state,filter:filter.value})) url.searchParams.set(key,value);
    try { history.replaceState(null,"",url); } catch { /* Local copies may disallow URL changes. */ }
    root.dispatchEvent(new CustomEvent("distance-selection",{detail:{q,n,k,lo,hi,open}}));
  }

  function render(open=false) {
    coverage();
    for (const name of Object.keys(state)) {
      for (const button of root.querySelectorAll("[data-"+name+"]")) mark(button,button.dataset[name]===state[name]);
    }
    grid.classList.toggle("dx-fit",state.size==="fit");
    cells.clear();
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
    heading(head,"n / "+state.axis,"col");
    for (let j=0;j<=60;j++) heading(head,j,"col");
    paint.fillStyle = "#0c111b";
    paint.fillRect(0,0,brush.width,brush.height);
    let shown = 0;
    for (let i=1;i<=60;i++) {
      const tr = body.insertRow();
      heading(tr,i,"row");
      for (let j=0;j<=i;j++) {
        const logical = column(i,j);
        const c = groups.get(q)[i][logical];
        const [lo,hi] = c.current;
        const [a,b] = c.previous;
        const exact = lo===hi;
        const better = lo>a || hi<b;
        const closed = exact && better;
        const show = {all:true,open:!exact,exact,better,closed}[filter.value];
        if (show) shown++;
        const td = tr.insertCell();
        td.textContent = distance(lo,hi);
        td.title = "q = "+q+", n = "+i+", k = "+logical+", r = "+(i-logical)+" · d = "+td.textContent;
        td.setAttribute("aria-label",td.title);
        td.className = closed ? "dx-c" : exact ? "dx-e" : hi-lo===1 ? "dx-o" : "dx-w";
        td.classList.toggle("dx-dim",!show);
        td.dataset.k = logical;
        cells.set(i*61+logical,td);
        paint.fillStyle = show ? colors[closed ? "new" : exact ? "exact" : hi-lo===1 ? "open" : "wide"] : "#1b2639";
        paint.fillRect(j*6,(i-1)*6,6,6);
      }
    }
    el("count").textContent = "q = "+q+" · "+fmt(shown)+(filter.value==="all" ? " cells" : " highlighted");
    grid.replaceChildren(header,body);
    select(n,k,true,open===true);
  }

  for (const key of Object.keys(state)) {
    for (const btn of root.querySelectorAll("[data-"+key+"]")) {
      btn.onclick = () => { state[key] = btn.dataset[key]; render(); };
    }
  }
  filter.onchange = render;
  el("jump").oninput = () => el("k").setCustomValidity("");
  el("jump").onsubmit = event => {
    event.preventDefault();
    const row = el("n").valueAsNumber, logical = el("k").valueAsNumber;
    if (logical>row) {
      el("k").setCustomValidity("Choose k from 0 through n.");
      el("k").reportValidity();
    } else select(row,logical,true);
  };
  grid.onclick = event => {
    const td = event.target.closest("td");
    if (td) {
      scroller.focus({preventScroll:true});
      select(td.parentElement.rowIndex,Number(td.dataset.k),false,true);
    }
  };
  scroller.onkeydown = event => {
    if (event.key === "Enter" || event.key === " ") {
      event.preventDefault();
      el("open-proof").click();
      return;
    }
    const delta = {ArrowLeft:[0,-1],ArrowRight:[0,1],ArrowUp:[-1,0],ArrowDown:[1,0]}[event.key];
    if (!delta) return;
    event.preventDefault();
    const i = Math.max(1,Math.min(60,n+delta[0]));
    const j = Math.max(0,Math.min(i,column(n,k)+delta[1]));
    select(i,column(i,j),true);
  };
  map.onclick = event => {
    const i = Math.min(60,1+Math.floor(60*event.offsetY/map.clientHeight));
    const j = Math.min(i,Math.floor(61*event.offsetX/map.clientWidth));
    select(i,column(i,j),true);
  };
  scroller.addEventListener("scroll",drawMap,{passive:true});
  window.addEventListener("resize",drawMap);
  function route() {
    const legacy = location.hash.match(/^#cell=q(\d+)-n(\d+)-k(\d+)$/);
    if (legacy) {
      const [a,b,c] = legacy.slice(1).map(Number);
      if (groups.get(a)?.[b]?.[c]) [q,n,k] = [a,b,c];
    }
    root.hidden = false;
    render(Boolean(legacy) || location.hash === "#evidence");
  }
  // Old archive bookmarks open the same selection in version history.
  if (params.get("source") === "archive" && (!location.hash || location.hash === "#grid")) {
    const historyParams = new URLSearchParams();
    for (const key of ["q","n","k"]) {
      if (params.has(key)) historyParams.set(key, String({q,n,k}[key]));
    }
    historyParams.set("scope","all");
    location.replace("atlas/?" + historyParams);
    return;
  }
  window.addEventListener("hashchange",route);
  route();
})();
