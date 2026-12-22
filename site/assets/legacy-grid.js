// Legacy per-alphabet links, including links from paper scorecards.
(() => {
  const url = new URL(document.body.dataset.base,location.href);
  url.search = location.search;
  url.searchParams.set("q",document.body.dataset.q);
  url.hash = location.hash;
  location.replace(url);
})();
