"use strict";
const query = document.getElementById("api-query");
const counter = document.getElementById("api-count");
const controls = document.getElementById("api-search-controls");
const results = document.getElementById("api-results");
const entries = Array.from(document.querySelectorAll("[data-api-entry]"));
if (controls && query && counter && results) {
  controls.hidden = false;
  const indexed = entries.map(element => ({element, text: element.dataset.search.toLowerCase()}));
  const search = () => {
    const terms = query.value.trim().toLowerCase().split(/\s+/).filter(Boolean);
    let count = 0;
    for (const item of indexed) {
      const matches = terms.every(term => item.text.includes(term));
      item.element.hidden = !matches;
      if (matches) count += 1;
    }
    if (!terms.length) {
      counter.textContent = `${entries.length} declarations.`;
    } else if (count === 0) {
      counter.textContent = "No matches. Try a shorter term or browse the modules by topic below.";
    } else {
      counter.textContent = count === 1 ? "1 matching declaration." : `${count} matching declarations.`;
    }
    results.hidden = count === 0;
  };
  query.addEventListener("input", search);
  search();
}
