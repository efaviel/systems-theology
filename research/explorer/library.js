"use strict";

const $ = selector => document.querySelector(selector);
const main = $("main");
const query = $("#query");
const kind = $("#kind");
const area = $("#area");
const relation = $("#relation");
const modes = Array.from(document.querySelectorAll("[data-mode]"));
const pageSize = 40;
const mobile = matchMedia("(max-width: 760px)");
const number = new Intl.NumberFormat("en");
const count = n => number.format(n);
const normalize = s => s.normalize("NFKD").replace(/\p{M}/gu, "").toLowerCase();
const fragment = id => "#" + encodeURIComponent(id).replaceAll("%3A", ":");
const recordTitle = node => node.title || node.id;
const relationLabel = name => name.replaceAll("_", " ");
const typeLabel = name => name === "TextLogic" ? "Text logic" : name;
const increment = (map, key) => map.set(key, (map.get(key) || 0) + 1);

let records, byId, areaNames, kinds, selected, edgeOrder;
let results = [], related = [], direction = "all";
let copiedTimer;

function element(tag, className, text) {
  const item = document.createElement(tag);
  item.className = className;
  item.textContent = text;
  return item;
}

function indexGraph(graph) {
  if (!graph?.nodes?.length || !Array.isArray(graph.edges)) throw Error("Empty graph");
  const index = new Map();
  const areaCodes = new Set();
  for (const node of graph.nodes) {
    const { id, kind, title, path, detail, areas } = node;
    if (!id || !kind || index.has(id) || ![id, kind, title, path, detail].every(v => typeof v === "string")
      || !Array.isArray(areas) || !areas.every(a => typeof a === "string")) {
      throw Error("Invalid or duplicate record");
    }
    for (const code of areas) areaCodes.add(code);
    index.set(id, {
      node, id: normalize(id), title: normalize(title),
      text: normalize([detail, path].join(" ")), edges: [],
    });
  }

  for (const edge of graph.edges) {
    const [from, name, to, detail] = edge;
    if (!index.has(from) || !index.has(to) || !name || typeof name !== "string" || typeof detail !== "string") {
      throw Error("Invalid connection");
    }
    index.get(from).edges.push(edge);
    if (to !== from) index.get(to).edges.push(edge);
  }

  byId = index;
  edgeOrder = new Map(graph.edges.map((edge, i) => [edge, i]));
  areaNames = new Map(Array.from(areaCodes, code => [code, graph.areas?.[code] || code]));
  records = Array.from(index.values());
  kinds = Array.from(new Set(records.map(r => r.node.kind))).sort();
  // Put studies and research guides first when browsing without a query.
  const rank = new Map(["Study", "Guide", "Paper", "Conclusion"].map((name, i) => [name, i]));
  records.sort((a, b) => (rank.get(a.node.kind) ?? 4) - (rank.get(b.node.kind) ?? 4));
}

function options(select, prompt, entries, counts) {
  const selectedValue = select.value;
  select.replaceChildren(new Option(prompt, ""));
  for (const [key, label] of entries) {
    const total = counts.get(key) || 0;
    const option = new Option(label + " (" + count(total) + ")", key);
    option.selected = key === selectedValue;
    option.disabled = total === 0 && !option.selected;
    select.append(option);
  }
}

function search(limit = pageSize) {
  const term = normalize(query.value.trim());
  const words = term.split(/\s+/);
  const typeCounts = new Map(), areaCounts = new Map();
  const ranked = [[], [], [], [], []];

  // Count each facet under all the other filters, so a selection remains reversible.
  for (const item of records) {
    const { id, title, node, text } = item;
    if (term && !words.every(w => id.includes(w) || title.includes(w) || text.includes(w))) continue;
    const typeMatch = !kind.value || node.kind === kind.value;
    const areaMatch = !area.value || node.areas.includes(area.value);
    if (typeMatch) for (const code of node.areas) increment(areaCounts, code);
    if (areaMatch) increment(typeCounts, node.kind);
    if (!typeMatch || !areaMatch) continue;
    const rank = !term || id === term ? 0 : id.startsWith(term) ? 1 : title.startsWith(term) ? 2
      : words.every(w => id.includes(w) || title.includes(w)) ? 3 : 4;
    ranked[rank].push(node);
  }

  results = ranked.flat();
  options(kind, "All types", kinds.map(k => [k, typeLabel(k)]), typeCounts);
  options(area, "All areas", Array.from(areaNames).sort(), areaCounts);
  $("#count").textContent = count(results.length) + (results.length === 1 ? " record" : " records");
  $("#reset").disabled = !(query.value || kind.value || area.value);
  $("#matches").replaceChildren();
  $(".results").scrollTop = 0;
  if (!results.length) {
    $("#matches").append(element("p", "empty", "No matching records. Try fewer words or clear a filter."));
  }
  appendResults(limit);
}

function recordLink(node, className) {
  const link = element("a", className, "");
  link.href = comparison && className === "result"
    ? compareHash(comparison.from, node.id, comparison.via) : fragment(node.id);
  link.title = node.id;
  link.addEventListener("click", event => {
    if (link.hash === location.hash && !event.ctrlKey && !event.metaKey && !event.shiftKey) {
      event.preventDefault();
      showRoute(true);
    }
  });
  return link;
}

function titleOf(node) {
  const label = element("span", "name", recordTitle(node));
  label.dir = "auto";
  return label;
}

function appendResults(limit = pageSize) {
  const list = $("#matches");
  const start = list.childElementCount;
  for (const node of results.slice(start, start + limit)) {
    const link = recordLink(node, "result");
    if (node.id === (comparison?.to || selected?.id)) link.setAttribute("aria-current", "true");
    const meta = element("span", "meta", "");
    const badge = element("span", "type", typeLabel(node.kind));
    badge.dataset.kind = node.kind;
    meta.append(badge, element("span", "key", node.id));
    link.append(meta, titleOf(node));
    list.append(link);
  }
  $("#more").hidden = list.childElementCount >= results.length;
  if (start) list.children[start]?.focus();
}

function updateLinks() {
  const counts = new Map();
  let out = 0, incoming = 0;
  const all = byId.get(selected.id).edges;
  const visible = all.filter(([from, name, to]) => {
    if (from === selected.id) out++;
    if (to === selected.id) incoming++;
    if (direction === "out" && from !== selected.id || direction === "in" && to !== selected.id) return false;
    increment(counts, name);
    return true;
  });
  if (!counts.has(relation.value)) relation.value = "";
  options(relation, "All relationships", Array.from(counts.keys()).sort().map(k => [k, relationLabel(k)]), counts);
  related = visible.filter(edge => !relation.value || relation.value === edge[1]);
  const totals = { all: all.length, out, in: incoming };
  for (const button of modes) {
    const mode = button.dataset.mode;
    const label = { all: "All", out: "Outgoing", in: "Incoming" }[mode];
    button.textContent = label + " " + count(totals[mode]);
    button.setAttribute("aria-pressed", String(mode === direction));
  }
  $("#degree").textContent = count(all.length);
  $("#linkFilters").hidden = !all.length;
  $("#hint").textContent = !all.length ? "No connections are recorded for this item."
    : !related.length ? "No connections in this direction."
    : counts.has("proof") && (!relation.value || relation.value === "proof")
      ? "Outgoing proof links lead to prerequisites. Incoming proof links show which conclusions use this result."
      : "Outgoing links start at this record. Incoming links show what points here.";
  $("#links").replaceChildren();
  appendLinks();
}

function appendLinks() {
  const list = $("#links");
  const start = list.childElementCount;
  for (const [from, name, to, detail] of related.slice(start, start + pageSize)) {
    const outgoing = from === selected.id;
    const node = byId.get(outgoing ? to : from).node;
    const link = recordLink(node, "connection");
    const meta = element("span", "relation" + (outgoing ? "" : " in"), "");
    meta.append(element("span", "", outgoing ? "↗ Outgoing" : "↙ Incoming"), relationLabel(name));
    const caption = typeLabel(node.kind) + " · " + node.id;
    link.append(meta, titleOf(node), element("span", "identifier", caption));
    if (detail && detail !== node.title) link.append(element("span", "note", detail));
    list.append(link);
  }
  $("#moreLinks").hidden = list.childElementCount >= related.length;
  if (start) list.children[start]?.focus();
}

// A graph loaded from a file must never be able to navigate to an arbitrary origin.
function sourceLink(path) {
  const [file, anchor] = path.split(/(?=#(?:L\d+|chapter-\d{2}|[a-z][a-z0-9-]*)$)/);
  const parts = file.split("/");
  if (/[\\:#?\u0000-\u001f]/.test(file) || parts.some(p => !p || p === "." || p === "..")) return "";
  return "../" + parts.map(encodeURIComponent).join("/") + (anchor || "");
}

function showRecord(node) {
  const { id, kind, path, title, detail, areas } = node;
  selected = node;
  $("#type").dataset.kind = kind;
  $("#type").textContent = typeLabel(kind);
  $("#identifier").textContent = id;
  $("#title").textContent = recordTitle(node);
  document.title = recordTitle(node) + " · Research library";
  $("#detail").textContent = detail;
  $("#detail").hidden = !detail || detail === title;
  $("#areas").replaceChildren(...areas.map(code => element("span", "", areaNames.get(code))));
  const original = $("#original");
  const href = sourceLink(path);
  original.hidden = !href;
  if (href) {
    original.href = href;
    original.title = path;
    original.textContent = path.split("/").at(-1) + " ↗";
  }
  const route = kind === "Conclusion" ? "conclusions" : kind === "Source" ? "sources" : "";
  $("#kernel").hidden = !route;
  if (route) $("#kernel").href = "./index.html#" + route + "/" + encodeURIComponent(id);
  $("#connections").hidden = $("#copy").hidden = $("#export").hidden = false;
  $("#copy span").textContent = "Copy link";
  direction = "all";
  relation.value = "";
  updateLinks();
}


const evidence = ["textual_witness", "empirical_calibration"];
const methods = new Map([
  ["all", {
    label: "All links · either direction",
    note: "Includes structural, editorial, catalog and review links. A mixed trail shows how to find records, without establishing an inference.",
  }],
  ["proof", {
    label: "Proof only · A to B", forward: true, relations: ["proof"],
    note: "Follow the exported Lean proof dependencies from a conclusion to its prerequisites. Swap A and B to check the opposite direction.",
  }],
  ["evidence", {
    label: "Direct evidence · either direction", relations: evidence,
    note: "Only textual witnesses and empirical calibrations. Shared sources can serve different roles. Formal premises and thematic parallels are excluded.",
  }],
  ["theorem", {
    label: "Shared theorem · either direction", relations: ["shared_theorem"],
    note: "Links to common declarations in compiled terms before pruning. A reference may be indirect or unused.",
  }],
  ["compilation", {
    label: "TextLogic · joint adoption", direct: true,
    relations: ["joint_profile", "needs_background", "scope_sensitive_pair", "incompatible_pair"],
    note: "For two eligible applications in one dossier, compare joint profile compilation under both clause rules. The stored pairing is symmetric. Results concern the tested backgrounds only.",
  }],
  ["bindings", {
    label: "Reading IDs · either direction", relations: ["tests_reading", "uses_reading"],
    note: "A dossier application tests a recorded reading. A conclusion names it in a source binding. Inspect the role of each use before inferring dependence.",
  }],
  ["readings", {
    label: "TextLogic · does A imply B?", forward: true, direct: true,
    relations: ["catalog_implication", "profile_counterexample", "recorded_counterexample"],
    note: "Two switch-dependent claims in the same catalog. Every legal selection counts once. Counts describe the rules, without assigning probabilities to readings.",
  }],
  ["conceptual", {
    label: "Conceptual · either direction", relations: ["conceptual"],
    note: "Only declared conceptual relationships between conclusions. These are editorial links.",
  }],
]);

let comparison = null;
let savedCatalog = null;

function compareHash(from, to = "", via = "all") {
  const params = new URLSearchParams({ from });
  if (to) params.set("to", to);
  params.set("via", via);
  return "#compare?" + params.toString().replaceAll("%3A", ":");
}

// Keep the original edge tuple intact even when following it backwards.
function shortestTrail(start, end, method) {
  const parent = new Map([[start, null]]);
  const queue = [start];
  for (let head = 0; head < queue.length && !parent.has(end); head++) {
    const from = queue[head];
    for (const edge of byId.get(from).edges) {
      const reverse = edge[0] !== from;
      if (reverse && method.forward) continue;
      if (method.relations && !method.relations.includes(edge[1])) continue;
      const to = reverse ? edge[0] : edge[2];
      if (parent.has(to) || (method.direct && to !== end)) continue;
      parent.set(to, { from, to, direction: reverse ? "reverse" : "forward", edge });
      queue.push(to);
      if (to === end) break;
    }
  }
  if (!parent.has(end)) return null;
  const steps = [];
  for (let step = parent.get(end); step; step = parent.get(step.from)) steps.push(step);
  return steps.reverse();
}

const joinLabels = new Map([
  ["evidence", "Direct evidence"],
  ["proof", "Proof prerequisite"],
  ["shared_theorem", "Shared theorem · before pruning"],
  ["formal_premise", "Formal premise"],
  ["uses_reading", "Reading"],
  ["tests_reading", "Tested reading"],
  ["related_paper", "Related paper"],
  ["declared_in", "Declaring module"],
]);

function outgoingGroups(id) {
  const groups = new Map();
  for (const edge of byId.get(id).edges) {
    const [from, name, to] = edge;
    if (from !== id) continue;
    if (methods.get("readings").relations.includes(name) || methods.get("compilation").relations.includes(name)) continue;
    const group = evidence.includes(name) ? "evidence" : name;
    if (!groups.has(group)) groups.set(group, new Map());
    const targets = groups.get(group);
    if (!targets.has(to)) targets.set(to, []);
    targets.get(to).push(edge);
  }
  return groups;
}

function sharedRecords(from, to) {
  if (from === to) return [];
  const a = outgoingGroups(from), b = outgoingGroups(to);
  const shared = [];
  for (const group of new Set([...joinLabels.keys(), ...a.keys()])) {
    if (!a.has(group) || !b.has(group)) continue;
    for (const [id, left] of a.get(group)) {
      const right = b.get(group).get(id);
      if (right) shared.push({ id, group, left, right });
    }
  }
  return shared;
}

function reference(id, label, href = fragment(id)) {
  const node = byId.get(id).node;
  const link = element("a", "reference", "");
  link.href = href;
  link.append(element("span", "type", label + " · " + typeLabel(node.kind)), titleOf(node),
    element("span", "identifier", id));
  return link;
}

function edgeText(edge) {
  return relationLabel(edge[1]) + (edge[3] ? " · " + edge[3] : "");
}

function appendJoins() {
  const list = $("#joins");
  const start = list.childElementCount;
  for (const { id, group, left, right } of comparison.joins.slice(start, start + 8)) {
    const card = element("div", "join", "");
    card.append(reference(id, joinLabels.get(group) || relationLabel(group)));
    for (const [label, edges] of [["A", left], ["B", right]]) {
      for (const edge of edges) card.append(element("p", "note", label + " → " + edgeText(edge)));
    }
    list.append(card);
  }
  $("#moreJoins").hidden = list.childElementCount >= comparison.joins.length;
  if (start) list.children[start]?.querySelector("a").focus();
}

function renderTrail() {
  const { from, to, via } = comparison;
  const method = methods.get(via);
  const steps = shortestTrail(from, to, method);
  comparison.steps = steps;
  $("#method").value = via;
  $("#methodNote").textContent = method.note;
  $("#swap").href = compareHash(to, from, via);
  $("#trailStatus").textContent = steps === null && method.direct ? "No direct comparison in this graph."
    : steps === null ? "No trail with this method."
    : from === to ? "Both endpoints are the same record. Choose a different record to compare."
    : steps.length === 1 ? "One direct link" : count(steps.length) + " links";
  const trail = $("#trail");
  trail.replaceChildren();
  if (!steps?.length) return;
  for (const [index, step] of steps.entries()) {
    const item = element("li", "step", "");
    const reverse = step.direction === "reverse";
    const direction = reverse ? "Reverse" : "Forward";
    const label = element("div", "relation" + (reverse ? " in" : ""), "");
    label.append(element("span", "", (reverse ? "↑ " : "↓ ") + direction), relationLabel(step.edge[1]));
    item.append(label);
    if (step.edge[3]) item.append(element("p", "note", step.edge[3]));
    if (step.to === to) item.append(element("span", "identifier", "B · " + to));
    else item.append(reference(step.to, "Stop " + (index + 1)));
    trail.append(item);
  }
}

function showComparison() {
  const { from, to, via } = comparison;
  selected = byId.get(from).node;
  $("#type").textContent = "Comparison";
  $("#type").dataset.kind = "Comparison";
  $("#title").textContent = to ? "Compare records" : "Choose a second record";
  $("#identifier").textContent = "";
  document.title = (to ? from + " and " + to : "Compare with " + from) + " · Research library";
  $("#pinned").textContent = "A · " + from;
  $("#pinned").title = recordTitle(selected);
  $("#pin strong").textContent = to ? "Change record B" : "Choose a second record";
  $("#unpin").href = fragment(from);
  $("#first").replaceChildren(reference(from, "A"));
  $("#second").replaceChildren();
  $("#swap").hidden = $("#analysis").hidden = !to;
  $("#suggestions").hidden = Boolean(to);
  $("#export").hidden = !to;
  if (!to) {
    const suggestions = new Map();
    for (const [src, name, dst] of byId.get(from).edges) {
      const other = src === from ? dst : src;
      if (other !== from && !suggestions.has(other)) suggestions.set(other, relationLabel(name));
      if (suggestions.size === 5) break;
    }
    $("#neighbors").replaceChildren(...Array.from(suggestions,
      ([id, label]) => reference(id, label, compareHash(from, id, via))));
    return;
  }
  $("#second").append(reference(to, "B"));
  renderTrail();
  comparison.joins = sharedRecords(from, to);
  // One ID can be both a proof prerequisite and a conceptual link.
  const total = new Set(comparison.joins.map(join => join.id)).size;
  $("#joinCount").textContent = count(total);
  $("#jumpShared").hidden = !total;
  $("#jumpShared").textContent = count(total) + (total === 1 ? " shared record ↓" : " shared records ↓");
  $("#joins").replaceChildren();
  if (!total) $("#joins").append(element("p", "note", "No shared records under this rule."));
  appendJoins();
}

function refreshResultLinks() {
  for (const link of $("#matches").children) {
    if (!link.matches("a")) continue;
    const id = link.title;
    link.href = comparison ? compareHash(comparison.from, id, comparison.via) : fragment(id);
    if (id === (comparison?.to || selected?.id)) link.setAttribute("aria-current", "true");
    else link.removeAttribute("aria-current");
  }
}

function showRoute(focus = false) {
  let id = location.hash.slice(1);
  comparison = null;
  if (id.startsWith("compare?")) {
    const params = new URLSearchParams(id.slice(8));
    const from = params.get("from"), to = params.get("to") || "", via = params.get("via") || "all";
    if (byId.has(from) && (!to || byId.has(to)) && methods.has(via)) comparison = { from, to, via };
  }
  if (!comparison && savedCatalog) {
    query.value = savedCatalog.term;
    kind.value = savedCatalog.type;
    area.value = savedCatalog.area;
    search(savedCatalog.visible);
    $(".results").scrollTop = savedCatalog.scroll;
    savedCatalog = null;
  }
  try { id = decodeURIComponent(id); } catch { /* A raw ID can contain a percent sign. */ }
  const picking = comparison && !comparison.to;
  main.classList.toggle("reading", Boolean(id && !picking));
  main.classList.toggle("comparing", Boolean(comparison));
  $("#pin").hidden = $("#comparison").hidden = !comparison;
  $("#back").textContent = comparison ? "← Change B" : "← Results";
  $("#compare").textContent = comparison ? "Exit" : "Compare";
  $("#compare").title = comparison ? "Return to the starting record" : "Compare with another record";
  $("#export").textContent = comparison ? "Export comparison" : "Export links";
  $("#export").title = comparison ? "Download endpoints, trail and shared records as JSON" : "Download this record and all direct links as JSON";
  $("#compare").hidden = $("#copy").hidden = false;
  $("#copy span").textContent = "Copy link";
  $("#manualLink").hidden = true;
  const item = id ? byId.get(id) : byId.get("study:cells") || records[0];
  if (comparison) {
    showComparison();
  } else if (item) {
    showRecord(item.node);
  } else {
    selected = null;
    document.title = "Record unavailable · Research library";
    $("#type").textContent = "Unknown ID";
    $("#identifier").textContent = id;
    $("#title").textContent = "Record unavailable";
    $("#detail").hidden = false;
    $("#detail").textContent = "This ID is absent from the loaded graph. Search the catalog for a related title or check the link.";
    $("#areas").replaceChildren();
    for (const key of ["original", "kernel", "connections", "copy", "export", "compare"]) $("#" + key).hidden = true;
  }
  refreshResultLinks();
  $("article").scrollTop = 0;
  if (focus) {
    if (picking) openCatalog();
    else if (mobile.matches && !id) ($("#matches [aria-current]") || query).focus();
    else $("#title").focus({ preventScroll: true });
  }
}

function exportLinks() {
  let edges = byId.get(selected.id).edges;
  const ids = new Set([selected.id]);
  let name = selected.id;
  if (comparison) {
    const { to, steps, joins } = comparison;
    name = selected.id.slice(0, 65) + "-to-" + to.slice(0, 65);
    ids.add(to);
    // Include only the links cited in this comparison, in original graph order.
    const cited = new Set((steps || []).map(step => step.edge));
    for (const join of joins) for (const edge of [...join.left, ...join.right]) cited.add(edge);
    edges = [...cited].sort((a, b) => edgeOrder.get(a) - edgeOrder.get(b));
  }
  for (const [from, , to] of edges) ids.add(from).add(to);
  const nodes = Array.from(ids, id => byId.get(id).node);
  const payload = { nodes, edges, areas: Object.fromEntries(areaNames) };
  if (comparison) {
    const { from, to, via } = comparison;
    payload.comparison = {
      ...comparison,
      fragment: compareHash(from, to, via),
      method: methods.get(via),
      algorithm: "Unweighted breadth-first search in file order. Null means no trail in the loaded graph.",
      sharedRule: "Common outgoing targets by relation, pooling textual witnesses and empirical calibrations as direct evidence.",
      graphSize: { nodes: byId.size, edges: edgeOrder.size },
    };
  }
  const link = document.createElement("a");
  link.href = URL.createObjectURL(new Blob([JSON.stringify(payload)], { type: "application/json" }));
  link.download = name.slice(0, 156).replace(/[^\w.-]+/g, "_") + ".json";
  link.click();
  setTimeout(() => URL.revokeObjectURL(link.href), 10000);
}

function openCatalog() {
  main.classList.remove("reading");
  query.focus();
  query.select();
}

function returnToResults() {
  main.classList.remove("reading");
  ($("#matches [aria-current]") || $(".results")).focus({ preventScroll: true });
}

function clearFilters() {
  query.value = kind.value = area.value = "";
  search();
}

function bindControls() {
  for (const [value, method] of methods) $("#method").append(new Option(method.label, value));
  $("#compare").addEventListener("click", () => {
    if (comparison) {
      location.hash = fragment(comparison.from);
    } else {
      savedCatalog = {
        term: query.value, type: kind.value, area: area.value,
        scroll: $(".results").scrollTop, visible: $("#matches").childElementCount,
      };
      clearFilters();
      location.hash = compareHash(selected.id);
    }
  });
  $("#jumpShared").addEventListener("click", () => {
    $("#sharedTitle").focus({ preventScroll: true });
    $("#sharedTitle").scrollIntoView({ block: "start" });
  });
  $("#method").addEventListener("change", event => {
    comparison.via = event.target.value;
    const { from, to, via } = comparison;
    history.replaceState(null, "", compareHash(from, to, via));
    $("#manualLink").hidden = true;
    $("#copy span").textContent = "Copy link";
    refreshResultLinks();
    renderTrail();
  });
  $("#moreJoins").addEventListener("click", appendJoins);
  for (const control of [query, kind, area]) control.addEventListener(control === query ? "input" : "change", () => search());
  $("#filters").addEventListener("submit", event => {
    event.preventDefault();
    $("#matches a")?.click();
  });
  $("#filters").addEventListener("reset", event => {
    event.preventDefault();
    clearFilters();
    query.focus();
  });
  $("#more").addEventListener("click", () => appendResults());
  $("#moreLinks").addEventListener("click", appendLinks);
  for (const button of modes) button.addEventListener("click", () => {
    direction = button.dataset.mode;
    updateLinks();
  });
  relation.addEventListener("change", updateLinks);
  window.addEventListener("hashchange", () => showRoute(true));
  $("#back").addEventListener("click", returnToResults);
  document.addEventListener("keydown", event => {
    if (event.altKey || event.ctrlKey || event.metaKey || event.target.matches("input, select")) return;
    if (event.key === "/") {
      event.preventDefault();
      openCatalog();
    }
    if (event.key === "Escape" && mobile.matches && main.classList.contains("reading")) returnToResults();
  });
  $("#copy").addEventListener("click", async () => {
    const id = selected.id;
    const url = comparison ? location.href : new URL(fragment(id), location.href).href;
    try {
      await navigator.clipboard.writeText(url);
      if (selected?.id !== id) return;
      $("#copy span").textContent = "Copied";
      clearTimeout(copiedTimer);
      copiedTimer = setTimeout(() => { $("#copy span").textContent = "Copy link"; }, 1600);
    } catch {
      if (selected?.id !== id) return;
      $("#manualLink").value = url;
      $("#manualLink").hidden = false;
      $("#manualLink").select();
    }
  });
  $("#export").addEventListener("click", exportLinks);
}

function start(graph, file) {
  indexGraph(graph);
  if (file) $("#download").href = URL.createObjectURL(file);
  if (file && graph.comparison && !location.hash) {
    const { from, to, via } = graph.comparison;
    history.replaceState(null, "", compareHash(from, to, via));
  }
  if (file) $("#download").lastChild.textContent = graph.comparison ? " Excerpt JSON" : " File JSON";
  $("#status").hidden = true;
  $("#download").hidden = main.hidden = false;
  search();
  bindControls();
  showRoute();
}

try {
  if (localStorage.getItem("ddf_explorer_theme") === "light") document.documentElement.dataset.theme = "light";
} catch { /* The local browser may disable storage. */ }

$("#theme").addEventListener("click", () => {
  const theme = document.documentElement.dataset.theme === "dark" ? "light" : "dark";
  document.documentElement.dataset.theme = theme;
  try { localStorage.setItem("ddf_explorer_theme", theme); } catch { /* Session only. */ }
});

$("#file").addEventListener("change", async event => {
  const file = event.target.files[0];
  if (!file) return;
  try {
    start(JSON.parse(await file.text()), file);
  } catch {
    $("#message").textContent = "Choose a valid research library graph.";
    event.target.value = "";
  }
});

async function load() {
  try {
    const response = await fetch($("#download").href, { cache: "no-store" });
    if (!response.ok) throw Error("Graph unavailable");
    start(await response.json());
  } catch {
    $("#message").textContent = "The library graph could not be loaded.";
    $("#recovery").hidden = false;
  }
}
load();
