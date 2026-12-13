"use strict";

const $ = id => document.getElementById(id);
const examples = {
  five: ["5 2/25 2/17 25/136", "Four readers can share the device. See what changes when a fifth joins."],
  three: ["4 1/8 7/24 1/12", "At the exact ceiling, three different minority sizes are necessary."],
  interior: ["5 7/50 0 3/10 7/50 3/10 3/10", "Both endpoints fail. A value inside the ordinary disagreement interval works."],
  infinite: ["5 1/8 1/8 7/32", "The same rates work at every finite panel size."],
  near: ["5 1/8 1/8 0.218750000001", "A change of one trillionth gives the panel a finite limit."],
  arm: ["3 1/2 3/4 1/4", "A single disagreement rate can already exceed the limit for the panel."]
};
const regimes = {
  adjacent: "Two consecutive minority sizes give the highest attainable bias.",
  plateau: "These masses attain the bound from the more restrictive experiment.",
  endpoints: "The ceiling uses unanimity and the most even split."
};
let controller, exportData;
const keys = "nadrADR";
const rangeMode = () => !$("A").disabled;
const el = (tag, value, style) => {
  const item = document.createElement(tag);
  if (value != null) item.textContent = value;
  if (style) item.className = style;
  return item;
};
try {
  if (localStorage.getItem("ddf_explorer_theme") === "light") document.documentElement.dataset.theme = "light";
} catch { /* Storage is optional. */ }
$("theme").onclick = () => {
  const root = document.documentElement;
  root.dataset.theme = root.dataset.theme === "dark" ? "light" : "dark";
  try { localStorage.setItem("ddf_explorer_theme", root.dataset.theme); } catch { /* Session only. */ }
};

function markExample() {
  const values = Array.from(keys, k => $(k).disabled ? "" : $(k).value).join(" ").trimEnd();
  const id = Object.keys(examples).find(id => examples[id][0] === values);
  $("example").value = id || "custom";
  $("lesson").textContent = id ? examples[id][1] : "Use the reader controls to test the same rates at another size.";
}

function mode(interval) {
  $("controls").classList.toggle("ranges", interval);
  $("interval").setAttribute("aria-pressed", String(interval));
  $("fixed").setAttribute("aria-pressed", String(!interval));
  for (const title of document.querySelectorAll(".column")) title.hidden = !interval;
  for (const k of "adr") {
    const upper = $(k.toUpperCase());
    upper.disabled = !interval;
    if (interval && !upper.value) upper.value = $(k).value;
    $(k).setAttribute("aria-label", (interval ? "Lower " : "") + $(k).labels[0].textContent);
  }
}

function load(values) {
  [...keys].forEach((k, i) => { $(k).value = values[i] ?? ""; });
  mode(values.length > 4);
  markExample();
}

function pending(message) {
  controller?.abort();
  $("result").hidden = true;
  $("status").textContent = message;
  $("manual").hidden = true;
  $("announcement").textContent = $("error").textContent = "";
  $("copy").textContent = "Copy link";
  exportData = null;
  const n = $("n").value;
  const valid = /^\d{1,40}$/.test(n);
  $("less").disabled = !valid || BigInt(n) <= 2n;
  $("more").disabled = !valid || BigInt(n) >= 10n ** 40n - 1n;
  markExample();
}

// Approximate lengths only. All feasibility decisions come from the exact solver.
function magnitude(fraction) {
  const [top, bottom = "1"] = fraction.split("/");
  return Number(BigInt(top) * 10n ** 20n / BigInt(bottom)) / 1e20;
}
function track(value) {
  const bar = el("div", null, "track");
  bar.setAttribute("aria-hidden", "true");
  const ink = el("span");
  ink.style.width = Math.min(100, 100 * value) + "%";
  bar.append(ink);
  return bar;
}
function measure(name, terms) {
  const value = terms.reduce((total, term) => total + Math.sqrt(magnitude(term)), 0);
  const box = el("div", null, "measure");
  const expression = terms.map(term => "√(" + term + ")").join(" + ");
  box.append(el("strong", name), el("code", expression), el("small", "≈ " + value.toFixed(6)), track(value));
  $("gauges").append(box);
}

function support(certificate, interval) {
  const hasMasses = Boolean(certificate?.support);
  $("bias").hidden = $("distribution").hidden = !hasMasses;
  $("support").replaceChildren();
  $("gauges").replaceChildren();
  if (!hasMasses) return;
  measure("Requested", [certificate.squaredBias]);
  measure("Ceiling", certificate.squaredTerms);
  $("regime").textContent = (interval ? "At the best rates. " : "") + regimes[certificate.regime];
  for (const row of certificate.support) {
    const tr = el("tr");
    const key = el("th", row.minority);
    key.scope = "row";
    tr.append(key);
    for (const arm of ["ordinary", "phase"]) {
      const td = el("td", row[arm], arm);
      td.append(track(magnitude(row[arm])));
      tr.append(td);
    }
    $("support").append(tr);
  }
}

function testButton(label, n, rates) {
  if (rates.some(rate => rate.length > 64)) return;
  const button = el("button", label);
  button.type = "button";
  button.onclick = () => {
    load([String(n), ...rates]);
    run(true, true);
  };
  $("actions").append(button);
}
function setDecision(state, title, summary) {
  $("result").dataset.verdict = state;
  $("verdict").textContent = title;
  $("summary").textContent = summary;
}

function fixedResult({ readers, certificate, rates, firstImpossible }, inputs) {
  const feasible = certificate.feasible;
  const first = firstImpossible && BigInt(firstImpossible);
  const title = feasible ? "One device can serve this panel" : "No shared device fits these rates";
  let explanation;
  if (certificate.regime === "arm") {
    const actual = rates[certificate.arm === "ordinary" ? 1 : 2];
    explanation = "The " + certificate.arm + " disagreement is " + actual +
      ". This panel allows at most " + certificate.maximumRate + ".";
  } else if (readers === "5" && rates.join(" ") === "2/25 2/17 25/136") {
    explanation = "The requested bias of 21/25 exceeds the ceiling of 57/68 by just 3/1700.";
  } else {
    explanation = feasible ? "The requested calibration bias is within reach." :
      "The requested calibration bias exceeds the ceiling set by the two disagreement rates.";
  }
  if (first) {
    explanation += " The first impossible panel has " + first.toLocaleString("en") + " readers.";
    if (first > 2n && readers !== String(first - 1n) && String(first - 1n).length <= 40) {
      testButton("Try " + (first - 1n) + " readers", first - 1n, inputs);
    }
    if (readers !== String(first) && String(first).length <= 40) testButton("Test first failure", first, inputs);
  } else {
    explanation += " Every finite panel size is possible at these rates.";
  }
  setDecision(feasible ? "yes" : "no", title, explanation);
  support(certificate, false);
}

// Place a rate within its own interval without losing close rational endpoints.
function position(low, value, high) {
  const [[a, b = 1n], [m, n = 1n], [x, y = 1n]] =
    [low, value, high].map(term => term.split("/").map(BigInt));
  return Number(10000n * (m*b - a*n) * y / ((x*b - a*y) * n)) / 100;
}

function intervalResult({ readers, rates, upper, bounds }, inputs, limits) {
  const { allSymmetric, some, bestRates, bestCertificate, infeasibleRates } = bounds;
  if (allSymmetric) {
    setDecision("yes", "Every symmetric triple works", "One device can be constructed for each rate triple in these intervals.");
  } else if (some) {
    setDecision("some", "Some rate triples work", "These intervals contain both feasible and impossible combinations. Compare the examples below.");
  } else {
    setDecision("no", "No rate triple works", bounds.obstruction === "arm" ?
      "Even the lowest permitted disagreement exceeds a single experiment’s limit." :
      "Even the most favorable rates cannot reach the requested calibration bias.");
  }
  $("comparisons").replaceChildren();
  for (const [label, triple] of [["Lower", rates], ["Upper", upper], ["Best", bestRates], ["Impossible", infeasibleRates]]) {
    if (!triple) continue;
    const row = el("tr");
    const heading = el("th", label);
    heading.scope = "row";
    if (label === "Best") row.className = some ? "best" : "impossible";
    if (label === "Impossible") row.className = "impossible";
    row.append(heading);
    triple.forEach((value, i) => {
      const cell = el("td", value);
      if (label === "Best" && rates[i] !== upper[i]) {
        const line = el("div", null, "interval-line");
        line.setAttribute("aria-hidden", "true");
        const marker = el("span");
        marker.style.left = position(rates[i], value, upper[i]) + "%";
        line.append(marker);
        cell.append(line);
      }
      row.append(cell);
    });
    $("comparisons").append(row);
  }
  let note = bestRates ? "The best rates give the most favorable test of feasibility." :
    "A single experiment rules out the entire range before a distribution is needed.";
  if (bestRates && rates.some((v, i) => v !== upper[i])) {
    note += " Each dot locates that rate between its lower and upper endpoints.";
  }
  if (bestRates?.some(rate => rate.length > 64)) note += " The best rates exceed the input length limit. Download the exact certificate to inspect them.";
  $("rangeNote").textContent = note;
  if (bestRates) testButton("Test best rates", readers, bestRates);
  testButton("Test lower endpoint", readers, inputs);
  testButton("Test upper endpoint", readers, limits);
  support(bestCertificate, true);
}

async function run(updateURL, focus = false, params = new URLSearchParams(new FormData($("controls")))) {
  pending("Checking the panel…");
  controller = new AbortController();
  const { signal } = controller;
  try {
    const response = await fetch("/api/panels?" + params, { signal });
    const raw = await response.text();
    if (signal.aborted) return;
    if (!response.headers.get("Content-Type")?.includes("application/json")) throw new Error("Server unavailable");
    // Preserve counts larger than Number.MAX_SAFE_INTEGER. Keep the wire JSON intact for download.
    const data = JSON.parse(raw.replace(/("minority"\s*:\s*)(\d+)(?=\s*[,}])/g, '$1"$2"'));
    if (!response.ok) {
      $("status").textContent = "";
      $("error").textContent = data.error || "The panel could not be checked.";
      return;
    }
    $("actions").replaceChildren();
    $("rangeResult").hidden = !data.bounds;
    $("scope").textContent = data.readers + " readers · " + (data.bounds ? "Intervals" : "Fixed rates");
    const inputs = [..."adr"].map(k => params.get(k));
    if (data.bounds) intervalResult(data, inputs, [..."ADR"].map(k => params.get(k)));
    else fixedResult(data, inputs);
    if (updateURL && location.search !== "?" + params) history.pushState(null, "", "?" + params);
    exportData = { raw, url: new URL("?" + params, location.href).href, readers: data.readers };
    $("result").hidden = false;
    $("status").textContent = "";
    $("announcement").textContent = $("verdict").textContent + ". " + $("summary").textContent;
    if (focus) $("verdict").focus();
  } catch {
    if (signal.aborted) return;
    $("status").textContent = "";
    $("error").textContent = "Cannot reach the panel calculator. Start the local research server with python tools/research/library.py serve and retry.";
  }
}

function restore() {
  if (!location.search) {
    load(examples.five[0].split(" "));
    run(false);
    return;
  }
  const params = new URLSearchParams(location.search);
  const fields = [..."ADR"].some(k => params.has(k)) ? keys : "nadr";
  load(Array.from(fields, k => params.get(k)));
  run(false, false, params);
}

$("controls").onsubmit = event => {
  event.preventDefault();
  run(true, true);
};
$("controls").oninput = event => {
  if (event.target.id !== "example") pending("Check the panel to see results for the edited rates.");
};
$("example").onchange = event => {
  load(examples[event.target.value][0].split(" "));
  run(true);
};
for (const id of ["fixed", "interval"]) {
  $(id).onclick = () => {
    if (rangeMode() === (id === "interval")) return;
    mode(id === "interval");
    pending("Enter the rates and check the panel.");
  };
}
for (const [id, delta] of [["less", -1n], ["more", 1n]]) {
  $(id).onclick = () => {
    $("n").value = String(BigInt($("n").value) + delta);
    run(true);
  };
}
$("download").onclick = () => {
  if (!exportData) return;
  const url = URL.createObjectURL(new Blob([exportData.raw], { type: "application/json" }));
  const download = el("a");
  download.href = url;
  download.download = "panel-" + exportData.readers + ".json";
  download.click();
  setTimeout(() => URL.revokeObjectURL(url), 30000);
};
$("copy").onclick = async () => {
  const current = exportData;
  if (!current) return;
  try {
    await navigator.clipboard.writeText(current.url);
    if (exportData === current) $("copy").textContent = $("announcement").textContent = "Copied";
  } catch {
    if (exportData !== current) return;
    $("manual").value = current.url;
    $("manual").hidden = false;
    $("manual").select();
  }
};
window.addEventListener("popstate", restore);
restore();
