// Run with node explorer/test-library.mjs [port] against the local research server.
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { chromium } from "playwright-core";

const port = Number(process.argv[2] || 8765);
assert(Number.isInteger(port) && port > 0 && port <= 65535, "Expected a local port");
const base = `http://localhost:${port}/explorer/library.html`;
const graphURL = new URL("../build/research/library.json", base).href;
const scratch = fileURLToPath(new URL("../build/research/", import.meta.url));
// Playwright places the temporary profile and downloads here and cleans them on close.
process.env.TEMP = process.env.TMP = process.env.TMPDIR = scratch;
const browser = await chromium.launch({ channel: "chrome", headless: true });
try {
  const page = await browser.newPage({ viewport: { width: 1280, height: 800 } });
  page.setDefaultTimeout(8000);
  const errors = [];
  page.on("pageerror", error => errors.push(error.message));
  const graph = await (await page.request.get(graphURL)).json();
  const ids = new Set(graph.nodes.map(node => node.id));
  const edgeKeys = new Set(graph.edges.map(edge => JSON.stringify(edge)));
  const loc = selector => page.locator(selector);
  const text = selector => loc(selector).textContent();
  const open = async hash => {
    await page.goto(base + hash);
    await loc("main").waitFor();
  };
  const record = async id => {
    await page.waitForFunction(key => document.querySelector("#identifier").textContent === key, id);
    await loc("#title").waitFor();
  };
  const choose = async id => {
    await loc("#query").fill(id);
    await loc("#query").press("Enter");
    await page.waitForFunction(key => document.querySelector("#second .identifier")?.textContent === key, id);
  };
  const fits = async () => {
    const overflow = await page.evaluate(() => {
      const boxes = [document.documentElement, ...document.querySelectorAll("article, .catalog, .results")];
      return boxes.map(box => box.scrollWidth - box.clientWidth);
    });
    assert(overflow.every(extra => extra <= 1), "Horizontal overflow " + overflow);
  };
  const downloadJSON = async () => {
    const [download] = await Promise.all([page.waitForEvent("download"), loc("#export").click()]);
    const parts = [];
    for await (const chunk of await download.createReadStream()) parts.push(chunk);
    const data = JSON.parse(Buffer.concat(parts).toString());
    const included = new Set(data.nodes.map(node => node.id));
    for (const key of included) assert(ids.has(key), "Unknown node " + key);
    for (const edge of data.edges) {
      assert(edgeKeys.has(JSON.stringify(edge)), "Unknown or reversed edge " + edge);
      assert(included.has(edge[0]) && included.has(edge[2]), "Missing endpoint " + edge);
    }
    return data;
  };

  await open("#K.MND.007");
  await record("K.MND.007");
  assert.equal(await text("#count"), graph.nodes.length.toLocaleString("en") + " records");
  assert.match(await loc("#original").getAttribute("href"), /\.lean#L\d+$/);
  assert.equal((await downloadJSON()).edges.length, graph.edges.filter(([a, , b]) => [a, b].includes("K.MND.007")).length);
  await loc("#compare").click();
  await loc("#pin").waitFor();
  await loc("#kind").selectOption("Conclusion");
  await loc("#area").selectOption("MAT");
  await choose("K.MAT.031");
  await loc("#method").selectOption("proof");
  assert.equal(await loc("#trail li").count(), 2);
  assert.equal(await text("#trail .reference .identifier"), "K.MND.006");
  assert.equal(new URL(page.url()).hash, "#compare?from=K.MND.007&to=K.MAT.031&via=proof");
  await loc("#swap").click();
  await page.waitForFunction(() => document.querySelector("#trailStatus").textContent.startsWith("No trail"));
  assert.equal((await downloadJSON()).comparison.steps, null);
  await page.goBack();
  await loc("#trail .reference").click();
  await record("K.MND.006");
  await page.goBack();
  await loc("#trail .reference").waitFor();
  await fits();

  const a = "K.HNG.042", b = "K.MAT.072";
  await open(`#compare?from=${a}&to=${b}&via=all`);
  await loc("#analysis").waitFor();
  assert.match(await text("#trail"), /shared evidence candidate/);
  await loc("#method").selectOption("evidence");
  assert.equal(await loc("#trail li").count(), 2);
  const expected = id => new Set(graph.edges
    .filter(([from, relation]) => from === id && ["textual_witness", "empirical_calibration"].includes(relation))
    .map(edge => edge[2]));
  const shared = expected(a).intersection(expected(b));
  assert(shared.size > 0);
  await loc("#jumpShared").click();
  assert(await loc("#sharedTitle").evaluate(h => h === document.activeElement && h.getBoundingClientRect().bottom <= innerHeight));
  const data = await downloadJSON();
  const { comparison } = data;
  assert.deepEqual(new Set(comparison.joins.filter(item => item.group === "evidence").map(item => item.id)), shared);
  assert.deepEqual(comparison.steps.map(step => step.direction), ["forward", "reverse"]);
  assert.equal(comparison.fragment, new URL(page.url()).hash);
  for (const step of comparison.steps) assert(data.edges.some(edge => JSON.stringify(edge) === JSON.stringify(step.edge)));

  // A comparison is a reusable graph even when the main graph is unavailable.
  await page.route(graphURL, route => route.abort());
  await page.goto(base);
  await page.reload();
  await loc("#file").setInputFiles({ name: "excerpt.json", mimeType: "application/json", buffer: Buffer.from(JSON.stringify(data)) });
  await loc("#analysis").waitFor();
  assert.equal(await text("#trailStatus"), "2 links");
  assert.equal(new URL(page.url()).hash, comparison.fragment);
  await page.unroute(graphURL);
  await page.reload();
  await loc("#analysis").waitFor();

  await open("#compare?from=K.ONT.033&to=K.PER.005&via=theorem");
  await loc("#analysis").waitFor();
  assert.match(await text("#methodNote"), /before pruning/);
  assert.match(await text("#joins"), /Environment\.retention_pos/);
  await open("#compare?from=K.ONT.002&to=K.ONT.001&via=conceptual");
  await loc("#analysis").waitFor();
  assert.match(await text("#trail"), /conceptual/);

  await open("#compare?from=tl:ch5:opening_arc&to=tl:ch5:assisted_attention&via=readings");
  await loc("#analysis").waitFor();
  assert.match(await text("#trail"), /1,944 selections/);
  assert.match(await text("#trail"), /selects Arc/);
  await loc("#swap").click();
  await page.waitForFunction(() => document.querySelector("#trail").textContent.includes("Whenever A follows"));
  assert.match(await text("#trail"), /catalog implication/i);
  await open("#compare?from=tl:ch4:restoration&to=tl:ch5:opening_arc&via=readings");
  await loc("#analysis").waitFor();
  assert.equal(await text("#trailStatus"), "No direct comparison in this graph.");

  await open("#compare?from=tl:PHIL.FS.005:apply1&to=K.FIN.011&via=bindings");
  await loc("#analysis").waitFor();
  assert.equal(await loc("#trail li").count(), 2);
  assert.match(await text("#trail"), /UNIVERSAL_SYMMETRY/);
  assert.match(await text("#trail"), /textual_witness/);

  await open("#compare?from=tl:PHIL.CG.009:apply1&to=tl:PHIL.CG.009:apply2&via=compilation");
  await loc("#analysis").waitFor();
  assert.match(await text("#trail"), /Neither clause rule accepts/);
  await loc("#swap").click();
  await page.waitForFunction(() => document.querySelector("#first").textContent.includes("apply2"));
  assert.match(await text("#trail"), /Neither clause rule accepts/);
  await loc("#method").selectOption("readings");
  assert.match(await text("#trail"), /Recorded counterexample/);

  for (const width of [768, 390, 320]) {
    await page.setViewportSize({ width, height: 740 });
    await open("#study:cuts");
    await record("study:cuts");
    if (width < 760) await loc("#back").click();
    await loc("#query").fill("study:cuts");
    await loc("#matches a").first().click();
    await loc("#compare").waitFor();
    await loc("#compare").click();
    await loc("#pin").waitFor();
    await fits();
    await choose("study:phase");
    await fits();
    assert.equal(await text("#trailStatus"), "One direct link");
    const article = loc("article");
    await article.evaluate(box => { box.scrollTop = box.scrollHeight; });
    assert(await article.evaluate(box => box.scrollTop + box.clientHeight >= box.scrollHeight - 1));
    if (width < 760) {
      await loc("#back").click();
      await choose("guide:methods/shared-proofs");
      assert(await article.evaluate(box => box.scrollTop === 0));
      await fits();
    }
    await loc("#compare").click();
    await record("study:cuts");
    assert.equal(await loc("#query").inputValue(), "study:cuts");
  }
  await open("#compare?from=missing&to=study:cuts&via=proof");
  assert.equal(await text("#title"), "Record unavailable");
  assert(await loc("#export").isHidden());
  assert.deepEqual(errors, []);
  console.log(`Library browser checks passed on ${graph.nodes.length} records and ${graph.edges.length} links.`);
} finally {
  await browser.close();
}
