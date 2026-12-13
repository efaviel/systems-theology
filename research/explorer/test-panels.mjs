// Run node explorer/test-panels.mjs [port] against the local research server.
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { chromium } from "playwright-core";

const port = Number(process.argv[2] || 8765);
assert(Number.isInteger(port) && port > 0 && port <= 65535, "Expected a local port");
const base = "http://localhost:" + port + "/explorer/panels.html";
const scratch = fileURLToPath(new URL("../build/research/", import.meta.url));
process.env.TEMP = process.env.TMP = process.env.TMPDIR = scratch;
const browser = await chromium.launch({ channel: "chrome", headless: true });
try {
  const page = await browser.newPage({ viewport: { width: 1280, height: 800 },
    permissions: ["clipboard-read", "clipboard-write"] });
  page.setDefaultTimeout(6000);
  const errors = [];
  page.on("pageerror", error => errors.push(error.message));
  const loc = selector => page.locator(selector);
  const text = selector => loc(selector).textContent();
  const verdict = async state => {
    await loc("#result").waitFor();
    assert.equal(await loc("#result").getAttribute("data-verdict"), state);
  };
  const open = async (search, state) => {
    await page.goto(base + search);
    await verdict(state);
  };
  const fits = async () => {
    const extra = await page.evaluate(() => document.documentElement.scrollWidth - innerWidth);
    assert(extra <= 1, "Page overflow " + extra);
  };
  const example = async (key, state) => {
    await loc("#example").selectOption(key);
    await verdict(state);
  };
  const download = async () => {
    const [file] = await Promise.all([page.waitForEvent("download"), loc("#download").click()]);
    const chunks = [];
    for await (const chunk of await file.createReadStream()) chunks.push(chunk);
    const json = Buffer.concat(chunks).toString();
    assert.equal(file.suggestedFilename(), "panel-" + JSON.parse(json).readers + ".json");
    return json;
  };

  await open("", "no");
  await fits();
  assert.match(await text("#summary"), /3\/1700/);
  assert.match(await text("#gauges"), /441\/1156/);
  assert.match(await text("#support"), /125\/272/);
  const first = JSON.parse(await download());
  assert.equal(first.firstImpossible, "5");
  assert.equal(first.certificate.feasible, false);
  assert.deepEqual(first.rates, ["2/25", "2/17", "25/136"]);
  for (const link of await loc("a").all()) {
    assert((await page.request.get(new URL(await link.getAttribute("href"), base).href)).ok());
  }
  await loc("#actions button").click();
  await verdict("yes");
  assert.equal(await loc("#n").inputValue(), "4");
  await loc("#more").click();
  await verdict("no");
  await loc("#less").click();
  await verdict("yes");
  await loc("#theme").click();
  await page.reload();
  await verdict("yes");
  assert.equal(await loc("html").getAttribute("data-theme"), "light");

  await example("three", "yes");
  assert.equal(await loc("#support tr").count(), 3);
  assert.match(await text("#support"), /15\/32/);
  await example("infinite", "yes");
  assert.match(await text("#summary"), /Every finite/);
  await example("near", "yes");
  assert.match(await text("#summary"), /218,750,000,002/);
  await loc("#actions button").last().click();
  await verdict("no");
  assert.equal(await loc("#n").inputValue(), "218750000002");
  await example("arm", "no");
  assert(await loc("#bias").isHidden());
  assert.match(await text("#summary"), /2\/3/);

  await example("interior", "some");
  const ranges = page.url();
  assert.match(await text("#comparisons"), /27\/130/);
  assert.equal(await loc("#comparisons .interval-line span").evaluate(dot => dot.style.left), "69.23%");
  assert.equal(JSON.parse(await download()).bounds.bestCertificate.feasible, true);
  await loc("#copy").click();
  await page.waitForFunction(() => document.getElementById("copy").textContent === "Copied");
  assert.equal(await page.evaluate(() => navigator.clipboard.readText()), ranges);
  for (const [label, state] of [["best rates", "yes"], ["lower endpoint", "no"], ["upper endpoint", "no"]]) {
    await page.getByRole("button", { name: "Test " + label }).click();
    await verdict(state);
    await page.goBack();
    await loc("#rangeResult").waitFor();
    assert.equal(page.url(), ranges);
  }

  await open("?n=4&a=0.5&d=0&r=0&A=.5&D=1/10&R=1/10", "yes");
  assert.match(await text("#verdict"), /Every symmetric/);
  await open("?n=4&a=1/2&d=3/4&r=0&A=1/2&D=1&R=1", "no");
  assert(await loc("#distribution").isHidden());
  await loc("#fixed").click();
  assert(await loc("#result").isHidden());
  assert(await loc("#A").isDisabled());
  await loc("#d").fill("1/0");
  await loc("#d").press("Enter");
  await loc("#error").waitFor();
  assert.match(await text("#error"), /nonzero/);
  await loc("#d").fill("0");
  await loc("#calculate").click();
  await verdict("yes");
  await loc("#interval").click();
  await loc("#A").fill("1/4");
  await loc("#calculate").click();
  await loc("#error").waitFor();
  assert.match(await text("#error"), /lower endpoint/);

  for (const width of [850, 768, 390, 320]) {
    await page.setViewportSize({ width, height: 760 });
    await page.goto(ranges);
    await verdict("some");
    await fits();
    await open("?n=123456789123456789123456789&a=1/2&d=1/4&r=1/2", "yes");
    await fits();
    assert.match(await text("#support"), /61728394561724466190737713/);
  }
  assert.match(await download(), /"minority":\s*61728394561724466190737713/);
  // A slow response cannot overwrite a newer input or its download.
  const slow = "**/api/panels?n=4&*";
  let resume;
  const delayed = new Promise(resolve => { resume = resolve; });
  await page.route(slow, async route => {
    await delayed;
    await route.continue().catch(() => {}); // Aborted requests can disappear before continuation.
  });
  const requested = page.waitForRequest(slow);
  await loc("#example").selectOption("three");
  await requested;
  await example("five", "no");
  resume();
  await page.unroute(slow);
  assert.equal(JSON.parse(await download()).readers, "5");
  await page.evaluate(() => Object.defineProperty(navigator, "clipboard", { value: undefined }));
  await loc("#copy").click();
  await loc("#manual").waitFor();
  assert.equal(await loc("#manual").inputValue(), page.url());
  // The read-only fallback must leave the current results available.
  await verdict("no");
  await page.route("**/api/panels?*", route => route.abort());
  await loc("#calculate").click();
  await loc("#error").waitFor();
  assert.match(await text("#error"), /research server/);
  assert(await loc("#result").isHidden());
  await page.unroute("**/api/panels?*");
  await loc("#calculate").click();
  await verdict("no");
  assert.deepEqual(errors, []);
  console.log("Panel browser checks passed, including interval witnesses and large counts.");
} finally {
  await browser.close();
}
