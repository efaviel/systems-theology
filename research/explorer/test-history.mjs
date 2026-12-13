// Run node explorer/test-history.mjs [port] against the local research server.
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { chromium } from "playwright-core";

const port = Number(process.argv[2] || 8765);
assert(Number.isInteger(port) && port > 0 && port <= 65535);
const base = "http://localhost:" + port + "/explorer/history.html";
const scratch = fileURLToPath(new URL("../build/research/", import.meta.url));
process.env.TEMP = process.env.TMP = process.env.TMPDIR = scratch;
const browser = await chromium.launch({ channel:"chrome", headless:true });
try {
  const page = await browser.newPage({ viewport:{width:1440,height:970} });
  page.setDefaultTimeout(9000);
  const errors = [];
  page.on("pageerror", error => errors.push(error.message));
  const loc = selector => page.locator(selector);
  const pageData = await (await page.request.get(new URL("../build/research/history.json",base).href)).json();
  const first = async id => page.waitForFunction(i=>document.querySelector("#rows a[aria-current]")?.hash==="#"+i,id);
  const fit = async () => {
    const extra = await page.evaluate(()=>document.documentElement.scrollWidth - innerWidth);
    assert(extra<=1,"Unexpected overflow " + extra);
  };
  await page.goto(base);
  await first("nature-hot-universe");
  assert.equal(await loc("#rows a").count(),pageData.cases.length);
  assert.equal(await loc("#eras button").count(),Object.keys(pageData.eras).length);
  await fit();
  await page.screenshot({path:scratch+"atlas-desktop.png"});
  await loc('#legend [data-kind="miracle"]').click();
  assert.equal(await loc("#rows a").count(),pageData.stats.kinds.miracle);
  await loc("#reset").click();
  await loc("#find").fill("Cascadia");
  await loc('#rows [href="#puzzle-cascadia"]').click();
  await first("puzzle-cascadia");
  await loc('#case [href="#ot-sea-crossing"]').click();
  await first("ot-sea-crossing");
  assert.equal(await loc("#find").inputValue(),"");
  await loc("#case .buttons a[href*='library.html']").click();
  await page.waitForFunction(()=>document.querySelector("#identifier")?.textContent==="event:ot-sea-crossing");
  assert.match(await loc("#original").getAttribute("href"),/history\.html#ot-sea-crossing$/);
  await page.goto(base+"#register");
  await loc("#register[open]").waitFor();
  assert.equal(await loc("#unlinked a").count(),pageData.stats.unlinked);
  assert.equal(await loc("#outside a").count(),Object.keys(pageData.outside).length);
  assert.equal(await loc("#bookrows tr").count(),Object.keys(pageData.books).length);
  await loc("#bookrows").getByRole("button",{name:"Mark",exact:true}).click();
  assert.equal(await loc("#book").inputValue(),"Mark");
  assert.equal(await loc("#rows a").count(),pageData.books.Mark.cases);
  await loc("#scope").selectOption("overlap");
  const [download] = await Promise.all([page.waitForEvent("download"),loc("#save").click()]);
  const parts = [];
  for await (const chunk of await download.createReadStream()) parts.push(chunk);
  const selection = JSON.parse(Buffer.concat(parts).toString());
  assert.equal(selection.filters.book,"Mark");
  assert(selection.cases.length>0);
  for (const e of selection.cases)
    assert(e.refs.some(r=>e.refBooks[r]==="Mark" && !e.matches[r].length));
  await loc("#scope").selectOption("partial");
  await loc("#find").fill("qqqqqqqq");
  assert(await loc("#save").isDisabled());
  await loc("#reset").click();
  await loc("#book").selectOption("2 Peter");
  await loc("#scope").selectOption("full");
  await first("church-mountain");
  await loc('#case [href="#gospel-transfiguration"]').click();
  await first("gospel-transfiguration");
  await loc("#case .links").first().locator("summary").click();
  assert.equal(await page.getByText("No overlapping primary Scripture record.",{exact:true}).count(),3);
  await loc("#case summary").filter({hasText:"TextLogic"}).click();
  await loc("#case a[href*='mountain.md']").waitFor();
  await loc("#reset").click();
  await loc("#scope").selectOption("conflict");
  assert.equal(await loc("#rows a").count(),pageData.cases.filter(e=>Object.values(e.readings).some(r=>r.conflicts.length)).length);
  await loc("#case summary").filter({hasText:"conflict to review"}).click();
  await loc("#case a[href*='speakers.md']").waitFor();
  await loc("#scope").selectOption("edition");
  await loc("#case summary").filter({hasText:"TextLogic"}).click();
  assert.match(await loc("#case").innerText(),/No word rows/);
  await loc("#reset").click();
  for(const width of [1240,1120,825,760,390,320]) {
    await page.setViewportSize({width,height:840});
    await fit();
  }
  await page.setViewportSize({width:390,height:844});
  await page.goto(base+"#gospel-empty-tomb");
  await first("gospel-empty-tomb");
  await loc("#case").scrollIntoViewIfNeeded();
  await page.screenshot({path:scratch+"atlas-mobile.png"});
  await loc("#case .mobile").click();
  await loc('#rows a[aria-current]').click();
  await page.waitForFunction(()=>document.querySelector("#case").getBoundingClientRect().top<20);
  assert.deepEqual(errors,[]);
  console.log("Timeline, book coverage, comparison links, downloads and responsive layouts passed.");
} finally {
  await browser.close();
}
