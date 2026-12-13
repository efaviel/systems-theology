// Run node explorer/test-aseity.mjs [port] against library.py serve.
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { chromium } from "playwright-core";

const port=Number(process.argv[2]||8765);
assert(Number.isInteger(port)&&port>0&&port<=65535);
const base="http://localhost:"+port+"/explorer/";
const scratch=fileURLToPath(new URL("../build/research/",import.meta.url));
process.env.TEMP=process.env.TMP=process.env.TMPDIR=scratch;
const browser=await chromium.launch({channel:"chrome",headless:true});
try {
  const page=await browser.newPage({viewport:{width:1400,height:1050}});
  page.setDefaultTimeout(8000);
  const errors=[];
  page.on("pageerror",error=>errors.push(error.message));
  const fit=async name=>{
    for(const width of [1400,1060,940,790,680,390,320]) {
      await page.setViewportSize({width,height:width<700?844:1060});
      const extra=await page.evaluate(()=>document.documentElement.scrollWidth-innerWidth);
      assert(extra<=1,name+" overflow "+extra+" at "+width);
      if(width===1400||width===390)await page.screenshot({path:scratch+name+width+".png",fullPage:true});
    }
  };
  await page.goto(base+"metaphysics.html#meaning");
  await page.locator("#topic h2").waitFor();
  assert.equal(await page.locator("#route a").count(),8);
  assert.match(await page.locator("#topic h2").innerText(),/refer/);
  await page.locator("#key").check();
  assert.equal(await page.locator("#result").getAttribute("data-pass"),"true");
  await page.locator("#chain").selectOption("echo");
  assert.equal(await page.locator("#result").getAttribute("data-pass"),"false");
  await page.locator("#menu").selectOption("both");
  assert.equal(await page.locator("#result").getAttribute("data-pass"),"true");
  const data=await page.evaluate(()=>{
    const el=id=>document.getElementById(id);
    const answers=[];
    for(let m=0;m<256;m++) {
      ["slate","key","copy","plain","grant","veto"].forEach((id,i)=>{el(id).checked=!!(m&(1<<i))});
      el("chain").selectedIndex=Number(!!(m&64));
      el("menu").selectedIndex=Number(!!(m&128));
      el("chain").dispatchEvent(new Event("change"));
      answers.push([el("result").dataset.pass==="true",el("steps").children[0].className==="forced"]);
    }
    return answers;
  });
  for(const [mask,[passed,recognized]] of data.entries()){
    const clear=Boolean((mask&8)||((mask&5)&&(mask&2)&&!(mask&64)));
    assert.equal(recognized,clear,"signal mask "+mask);
    assert.equal(passed,(mask&48)===48&&(!!(mask&128)||clear),"trial mask "+mask);
  }
  await page.locator("#start").click();
  const links=await page.evaluate(()=>Object.values(routes).flatMap(r=>[r[4],r[6]]).map(h=>new URL(h,location.href).href));
  for(const href of new Set(links))assert.equal((await page.request.get(href)).status(),200,href);
  await fit("metaphysics");
  await page.goto(base+"aseity.html");
  await page.locator("#matrix button").first().waitFor();
  const patterns=await page.evaluate(()=>{
    const result=[];
    for(const mode of ["shared","split"]) {
      const select=document.getElementById("relation");
      select.value=mode;select.dispatchEvent(new Event("change"));
      for(const button of document.querySelectorAll("#matrix button")){
        button.click();
        const rows=[...document.querySelectorAll("#witness tr")].slice(1).map(r=>[...r.cells].slice(1).map(td=>Number(td.textContent)));
        result.push([mode,button.dataset.bits,rows]);
      }
    }
    return result;
  });
  assert.equal(patterns.length,128);
  for(const mode of ["shared","split"]) {
    const cases=patterns.filter(([kind])=>mode===kind);
    assert.equal(cases.filter(([, , rows])=>rows.length).length,mode==="shared"?32:46);
    for(const [,bits,rows] of cases) {
      const [i,j,k,a,u,c]=bits.split("").map(Number);
      const valid=(!u||a)&&(!(i&&j&&k)||a)&&(mode==="split"||!(a&&c)||!!(i&&j&&k));
      assert.equal(rows.length,valid?3:0,bits);
      if(!valid)continue;
      const pays=d=>rows.every(([f,K])=>f>=d||K>d);
      assert.equal([...rows.map(([f])=>f>=1),pays(1),pays(2),rows.every(([, , ,g])=>!g)].map(Number).join(""),bits);
      for(const [f,K,H,g] of rows){
        assert(K>=f&&H>=f);assert.equal(g,Math.min(1,H-f));
        if(mode==="shared")assert.equal(K,H);
      }
    }
  }
  const issues=await page.evaluate(()=>{
    const el=id=>document.getElementById(id),issues=[];
    for(let d=1;d<=2;d++)for(const u of [false,true])for(let b=0;b<=10;b++)for(let x=0;x<=30;x++) {
      el("demand").value=String(d);el("unknown").checked=u;el("gain").value=b;el("allow").value=x;
      el("gain").dispatchEvent(new Event("input"));
      const useful=b<10&&(!u||b===0);
      if(el("grid").classList.contains("forced")!==(useful&&b+x<10*(d+1))||
         el("continuous").classList.contains("forced")!==(useful&&b+x<=10*(d-1)))issues.push([d,u,b,x]);
    }
    return issues;
  });
  assert.deepEqual(issues,[]);
  await page.reload();
  await page.locator("#matrix button").first().waitFor();
  await fit("aseity");
  assert.deepEqual(errors,[]);
  console.log("Passed 256 map examples, 128 claim patterns, 1364 calibration tests, entry links and mobile layouts.");
} finally {await browser.close()}
