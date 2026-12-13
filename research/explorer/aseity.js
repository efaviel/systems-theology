"use strict";
const byId = id => document.getElementById(id);
const node = (tag,text) => {
  const e = document.createElement(tag);
  e.textContent = text;
  return e;
};
const digits = n => n.toString(2).padStart(3,"0");
const fmt = n => String(Number(n.toFixed(2)));
function verdict(id,name,forced) {
  const e=byId(id);
  e.className=forced?"forced":"rival";
  e.replaceChildren(node("span",name), node("strong",forced?"Forced":"Rival fits"));
}
function compare() {
  // Work in tenths until the decision. Only the display uses decimal rounding.
  const d=Number(byId("demand").value), b=Number(byId("gain").value);
  const delta=Number(byId("allow").value), unknown=byId("unknown").checked;
  byId("bound").value=fmt(b/10);
  byId("delta").value=fmt(delta/10);
  const blind=b===10, free=unknown && b>0;
  const margin=b+delta;
  const grid=!blind && !free && margin<10*(d+1);
  const real=!blind && !free && margin<=10*(d-1);
  verdict("grid","Whole steps",grid);
  verdict("continuous","Continuous",real);
  byId("explain").textContent=blind
    ?"Every intrinsic gap passes this test. The offer itself caps possible gain at one."
    :free
    ?"A small gain can correspond to a large unused causal margin. One permitted conversion rate suffices to keep a rival."
    :"The causal margin can reach "+fmt(margin/10)+". A whole-step rival needs at least "+(d+1)+
      ". A continuous rival needs strictly more than "+(d-1)+".";
  let msg;
  if (real) {
    msg="Neither scale leaves enough room for a source below level one to have capacity strictly above "+d+".";
  } else {
    // An explicit rival. Rate 40 handles the smallest positive slider bound of 0.1.
    const rate=free && !blind?40:1, gap=blind?3:b/10;
    const step=grid?(margin-10*(d-1))/20:1;
    const f=1-step, k=d+step;
    msg=(grid?"A continuous rival":"A rival on both scales")+" has formal level "+fmt(f)+
      " and capacity "+fmt(k)+". With intrinsic gap "+fmt(gap)+" and rate "+rate+
      ", the possible gain is "+fmt(Math.min(gap,1))+".";
  }
  byId("example").textContent=msg;
}
const inputs=["intel","intent","good","actual","both","closed"].map(byId);
const labels=["Intelligence","Intention","Goodness"];
const split=()=>byId("relation").value==="split";
function reasons(bits) {
  const all=bits.slice(0,3)==="111", actual=bits[3]==="1", both=bits[4]==="1", closed=bits[5]==="1";
  const errors=[];
  if (both && !actual) errors.push("Both worlds include the actual world.");
  if (all && !actual) errors.push("All three formal qualities already meet the actual unit demands.");
  if (!split() && closed && actual && !all) errors.push("With zero room for gain, capacity equals the formal level on each axis. Actual demand then requires all three qualities. Try independent ceilings to see what changes.");
  return errors;
}
function select(bits) {
  inputs.forEach((box,i)=>{box.checked=bits[i]==="1"});
  for (const btn of byId("matrix").querySelectorAll("button"))
    btn.setAttribute("aria-pressed",String(btn.dataset.bits===bits));
  const errors=reasons(bits);
  const target=byId("witness");
  target.replaceChildren(node("h3",errors.length?"Excluded":"A working example"));
  if (errors.length) {
    for (const error of errors) target.append(node("p",error));
    return;
  }
  const floor=bits[5]==="1" && !split()?0:bits[4]==="1"?3:bits[3]==="1"?2:1;
  const table=node("table","");
  const headings=table.insertRow();
  for (const label of ["Quality","Level","Act","Receive","Gain"]) headings.append(node("th",label));
  labels.forEach((label,i)=>{
    const f=bits[i]==="0"?0:bits[4]==="1"?2:1, k=Math.max(f,floor);
    const row=table.insertRow();
    const passive=split()?f+Number(bits[5]==="0"):k;
    row.append(node("th",label),node("td",f),node("td",k),node("td",passive),node("td",Math.min(1,passive-f)));
  });
  target.append(table,node("p","Act and Receive give the two ceilings. Gain is the most the source could gain from a unit offer."));
}
function matrix() {
  const m=byId("matrix");
  m.replaceChildren();
  let count=0;
  m.append(node("span",""));
  for (let c=0;c<8;c++) m.append(node("span",digits(c)));
  for (let r=0;r<8;r++) {
    m.append(node("span",digits(r)));
    for (let c=0;c<8;c++) {
      const bits=digits(r)+digits(c);
      const errors=reasons(bits);
      if(!errors.length)count++;
      const btn=node("button",errors.length?"×":"✓");
      btn.className=errors.length?"fail":"";
      btn.dataset.bits=bits;
      btn.title=digits(r)+" / "+digits(c)+" · "+(errors.join(" ")||"Fits");
      btn.setAttribute("aria-label",btn.title);
      btn.addEventListener("click",()=>select(bits));
      m.append(btn);
    }
  }
  byId("key").textContent=count+" fit · "+(64-count)+" excluded"+(split()?" · 14 newly possible":"");
}
function init() {
  const update=()=>select(inputs.map(e=>Number(e.checked)).join(""));
  matrix();
  byId("relation").addEventListener("change",()=>{matrix();update()});
  for(const e of inputs)e.addEventListener("change",update);
  update();
  for(const id of ["demand","gain","allow","unknown"]) byId(id).addEventListener("input",compare);
  byId("exact").addEventListener("click",()=>{
    byId("gain").value=byId("allow").value="0";
    compare();
  });
  compare();
}
init();
