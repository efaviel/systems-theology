"use strict";
const el = id => document.getElementById(id);
const node = (tag, text, cls) => {
  const e = document.createElement(tag);
  if (text != null) e.textContent = text;
  if (cls) e.className = cls;
  return e;
};
const anchor = (href, label) => {
  const a = node("a", label);
  a.href = href;
  return a;
};
const normalize = s => s.normalize("NFKD").replace(/\p{M}/gu, "").toLowerCase();
const kinds = {
  physical: ["Physical history", "#1a757a"], event: ["Events", "#5e7650"],
  miracle: ["Miracle reports", "#ab6633"], vision: ["Visions", "#805785"],
  text: ["Texts", "#556ca5"], puzzle: ["Historical puzzles", "#9f4955"],
};
const shorts = ["Cosmos","Earth","Life","Origins","Genesis","Families","Exodus","Judges","Kings","Exile","Temple","Gospels","Passion","Acts","Church","Medieval","Print","Modern","Today"];
const keys = ["find","kind","era","book","scope"];
let data, lookup, current, shown, searchIndex;
const small = matchMedia("(max-width:760px)");
const rec = (id, label) => anchor("./library.html#" + encodeURIComponent(id), label || id + " · " + data.titles[id]);
const at = id => "#" + encodeURIComponent(id);
const dot = k => {
  const d = node("i", null, "dot");
  d.style.setProperty("--tone", kinds[k][1]);
  d.setAttribute("aria-hidden", "true");
  return d;
};
const bookMatches = (e,ref) => !el("book").value || e.refBooks[ref] === el("book").value;
function byScope(e) {
  const refs = e.refs.filter(ref=>bookMatches(e,ref));
  const hits = e.anchors.length || Object.values(e.matches).some(items => items.length);
  switch (el("scope").value) {
    case "overlap": return refs.some(ref => !e.matches[ref].length);
    case "partial": return refs.some(ref => e.matches[ref].length && !e.contains[ref].length);
    case "full": return refs.some(ref => e.contains[ref].length);
    case "dossier": return refs.some(ref => e.matches[ref].length) && !e.dossiers.length;
    case "result": return hits && !e.results.length;
    case "linked": return !!e.results.length;
    case "cross": return !!e.related.length;
    case "conflict": return refs.some(r=>e.readings[r]?.conflicts.length);
    case "edition": return refs.some(r=>e.readings[r]?.gaps.length);
    case "sections": return refs.some(r=>e.readings[r]?.scope==="sections");
    default: return true;
  }
}
function makeAxis() {
  for (const [label, n] of [["cases",data.stats.records],["miracle reports",data.stats.kinds.miracle],["puzzles",data.stats.kinds.puzzle]]) {
    const d = node("div",label);
    d.prepend(node("span",n,"num"));
    el("metrics").append(d);
  }
  Object.entries(data.eras).forEach(([id, [name,time]], i) => {
    const rows = data.cases.filter(e => e.era === id);
    el("era").add(new Option(name + " (" + rows.length + ")",id));
    const b = node("button");
    b.title = name + " · " + time + " · " + rows.length + " cases";
    b.setAttribute("aria-label", b.title);
    b.dataset.era = id;
    const bar = node("i");
    for (const [k, [,color]] of Object.entries(kinds)) {
      const size = rows.filter(x=>x.kind===k).length;
      if (size) {
        const s = node("span");
        s.style.flex = size;
        s.style.backgroundColor = color;
        bar.append(s);
      }
    }
    b.append(node("small",String(i+1).padStart(2,"0")),bar,node("span",shorts[i]));
    b.addEventListener("click",()=>{el("era").value = el("era").value === id ? "" : id;filter();});
    el("eras").append(b);
  });
  for (const [k,[label]] of Object.entries(kinds)) {
    const b = node("button",label + " · " + data.stats.kinds[k]);
    b.prepend(dot(k));
    b.dataset.kind = k;
    b.addEventListener("click",()=>{el("kind").value = el("kind").value === k ? "" : k;filter();});
    el("legend").append(b);
    el("kind").add(new Option(label,k));
  }
}
function filters() {
  const terms = normalize(el("find").value).trim().split(/\s+/);
  return data.cases.filter(e => (!el("kind").value || el("kind").value===e.kind)
    && (!el("era").value || el("era").value===e.era)
    && (!el("book").value || e.books.includes(el("book").value))
    && byScope(e) && terms.every(q=>searchIndex.get(e.id).includes(q)));
}
function reset() { for (const key of keys) el(key).value=""; }
function makeTable() {
  for(const [name,info] of Object.entries(data.books)) {
    el("book").add(new Option(name+" ("+info.cases+")",name));
    const tr=node("tr"), h=node("th"), b=node("button",name);
    h.scope="row";
    b.addEventListener("click",()=>{
      reset();
      el("book").value=name;
      filter();
      el("book").focus({preventScroll:true});
      el("book").scrollIntoView({block:"center"});
    });
    h.append(b);tr.append(h);
    const partial=info.references-info.unmatched-info.contained;
    for(const v of [info.cases,info.references,info.contained,partial,info.unmatched,
      info.records ? info.reached+" of "+info.records : "Outside registry"])tr.append(node("td",v));
    el("bookrows").append(tr);
  }
}
function gapLists() {
  const book=el("book").value;
  const missing=data.unlinked.filter(([id,ref])=>bookMatches(lookup.get(id),ref));
  const absent=book ? data.books[book].outside : Object.keys(data.outside);
  const draw=(id,items)=>{
    const target=el(id);
    const label=book ? book+" · " : "All books · ";
    target.replaceChildren(node("p",label+items.length),...items);
  };
  draw("unlinked",missing.map(([id,ref])=>anchor(at(id),ref+" · "+lookup.get(id).title)));
  draw("outside",absent.map(id=>rec(id,data.outside[id])));
}
function filter(id, move=false) {
  shown = filters();
  if (id && lookup.has(id) && !shown.some(e=>e.id===id)) {
    reset();
    shown = data.cases;
  }
  current = shown.find(e=>e.id===id) || shown[0];
  if(el("register").dataset.book!==el("book").value){
    el("register").dataset.book=el("book").value;
    gapLists();
  }
  el("count").textContent = shown.length + " of " + data.cases.length + " cases";
  el("save").disabled = !shown.length;
  for (let selector of ["kind","era"]) {
    for (const b of document.querySelectorAll("[data-"+selector+"]"))
      b.setAttribute("aria-pressed",String(b.dataset[selector]===el(selector).value));
  }
  const rows = el("rows");
  rows.replaceChildren();
  let era;
  for (const e of shown) {
    if (era!==e.era) {
      era = e.era;
      rows.append(node("div",data.eras[era][0],"stamp"));
    }
    const a = anchor(at(e.id),e.title);
    const time = node("small",e.date);
    time.prepend(dot(e.kind));
    a.prepend(time);
    if (current===e) a.setAttribute("aria-current","true");
    rows.append(a);
  }
  const panel=el("case");
  panel.replaceChildren();
  if (!current) {
    panel.append(node("h2","No cases in this selection"),node("p","Clear a filter or try another passage."));
    history.replaceState(null,"",location.pathname);
    return;
  }
  history.replaceState(null,"",at(current.id));
  render(current);
  const selected=rows.querySelector("[aria-current]");
  rows.scrollTop=Math.max(0,selected.getBoundingClientRect().top-rows.getBoundingClientRect().top+rows.scrollTop-rows.clientHeight/3);
  if(move) {
    panel.focus({preventScroll:true});
    if(small.matches || panel.getBoundingClientRect().top < 0) panel.scrollIntoView({block:"start"});
  }
}
function list(target,label,records,explain) {
  const d = node("details",null,"links");
  d.append(node("summary",label),node("p",explain),...records);
  target.append(d);
}
function citation(url) {
  const parts=url.pathname.split("/").filter(Boolean);
  if (url.hostname==="bible.usccb.org" && parts[0]==="bible" && parts.length>=3) {
    const name=parts[1].replace(/^(\d)/,"$1 ").replace(/[a-z]/,c=>c.toUpperCase());
    return name+" "+parts[2]+" · USCCB";
  }
  const domain=url.hostname.replace(/^www\./,"");
  const title=(parts.at(-1)||"").replace(/\.(html?|pdf)$/i,"").replace(/[-_]/g," ");
  return title && title.length<50 ? domain+" · "+title : domain;
}
function readings(box,e) {
  const entries=Object.entries(e.readings);
  if (!entries.length) return;
  const items=[];
  const label=entries.some(([,r])=>r.conflicts.length)?" · conflict to review":"";
  for(const [ref,r] of entries) {
    items.push(node("strong",ref+" · "+(r.scope==="whole"?"one window":r.windows+" separate sections")));
    items.push(node("p",r.words+" word tokens · "+r.sentences+" sentences · "+r.skipped+" skipped items · "+r.queries+" solver checks"));
    if(r.gaps.length)items.push(node("p","No word rows for "+r.gaps.join(", ")+" in this edition."));
    if(r.conflicts.length)items.push(node("p","Grammar conflict at "+r.conflicts.join(" / ")+". Set aside the inferences from this passage."));
    if(r.scope==="sections")items.push(node("p","The full window timed out. Inferences across sections remain untested."));
  }
  items.push(anchor("../docs/research/history/speakers.md","How to read these results ↗"));
  if(["gospel-baptism","gospel-transfiguration","church-mountain"].includes(e.id))
    items.push(anchor("../docs/research/history/mountain.md","Who speaks on the mountain? ↗"));
  list(box,"TextLogic · "+entries.length+(entries.length===1?" reading":" readings")+label,
    items,"The grammar tests one representation of the passage. A consistent reading leaves interpretation and historicity open.");
}
function render(e) {
  const box = el("case"), where=data.eras[e.era][0], i=shown.indexOf(e);
  document.title=e.title+" · One history";
  const meta=node("div",kinds[e.kind][0]+"  /  "+where,"meta");
  meta.prepend(dot(e.kind));
  const tags=node("div",null,"tags");
  tags.append(node("span",e.date),...e.refs.map(r=>node("span",r)));
  box.append(meta,node("h2",e.title),tags,node("p",e.claim,"claim"));
  const grid=node("div",null,"pair");
  for(const [name,key] of [["Historical record","history"],["Physical evidence","science"],["Test or comparison","test"],["Open question","gap"]]) {
    const n=node("div",null,key==="gap"?"note gap":"note");
    n.append(node("div",name,"kicker"),node("p",e[key]));
    grid.append(n);
  }
  box.append(grid);
  const sources=node("div",null,"sources");
  for(const [idx,href] of e.links.entries()){
    const url=new URL(href);
    if(!["https:","http:"].includes(url.protocol)) continue;
    const a=anchor(url.href,(idx+1)+". "+citation(url)+" ↗");
    a.title=url.href;a.target="_blank";a.rel="noopener noreferrer";
    sources.append(a);
  }
  box.append(node("div","Sources","kicker"),sources);
  if(e.related.length){
    const related=node("div",null,"sources");
    for(const [id,why] of e.related)related.append(anchor(at(id),why+" · "+lookup.get(id).title));
    box.append(node("div","Compare cases","kicker"),related);
  }
  const bindings=[];
  for(const [ref,ids] of Object.entries(e.matches)) {
    bindings.push(node("strong",ref));
    if (!ids.length) bindings.push(node("p","No overlapping primary Scripture record."));
    else bindings.push(...ids.map(id=>rec(id,(e.contains[ref].includes(id)?"Full":"Partial")+" · "+id+" · "+data.titles[id])));
  }
  bindings.push(...e.anchors.map(id=>rec(id)));
  if(bindings.length)list(box,"Texts and witnesses · "+new Set([...Object.values(e.matches).flat(),...e.anchors]).size,
    bindings,"Full or partial coverage refers to the cited range. A linked record may address a different question.");
  readings(box,e);
  if (e.dossiers.length || e.results.length) list(box,"Language dossiers · "+e.dossiers.length+"   /   Bound conclusions · "+e.results.length,
    [...e.dossiers,...e.results].map(id=>rec(id)), "These records use a linked source. Check the role of the source before drawing an inference about this event.");
  list(box,"Research methods to try",e.methods.map(id=>rec(id)),"Suggested methods only. A proof about evidence does not establish that an event occurred.");
  const buttons=node("div",null,"buttons"), directions=node("span");
  if (i>0) directions.append(anchor(at(shown[i-1].id),"← Previous"));
  if(i<shown.length-1)directions.append(anchor(at(shown[i+1].id),"Next →"));
  buttons.append(directions,rec("event:"+e.id,"View connections ↗"),anchor("#browse","All cases ↑"));
  buttons.lastChild.className="mobile";
  box.append(buttons);
}
function route() {
  const id=location.hash.slice(1);
  if(id==="browse"){el("browse").scrollIntoView();return}
  if(id==="register"){el("register").open=true;el("register").scrollIntoView();return}
  if(lookup.has(id)) filter(id,true);
}
async function init(){
  const r=await fetch("../build/research/history.json",{cache:"no-cache"});
  if(!r.ok)throw Error(r.status);
  data=await r.json();
  lookup=new Map(data.cases.map(e=>[e.id,e]));
  searchIndex=new Map(data.cases.map(e=>[e.id,normalize([e.id,e.title,e.date,e.claim,e.history,e.science,e.test,e.gap,
    ...e.refs,...e.links,...e.anchors,...e.methods,...e.dossiers,...e.results,...Object.values(e.matches).flat(),...data.eras[e.era]].join(" "))]));
  el("metrics").replaceChildren();
  makeAxis();
  makeTable();
  const s=data.stats;
  el("summary").textContent=s.touched+" of "+s.scriptures+" primary Scripture records overlap cases. Of "+s.refs+
    " citations, "+s.contained+" have a full match, "+(s.refs-s.unlinked-s.contained)+" have only partial matches and "+s.unlinked+
    " have no primary match. "+s.reviewed+" cases lead to a language dossier and "+s.bound+
    " to a conclusion through a source. These counts describe library coverage. They cannot establish historicity.";
  for(const key of keys)el(key).addEventListener(key==="find"?"input":"change",()=>filter());
  el("reset").addEventListener("click",()=>{reset();filter();});
  el("save").addEventListener("click",()=>{
    const blob=new Blob([JSON.stringify({filters:Object.fromEntries(keys.map(k=>[k,el(k).value])),cases:shown},null,2)],{type:"application/json"});
    const url=URL.createObjectURL(blob),a=anchor(url,"Save");
    a.download="history-selection.json";a.click();setTimeout(()=>URL.revokeObjectURL(url),1000);
  });
  window.addEventListener("hashchange",route);
  document.addEventListener("click",event=>{
    const a=event.target.closest("a");
    if(a && a.getAttribute("href")===location.hash && !event.ctrlKey && !event.metaKey){
      event.preventDefault();
      route();
    }
  });
  const id=location.hash.slice(1);
  filter(id);
  if(id==="register") {history.replaceState(null,"","#register");route();}
  else if(small.matches && lookup.has(id)) el("case").scrollIntoView();
}
init().catch(error=>{
  el("metrics").textContent="The register did not load. Start the library server and open this map through localhost.";
  console.error(error);
});
