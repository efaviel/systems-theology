"use strict";
const byId = id => document.getElementById(id);
const node = (tag,text) => {
  const e=document.createElement(tag);
  e.textContent=text;
  return e;
};
const guide="../docs/research/";
const ddf="../formal/ddf-lean/DDF/";
const routes={
  carrier:["Carrier","Where does a record exist?","Replace the slate while retaining its mark. The object changes. What a reader can recover may stay exactly the same.","Physical records",guide+"physics/record-dynamics.md","Four readers",guide+"physics/four-readers.md"],
  data:["Data","What survives a copy?","A duplicate can preserve a mark if a slate breaks. When both are intact the second adds no distinction between possible requests.","Information and coding",ddf+"Foundations/InformationAndCoding.lean","Joint evidence",guide+"theology/joint-evidence.md"],
  meaning:["Meaning","What does the mark refer to?","The same mark can request opposite trails under different keys. Both the decoding convention and a reason to trust the sender are premises.","Reference and truth",ddf+"MindAndLanguage/SemanticsReferenceAndTruth.lean","A real attribution error",guide+"history/speakers.md"],
  knowledge:["Knowledge","Which alternatives can the source distinguish?","Two situations in the same group can leave exactly the same source state. A true answer in one case might still leave its rival open.","Information at the source",guide+"theology/divine-knowledge.md#from-carriers-to-information","Knowledge in Lean",ddf+"FrontierDiscovery/EpistemicLogicCommonKnowledgeAumannAgreement.lean"],
  action:["Intelligence","Can a single plan serve the need?","Ask what the giver can do with the distinctions available before acting. A map showing both trails works even if the giver never learns which one Ada wants.","Recognition and action",guide+"theology/divine-knowledge.md#from-information-to-action","Test the attributes","./aseity.html"],
  love:["Love","Whose good gives a reason to act?","Compare permission to give with and without Ada’s benefit. Even a response that fits her perfectly can serve a separate end.","Fullness and gift",guide+"theology/fullness-and-gift.md","Four candidate motives",guide+"theology/divine-knowledge.md#from-action-to-reasons"],
  identity:["Identity","Who bears the record or the good?","Replace Ada with Ben while preserving the number of beneficiaries. Compare a rule concerned with someone’s good to one that names Ada. Equal memory records also leave a question of ownership.","Memory and identity",ddf+"MindAndLanguage/MemoryNarrativeAndSelfContinuity.lean","The broader argument",guide+"theology/aseity-connections.md"],
  source:["Aseity","What explains the difference between two worlds?","A source might sustain every carrier while the key varies along an infinite chain. Test the equation on the places where the two histories differ.","Test the equation","./aseity.html","Cross-world identity",guide+"theology/aseity-transport.md"]
};
function route() {
  const id=Object.hasOwn(routes,location.hash.slice(1))?location.hash.slice(1):"carrier";
  const [,title,body,...links]=routes[id];
  const target=byId("topic"),menu=node("div","");
  target.replaceChildren(node("h2",title),node("p",body),menu);
  for (let i=0;i<links.length;i+=2) {
    const a=node("a",links[i]+" ↗");
    a.href=links[i+1];menu.append(a);
  }
  for(const a of byId("route").children)
    if(a.hash==="#"+id)a.setAttribute("aria-current","page");else a.removeAttribute("aria-current");
}
const checked=id=>byId(id).checked;
function compare() {
  const echo=byId("chain").value==="echo";
  const share=byId("menu").value==="both";
  const active=["slate","key","copy","plain"].map(checked);
  const groups=new Map(),body=byId("worlds");
  body.replaceChildren();
  for (let i=0;i<4;i++) {
    const trail=i>>1, key=i%2, encoded=trail^key;
    const values=[encoded,key,encoded,trail];
    const masked=values.map((v,j)=>!active[j]?"·":j===1&&echo?v+"*":v);
    const seen=masked.map((v,j)=>j===1&&echo?"·":v).join("");
    if(!groups.has(seen))groups.set(seen,{label:String.fromCharCode(65+groups.size),north:[],south:[]});
    const g=groups.get(seen);
    g[trail?"south":"north"].push(i+1);
    const row=body.insertRow();
    for(const n of [i+1,trail?"South":"North",...masked,g.label])row.append(node("td",n));
  }
  const mixed=[...groups.values()].find(g=>g.north.length&&g.south.length);
  const serves=share||!mixed, reason=checked("grant")&&checked("veto");
  const steps=byId("steps");
  steps.replaceChildren();
  for (const [test,yes,no,ok] of [
    ["Recognition","Trail identified","Trails can coincide",!mixed],
    ["Action","Plan available","No common map",serves],
    ["Reason","Benefit decisive","Motive open",reason]]) {
    const card=node("div","");
    card.className=ok?"forced":"rival";
    card.append(node("b",test),node("span",ok?yes:no));
    steps.append(card);
  }
  const win=serves&&reason;
  byId("result").textContent=win?"A plan passes both tests":!serves&&!reason?"Two questions remain":serves?"The plan works. Why grant it?":"The giver needs a better distinction";
  const lines=[];
  if(mixed) {
    lines.push("Cases "+mixed.north[0]+" and "+mixed.south[0]+" can look identical to the source.");
    lines.push(share?"The combined map helps in both, even without identifying the trail.":"They require different maps. A plain request or a two-trail map would resolve this.");
  } else lines.push("Every group identifies a single trail. A plan can select the right map for each group.");
  if(!checked("grant"))lines.push("The record still allows a rule requiring an advantage to the giver.");
  if(!checked("veto"))lines.push("The record still allows giving even when nobody benefits.");
  if(reason)lines.push("The grant and refusal together make Ada’s good decisive for this proposal under the stated rules.");
  byId("why").textContent=lines.join(" ");
  byId("notes").textContent="0 on the plain request means north, 1 means south. Key 1 reverses the mark. A dot hides a record."+
    (echo&&active[1]?" * The key can vary without any change at the source.":"")+
    " Groups show which cases can share one source state.";
  byId("result").dataset.pass=String(win);
}
for(const [i,[id,[label]]] of Object.entries(routes).entries()) {
  const a=node("a",label);
  a.href="#"+id;
  a.prepend(node("small",String(i+1).padStart(2,"0")));
  byId("route").append(a);
}
window.addEventListener("hashchange",route);
for(const e of document.querySelectorAll("input,select"))e.addEventListener("change",compare);
byId("start").addEventListener("click",()=>{
  for(const e of document.querySelectorAll("input"))e.checked=e.defaultChecked;
  for(const e of document.querySelectorAll("select"))e.selectedIndex=0;
  compare();
});
route();compare();
