"""Rebuild the portable agency experiment from edition rows and cited loci."""
import argparse
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path
import unicodedata

ROOT = Path(__file__).resolve().parents[1]


def digest(text):
    return sha256(text.encode("utf8")).hexdigest()


def write_bundle(path, doc, grammar, check):
    cat = doc["catalog"]
    cat["grammarHash"] = grammar
    h = digest(json.dumps(cat, ensure_ascii=False, separators=(",", ":"), sort_keys=True))
    for p in doc["profiles"]:
        p.update(grammarHash=grammar, catalogHash=h)
    data = json.dumps(doc, indent=2, ensure_ascii=False) + "\n"
    if check:
        if path.read_text(encoding="utf8") != data:
            raise ValueError("Stale Chapter 5 alignment, evidence or catalog")
    else:
        path.write_text(data, encoding="utf8", newline="\n")


def rahlfs():
    folder = ROOT.parents[2] / ".treebank_cache/lxx_rahlfs/LXX-main/tf/1935"

    def column(key):
        with (folder / (key + ".tf")).open(encoding="utf8") as f:
            for line in f:
                if not line.strip():
                    break
            for line in f:
                yield line.strip()
    rows = defaultdict(list)
    for i, (b, c, v, w, m) in enumerate(zip(*map(column,
            ("book", "chapter", "verse", "word", "morphology"))), 1):
        if b.startswith("Ex"):
            if int(c) > 14:
                break
            rows[c + ":" + v].append((i, w, m))
    return rows


def letters(t):
    return "".join(c for c in unicodedata.normalize("NFD", t.lower()) if c.isalpha())


def build(check=False):
    grammar = json.loads((ROOT / "out/coverage.json").read_text(encoding="utf8"))["rules_sha256"]
    cat = dict(catalogId="chapter5_agency_hardening_and_grace", witnesses=[], tags=[], licenses=[], claims=[])
    profiles, words = [], {}

    def witness(key, ref, edition, siglum, text, note, start="1", end="1"):
        site = dict(editionId=edition, witnessId=siglum, passageId=ref, startToken=str(start),
                    endToken=str(end), sourceHash=digest(text))
        status = "extant" if text else "lacuna"
        words[key] = dict(site=key, status=status, contains=[text] if text else [])
        cat["witnesses"].append(dict(id=key, anchor=site, text=text, status=status, editionRef=note))

    def claim(key, label, anchors, *routes, controls=""):
        cat["claims"].append(dict(id=key, label=label, evidence=[words[a] for a in anchors.split()],
                                 routes=[r.split() for r in routes] or [[]], controls=controls.split()))

    def option(key, site, axis, value, reason, citation, kind="discourseInterpretation", needs=""):
        same = [a for a in cat["licenses"] if (a["site"], a["choiceKey"]) == (site, axis)]
        if not same:
            cat["licenses"].append(dict(site=site, choiceKey=axis, options=[]))
        entry = same[0] if same else cat["licenses"][-1]
        entry["options"].append(value)
        cat["tags"].append(dict(id=key, action=dict(selectReading=dict(site=site, choiceKey=axis, option=value)),
                                interventionKind=kind, requires=needs.split(), conflictsWith=[],
                                justification=reason, citation=citation, revision=1))

    def profile(name, desc, selection=""):
        profiles.append(dict(id=name, description=desc, selected=selection.split()))

    ex = "4:21 7:3 7:13 7:14 7:22 8:11 8:15 8:28 9:7 9:12 9:16 9:34 9:35 10:1 10:20 10:27 11:10 13:15 14:4 14:8 14:17 14:18".split()
    def key(v):
        return v.replace(":", "_")
    targets = {"mt"+key(v): "EXO "+v for v in ex}
    targets.update(dict(paul="ROM 9:17", mercy="ROM 9:16", glory="ROM 9:23", called="ROM 9:24",
        vessels="ROM 9:22", purge="2TI 2:21", house="2TI 2:20", potter="JER 18:8",
        want="ROM 7:18", failure="ROM 7:19", cry="ROM 7:24", verdict="ROM 8:1", spirit="ROM 8:4",
        work="PHP 2:12", energy="PHP 2:13", labor="1CO 15:10", make="EZK 18:31",
        give="EZK 36:26", choose="JOS 24:15", unable="JOS 24:19",
        eyes="LUK 24:31", scripture="LUK 24:32", mind="LUK 24:45", heart="ACT 16:14",
        slave="JHN 8:34", word="JHN 8:31", truth="JHN 8:32", son="JHN 8:36", liberty="GAL 5:13",
        appeal="JHN 5:40", draw="JHN 6:44", gift="JHN 6:65", graft="ROM 11:23", prison="ROM 11:32"))
    rows, editions = defaultdict(dict), {}
    for path in sorted((ROOT/"corpus").glob("*/*.tlr")):
        with path.open(encoding="utf8") as f:
            edition = next(f).split("\t")[2]
            pending = set(targets.values())
            for line in f:
                if "\tw\t" not in line:
                    continue
                ref = line.split("ref=", 1)[1].split("!", 1)[0]
                if ref not in pending:
                    continue
                fields = line.rstrip().split("\t")
                d = dict(x.split("=", 1) for x in fields[3:] if x.startswith(("lemma=", "morph=", "id=")))
                rows[ref][d["id"]] = (d["lemma"], fields[2], d.get("morph", ""))
                editions[ref] = edition
    for a, ref in targets.items():
        ids = sorted(rows[ref])
        witness(a, ref, editions[ref], "MT" if len(ids[0]) == 12 else "MACULA-Greek",
                " ".join(rows[ref][i][0] for i in ids), "MACULA CC BY 4.0, " + ref, ids[0], ids[-1])
    lxx = rahlfs()
    sequence = []
    for v in ex:
        ref = "EXO " + v
        mt = [(i, w, m) for i, (lemma, w, m) in sorted(rows[ref].items())
              if letters(lemma) in {"חזק", "כבד", "קשה", "עמד"}]
        gr = lxx[v]
        ix = [j for j, (_, w, _) in enumerate(gr)
              if any(part in letters(w) for part in ("σκληρ", "βαρ", "κατισχ", "διετηρηθ", "ενδοξασ", "ενδοξαζ"))]
        if not mt or not ix:
            raise ValueError(v)
        span = gr[max(0, min(ix)-1):max(ix)+4]
        witness("gr"+key(v), ref, "Rahlfs-1935", "LXX", " ".join(w for _, w, _ in span),
                "Rahlfs 1935, Exodus, TF word positions, LXX-Rahlfs-1935", span[0][0], span[-1][0])
        sequence.append(dict(reference=ref, hebrew=mt, greek=[gr[i] for i in ix]))
    cat["alignment"] = sequence
    for a, edition, text, cite in [
        ("short","NA28-SBLGNT","τὸ δὲ κατεργάζεσθαι τὸ καλὸν οὔ","NA28 and SBLGNT. Compare א A B C."),
        ("long","Byzantine","τὸ δὲ κατεργάζεσθαι τὸ καλὸν οὐχ εὑρίσκω","Byzantine text. Compare D and Ψ for the expanded reading."),
        ("gap","P46","","P46, gap after Romans 6:14 through 8:14. Inventory only.")]:
        witness(a, "ROM 7:18", edition, edition, text, cite)
    witness("max", "Disputation", "PG91", "Maximus", "φυσικὸν θέλημα … γνώμη … τρόπος οὖσα χρήσεως",
            "PG 91, 292-293 and 308-313, selected expressions")
    witness("aug", "De correptione XII.33", "PL44", "Augustine", "posse non peccare … non posse peccare",
            "De correptione et gratia XII.33, selected expressions")

    def pair(vs):
        return " ".join("mt"+key(v)+" gr"+key(v) for v in vs.split())

    claim("hardening_sequence", "Announcements, states, human and divine clauses occur in one sequence",
          pair(" ".join(v for v in ex if v not in {"9:16","14:18"})))
    claim("predictions", "First person predictions precede the plague reports", pair("4:21 7:3"))
    claim("heart_state", "Heart subjects or a predicate adjective leave agency open", pair("7:13 7:14 7:22 8:15 9:7 9:35"))
    claim("pharaoh_active", "Three Hebrew causative reports include the relief scene and the servants", pair("8:11 8:28 9:34"))
    claim("divine_active", "Divine causation appears in narration and direct discourse", pair("9:12 10:1 10:20 10:27 11:10 14:4 14:8 14:17"))
    claim("passive_shift", "At MT 8:11 the Greek heart is passive. The second report retains an active subject", pair("8:11 8:28"))
    claim("retrospective", "Pharaoh resists release in the retrospective. There is no heart object in that clause", pair("13:15"))
    claim("kbd", "Heaviness and glory share a Hebrew root across distinct stems", pair("7:14 10:1 14:4 14:17 14:18"))
    claim("quotation", "Standing, preservation and raising are distinguishable verbal forms", pair("9:16")+" paul")
    claim("mercy_scope", "Divine mercy is the positive correction and making known is a positive purpose", "mercy glory called")
    claim("willing_gap", "Willing and failure to do the good occur under both endings and every voice", "want failure short long cry verdict spirit")
    claim("papyrus_gap", "P46 supplies no wording for this location", "gap")
    claim("paired_agency", "The imperative and the divine ground include both willing and working", "work energy labor")
    claim("command_promise", "A heart command and a gift promise occur in separate oracles", "make give")
    claim("choice_challenge", "An offered choice and a challenge to capability coexist", "choose unable")
    claim("openings", "Eyes, writings, mind and heart share a lemma, with changing subjects and objects", "eyes scripture mind heart")
    claim("son_frees", "The household contrast describes liberation from the dominion of sin", "word truth slave son")
    claim("response", "Unwillingness, drawing and grant have distinct grammatical forms", "appeal draw gift")
    claim("conditional_return", "A conditional regrafting precedes the mercy summary", "graft prison")
    option("Wax","mt8_11","cause","disposition","A single cue can elicit different responses from prior states.","Origen, Principles III.1.10-11")
    option("Patience","mt8_11","cause","forbearance","Prolonged forbearance permits the abuse of relief.","Chrysostom, Romans 16")
    option("Judgment","mt8_11","cause","judicial","Read the causative reports with the judgment of earlier wrongdoing.","Augustine, Grace and Free Will XXIII.45")
    option("Permission","mt8_11","cause","permission","Distinguish permission and direct production of evil.","Damascus IV.19")
    option("Layers","mt8_11","cause","literary","Compare changes in attribution before harmonizing the narrative voices.","Exodus 7-14 MT and Old Greek")
    option("Vessel","purge","relation","parallel","Use the conditional as a control on an inference from vessel vocabulary.","Damascus IV.19 on 2 Tim 2:21")
    option("Distinct","purge","relation","separate","Keep the discourse situations distinct.","Romans 9:22 and 2 Timothy 2:20-21")
    option("Echo","mt14_4","register","wordplay","Hear the change of stem as a literary reversal.","Exodus 7:14 and 14:4,17")
    option("Polysemy","mt14_4","register","lexical","Allow the lexical range without inferring intention.","Exodus 14:4,17")
    claim("prior_response","Prior response enters the explanation of hardening","mt8_11 mt9_34 vessels","Wax","Patience","Judgment",controls="heart_state")
    claim("material_response","The same external occasion can have opposed effects","mt8_11 mt9_34","Wax")
    claim("judicial","Hardening is read as a judgment","mt9_12 mt10_1","Judgment")
    claim("literary_layers","A literary comparison suspends causal harmonization","mt7_13 gr8_11 mt9_12","Layers")
    claim("vessel_revision","Personal purification constrains the analogy of manufactured vessels","house purge vessels potter","Permission Vessel","Patience Vessel")
    claim("intentional_echo","Hear an intended movement from weight to glory","mt7_14 mt14_4 mt14_17","Echo",controls="kbd")
    for a, name in [("Short","elliptic"),("Long","expanded")]:
        option(a,"want","ending",name,"Select a transmitted ending for the syntactic test.","Romans 7:18, NA28 and Byzantine text","witnessDifference")
    for a, name, cite in [("Law","underLaw","Augustine, Expositio 44-46"),("Struggle","Christian","Augustine, Contra duas I.17-22"),("Voice","rhetorical","Romans 7:7-25, speech in character")]:
        option(a,"cry","speaker",name,"Test speaker placement independently of the negative ending.",cite)
    claim("elliptic","Supply the preceding predicate after the short negative","short want","Short")
    claim("finding","An explicit first person verb of finding occurs","long","Long")
    claim("under_law","Place the speaker under law","cry failure","Law")
    claim("present_struggle","A Christian speaker describes present conflict","cry failure","Struggle")
    claim("represented_voice","A constructed voice presents the predicament","cry failure","Voice")
    claim("explicit_testimony","Read finding as explicit testimony in either Augustinian placement","long cry","Long Law","Long Struggle")
    option("Synergy","work","initiative","cooperation","Read active response and assistance together.","Chrysostom on Philippians 8")
    option("Initiation","work","initiative","prevenient","Prior operation initiates willing, then cooperates with the willing.","Augustine, Grace and Free Will XVII.33")
    option("Arc","mind","narrative","continuity","Read the repetition across volumes as a narrative sequence.","Luke 24:31,32,45 and Acts 16:14")
    option("Lexical","mind","narrative","recurrence","Keep a lexical control without inferring a narrative arc.","Mark 7:34, Acts 7:56 and 17:3")
    claim("coagency","Divine enabling and human performance can be compatible","work energy labor make give choose unable","Synergy","Initiation")
    claim("opening_arc","Treat opening at Emmaus and Lydia as a narrative connection","eyes scripture mind heart","Arc",controls="openings")
    claim("assisted_attention","Read attention as enabled personal activity","mind heart energy","Arc Synergy","Arc Initiation")
    option("Mode","son","freedom","natural","Separate natural willing from a contingent mode of use.","Maximus, Disputation PG 91, 308-313")
    option("Fixed","son","freedom","final","Compare perfected freedom as inability to sin.","Augustine, De correptione XII.33")
    claim("perfected","Freedom can be compatible with settled direction","son slave max aug","Mode","Fixed")
    claim("faculty","Apply the faculty and mode distinction","son max","Mode")
    claim("finality","Apply the late Augustinian contrast of capacities","son aug","Fixed")
    profile("Raw","Preserve observations and leave all causal, voice and reception choices open.")
    profile("OrigenWaxClay","Same sun, prior dispositions.","Wax")
    profile("ChrysostomPatience","Forbearance and cooperation.","Patience Synergy")
    profile("AugustineJudicial","Judgment, divine initiative and final freedom.","Judgment Initiation Fixed")
    profile("Damascus2Tim2","Permission tested against the vessel conditional.","Permission Vessel Synergy")
    profile("HistoricalCritical","Compare literary voices and hold intertextual intentions open.","Layers Distinct Polysemy Lexical")
    profile("DDFCurated","An explicit comparative synthesis, with speaker left open.","Wax Echo Vessel Synergy Arc Mode Short")
    profile("Maximus","Christological comparison without a speaker assignment.","Mode Synergy")
    profile("LateAugustine","Compare operation, cooperation and final stability.","Fixed Initiation Arc")
    for name, tag in [("EarlyAugustineUnderLaw","Law"),("MatureAugustineChristianStruggle","Struggle"),("ProsopopoeiaRhetorical","Voice")]:
        profile(name,"Test speaker independently.",tag)
        for ending in ("Short","Long"):
            profile(name+ending,"Joint speaker and textual assignment.",tag+" "+ending)
    write_bundle(ROOT/"overlays/chapter5_agency_hardening_and_grace.json",
                 dict(schema=1, catalog=cat, profiles=profiles), grammar, check)
    print(len(words), "anchors", len(cat["claims"]), "claims", len(profiles), "profiles")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, choices=(1, 2), default=2)
    ap.add_argument("--check", action="store_true")
    build(ap.parse_args().check)
