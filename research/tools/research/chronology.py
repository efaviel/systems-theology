"""Build the history map from reviewed case files and the local source registry."""
from __future__ import annotations

import csv
import json
import re
from collections import Counter, defaultdict
from pathlib import Path
from urllib.parse import urlsplit

ROOT = Path(__file__).resolve().parents[2]
DIR = ROOT / "docs/research/history"
FILES = ("nature", "old-testament", "continuity", "gospels", "early-church", "mysteries")
OUT = ROOT / "build/research"
# Each position is a reading route. Narrative sequences overlap dated history.
ERAS = {
    "cosmos": ("Early universe", "Cosmic time"),
    "earth": ("Sun and Earth", "Deep time"),
    "life": ("Life on Earth", "Deep time"),
    "humanity": ("Human origins and early societies", "Archaeology"),
    "primeval": ("Creation to Babel", "Genesis narrative"),
    "patriarchs": ("The patriarchs", "Ancestral narratives"),
    "exodus": ("Exodus and wilderness", "Torah narrative"),
    "settlement": ("Settlement and judges", "Biblical sequence"),
    "kingdoms": ("Kingdoms and prophets", "Iron Age"),
    "exile": ("Exile and return", "Babylon and Persia"),
    "second-temple": ("Later Second Temple period", "Hellenistic and Roman worlds"),
    "gospels": ("Jesus and the disciples", "Gospel narratives"),
    "passion": ("Passion and resurrection", "Gospel narratives"),
    "apostles": ("Apostolic communities", "First century"),
    "antiquity": ("Antiquity and the early Church", "Through c. 600 CE"),
    "medieval": ("Medieval worlds", "c. 600 to 1450"),
    "early-modern": ("Print and experiment", "c. 1450 to 1800"),
    "modern": ("Industrial age and archives", "1800 to 1999"),
    "present": ("Current investigations", "2000 to 2026"),
}
KIND = {"physical", "event", "miracle", "vision", "text", "puzzle"}
FIELDS = set("id era title date kind refs claim history science test gap links".split())
# These are thematic suggestions, kept separate from exact registry connections.
METHODS = {
    "miracle": ["K.HIS.019", "K.HNG.015", "K.HNG.041"],
    "vision": ["K.HIS.016", "K.HIS.023"],
    "event": ["K.HIS.001", "K.HIS.016"],
    "text": ["K.HIS.023", "K.HIS.024"],
    "physical": ["K.HIS.001", "K.HIS.019"],
    "puzzle": ["K.HIS.001", "K.HIS.019"],
}
# The link points to a local witness or method, never to independent confirmation.
ANCHORS = {
    "record-isaiah": ["SRC.HIS.DSS.1QISAA"],
    "record-qumran": ["SRC.HIS.DSS.1QISAA"],
    "record-maccabees": ["SRC.HISX.2MACC.7"],
    "record-cmb": ["SRC.EMP.PLANCK.2018"],
    "nature-hot-universe": ["SRC.EMP.PLANCK.2018"],
    "nature-recombination": ["SRC.EMP.PLANCK.2018", "SRC.EMPM.ACT_DR6.COSMOLOGY.2025"],
    "nature-burgess-shale": ["SRC.EMP.CAMBRIAN.2018"],
    "ot-moab-mesha": ["SRC.HISC.MESHA.STELE"],
    "ot-cyrus-return": ["SRC.HISC.CYRUS.CYLINDER"],
    "gospel-pilate": ["SRC.HIS.PILATE.STONE"],
    "gospel-cross": ["SRC.HIS.TACITUS.ANN.15.44", "SRC.HIS.JOSEPHUS.ANT.18.63"],
    "church-james-jerusalem": ["SRC.HIS.JOSEPHUS.ANT.20.200"],
    "church-rome-fire": ["SRC.HIS.TACITUS.ANN.15.44"],
    "church-pliny": ["SRC.HIS.PLINY.EP.10.96"],
    "church-ignatius": ["SRC.HIS.IGNATIUS.SMYRN", "SRC.HIS.IGNATIUS.EPH"],
    "church-justin-worship": ["SRC.HIS.JUSTIN.1APOL"],
    "church-nicaea": ["SRC.HIS.NICAEA.325"],
    "church-chalcedon": ["SRC.HIS.CHALCEDON.451"],
    "church-polycarp": ["SRC.HISC.MARTYRIUM.POLYCARPI"],
}
PAIRS = [
    ("nature-hot-universe", "ot-creation-week", "Cosmic evolution and the meaning of creation"),
    ("nature-early-galaxy", "record-webb", "A source and its modern observation"),
    ("nature-jebel-irhoud", "record-neanderthal", "Fossils, ancestry and inherited segments"),
    ("nature-uruk-tablets", "nature-nile-labels", "Writing and administrative memory"),
    ("ot-creation-week", "gospel-word", "Creation language across texts"),
    ("ot-burning-bush", "record-torah", "Presence and translation"),
    ("ot-manna", "gospel-bread-life", "Bread and interpretive reuse"),
    ("ot-elisha-loaves", "gospel-five-thousand", "Narrative echoes in feeding accounts"),
    ("ot-zarephath-child", "gospel-nain", "Restoration and narrative dependence"),
    ("ot-naaman", "gospel-ten", "Outsiders, restoration and recognition"),
    ("ot-sinai", "church-pentecost", "Assembly, sound and reception"),
    ("ot-babel", "church-pentecost", "Language and mutual understanding"),
    ("ot-cyrus-return", "record-elephantine", "Imperial authority and local worship"),
    ("ot-servant", "record-isaiah", "Poem and surviving manuscript"),
    ("record-maccabees", "church-corinth-witnesses", "Restoration, bodies and identity"),
    ("gospel-pilate", "gospel-cross", "Officeholder and reported decision"),
    ("gospel-cross", "church-rome-fire", "Two events in one retrospective source"),
    ("gospel-empty-tomb", "church-corinth-witnesses", "Location claims and appearance reports"),
    ("gospel-resurrection", "gospel-mark-ending", "Event and textual transmission"),
    ("gospel-baptism", "church-nicaea", "Text and later doctrinal formulation"),
    ("gospel-lazarus", "church-tabitha", "Narrative parallels and possible dependence"),
    ("gospel-storm", "church-shipwreck", "Storm reports and proposed causes"),
    ("church-pentecost", "record-azusa", "Scriptural precedent and later testimony"),
    ("church-hippo", "record-lourdes", "Reporting and selection across centuries"),
    ("church-irenaeus-gospels", "record-sinaiticus", "Literary and physical evidence of collections"),
    ("puzzle-cascadia", "ot-sea-crossing", "What water models can recover"),
    ("puzzle-drowned-coasts", "ot-flood", "Geography and memory"),
    ("puzzle-blue-sun", "record-fatima", "Observer position and optics"),
    ("puzzle-guest-star", "record-crab", "Two dates for two different remnants"),
    ("puzzle-en-gedi", "record-scroll", "Reading a rolled manuscript"),
    ("puzzle-samalas", "record-tambora", "Attributing atmospheric traces"),
    ("puzzle-assyrian-sky", "puzzle-newfoundland-rings", "Cosmic markers in wood"),
    ("puzzle-cascadia", "record-lisbon", "Coastal records and wave inversion"),
    ("puzzle-babylon-jupiter", "record-galileo", "Positions, rates and orbiting bodies"),
    ("puzzle-leavitt", "record-webb", "Inferring distances from light"),
    ("record-isaiah", "record-qumran", "Manuscript and recovery"),
    ("record-qumran", "record-radiocarbon", "What does a sample date?"),
    ("record-crab", "record-halley", "Sky reports and later reconstruction"),
    ("record-sinai", "record-scroll", "Recovering inaccessible text"),
    ("record-cmb", "nature-hot-universe", "Emission and observation"),
    ("record-webb", "nature-hot-universe", "Light travel and model dependence"),
    ("record-azusa", "record-fatima", "Reprints and witness independence"),
    ("record-lourdes", "record-discernment", "Report and ruling"),
    ("record-eclipse", "record-ligo", "Testing gravity with different messengers"),
    ("record-lisbon", "record-tambora", "Regional effects and remote sources"),
    ("ot-jubilee", "ot-micah-fields", "A rule about land and a dispute over its loss"),
    ("ot-census", "church-alarm", "How many agents or messages does the wording imply?"),
    ("ot-wisdom", "gospel-word", "Wisdom and the Logos before creation"),
    ("ot-job-storm", "nature-hot-universe", "Observation, power and presence at the beginning"),
    ("ot-time-chance", "ot-habakkuk", "Success, expectation and the limits of control"),
    ("ot-song-spring", "puzzle-inuit-ice", "Interpreting seasonal knowledge in place"),
    ("ot-nineveh-lament", "ot-jonah", "Two perspectives on the fate of the same city"),
    ("ot-zephaniah", "ot-habakkuk", "What could apparent inactivity mean?"),
    ("ot-city-voice", "ot-jerusalem-burns", "Displacement in poetry and narrative"),
    ("ot-edom", "ot-city-voice", "Who is present when a city falls?"),
    ("ot-joel", "church-pentecost", "A promise and an explicit appeal to it"),
    ("ot-altar", "church-common-table", "What counts as a costly gift?"),
    ("church-creation-groans", "church-new-jerusalem", "Continuity between creation and renewal"),
    ("church-colossae", "gospel-word", "Origin and continuing dependence"),
    ("church-household", "church-antioch", "Belonging and shared meals"),
    ("church-onesimus", "church-refusal", "An appeal to a host and an absent reply"),
    ("church-alarm", "church-witness-rule", "Counting observers or transmission channels"),
    ("church-already", "church-corinth-witnesses", "Which resurrection and when?"),
    ("church-crete", "church-ignatius", "Authority prescribed and authority reported"),
    ("church-seen", "ot-creation-week", "Creation and the source of the visible"),
    ("church-noah", "ot-flood", "What a later use of a flood account can tell us"),
    ("church-mountain", "gospel-transfiguration", "Reported sight, sound and identity"),
    ("church-enoch", "ot-enoch", "A brief account and an expanded tradition"),
    ("church-test-spirits", "church-corinth-gifts", "Testing claims of inspiration"),
    ("church-visitor", "church-refusal", "When is hospitality expected or refused?"),
    ("puzzle-budj-bim", "puzzle-angkor", "Reconstructing the successive uses of channels"),
    ("puzzle-nile-harbours", "ot-moses-nile", "Reconstructing former river courses"),
    ("puzzle-indus-signs", "puzzle-rongorongo", "What follows from an undeciphered inscription?"),
    ("puzzle-nok-pots", "ot-manna", "What could a food residue establish?"),
    ("puzzle-mesoamerican-calendar", "ot-shadow", "Horizon measurements and solar time"),
    ("puzzle-persepolis-seals", "record-elephantine", "Whose authority does an artifact represent?"),
    ("puzzle-antikythera", "puzzle-babylon-jupiter", "Reconstructing an astronomical calculation"),
    ("puzzle-nazca-paths", "puzzle-angkor", "What remote imaging reveals beyond a ground survey"),
    ("puzzle-maya-rain", "ot-habakkuk", "Shared exposure and different outcomes"),
    ("puzzle-xingu-soils", "puzzle-martu", "Evidence of deliberate landscape management"),
    ("puzzle-swahili-coast", "puzzle-aotearoa", "Settlement, mobility and family histories"),
    ("puzzle-great-zimbabwe", "ot-hezekiah-tunnel", "Testing proposed water infrastructure"),
    ("puzzle-santa-khipus", "ot-census", "What a count preserves about the people counted"),
    ("puzzle-timbuktu", "puzzle-guest-star", "Local observation and transmitted knowledge"),
    ("puzzle-africatown", "church-shipwreck", "What would identify a particular ship?"),
]
SINGLE = {"Jude", "Obadiah", "Philemon", "2 John", "3 John"}
BOOK = re.compile(r"^((?:[1-4] )?[A-Za-z ]+?)\s+(\d.*)$")
SPAN = re.compile(r"(\d+)(?::(\d+))?[a-c]?(?:-(\d+)(?::(\d+))?[a-c]?)?$")


def spans(ref, book=None):
    """Inclusive verse coordinates. Ignore editorial comparisons in a registry label."""
    main = ref.split(" (")[0].strip().replace("–", "-")
    chapter = None
    for part in re.split(r",\s*|;\s*| and ", main):
        m = BOOK.fullmatch(part)
        if m:
            book, part = m.groups()
            chapter = None
        match = SPAN.fullmatch(part)
        if not book or not match:
            raise ValueError("Unrecognized reference " + ref)
        book = {"Psalms": "Psalm", "Acts of the Apostles": "Acts",
                "Song of Solomon": "Song of Songs"}.get(book, book)
        a, b, c, d = [int(i) if i else None for i in match.groups()]
        if b is None and (book in SINGLE or chapter is not None):
            a, b = chapter or 1, a
        start = a, b or 0
        end = (c, d) if d is not None else ((a, c or b) if b else (c or a, 999))
        if start > end or 0 in (a, b, c, d):
            raise ValueError("Reversed reference " + ref)
        yield book, start, end
        chapter = end[0] if b else None


def read_cases():
    seen = set()
    rows = []
    for name in FILES:
        cases = json.loads((DIR / (name + ".json")).read_text(encoding="utf-8-sig"))
        if not cases:
            raise ValueError("Empty timeline file " + name)
        for e in cases:
            if set(e) != FIELDS or e["era"] not in ERAS or e["kind"] not in KIND:
                raise ValueError(f"Check fields, era or kind in {name}: {e.get('id')}")
            if e["id"] in seen or not re.fullmatch("[a-z][a-z0-9-]*", e["id"]):
                raise ValueError("Duplicate or invalid case " + e["id"])
            seen.add(e["id"])
            if not all(isinstance(e[k], str) and e[k].strip() for k in FIELDS - {"refs", "links"}):
                raise ValueError("Empty research field " + e["id"])
            if not isinstance(e["refs"], list) or not isinstance(e["links"], list) or not e["links"]:
                raise ValueError("Missing sources " + e["id"])
            if len(set(e["refs"])) != len(e["refs"]):
                raise ValueError("Duplicate case reference " + e["id"])
            for u in e["links"]:
                url = urlsplit(u)
                if url.scheme not in ("https", "http") or not url.hostname or url.username:
                    raise ValueError(f"Invalid URL in {e['id']} {u}")
            rows.append({**e, "file": name})
    return sorted(rows, key=lambda x: list(ERAS).index(x["era"]))


def text_readings(cases):
    ledger, replay = (json.loads((DIR / name).read_bytes()) for name in ("verses.json", "replay.json"))
    expected = {r for e in cases for r in e["refs"] if not next(spans(r))[0].endswith("Maccabees")}
    if ledger.keys() != expected or replay.keys() != expected:
        raise ValueError("Rebuild the history citation ledger and replay for the current cases")
    for ref, r in replay.items():
        info = ledger[ref]
        if (r["scope"] not in ("whole", "sections") or not 1 <= r["windows"] <= r["queries"]
                or (r["scope"] == "whole" and r["windows"] != 1)
                or r["skipped"] < 0 or r["sentences"] < 1 or info["words"] <= 0
                or len(info["gaps"]) >= info["verses"] or (r["stronger"] and not r["conflicts"])):
            raise ValueError("Invalid reading metadata for " + ref)
    return {ref: {**ledger[ref], **r} for ref, r in replay.items()}


def make_map(kernel):
    by_book = defaultdict(list)
    records = {s["id"]: s for s in kernel["sources"]}
    canonical = set()
    for key, row in records.items():
        if row["kind"] == "Scripture":
            canonical.add(key)
            p = row["payload"]
            for book, start, end in spans(p["passage"], p["bookName"]):
                by_book[book].append((start, end, key))
    dossiers, conclusions = defaultdict(set), defaultdict(set)
    titles = {i: row["title"] for i, row in records.items()}
    for d in kernel["philology"]:
        titles[d["dossierId"]] = d["title"]
        for source in d["sourceIds"]:
            dossiers[source].add(d["dossierId"])
    for c in kernel["conclusions"]:
        titles[c["id"]] = c["title"]
        for binding in c["sourceBindings"]:
            conclusions[binding["sourceId"]].add(c["id"])
    cases = read_cases()
    readings = text_readings(cases)
    lookup = {e["id"]: e for e in cases}
    used, covered, unplaced = set(), set(), []
    references, missing, contained = Counter(), Counter(), Counter()
    for e in cases:
        hits, full, ref_books = {}, {}, {}
        books = set()
        for ref in e["refs"]:
            intervals = list(spans(ref))
            names = {book for book, _, _ in intervals}
            if len(names) != 1:
                raise ValueError("Split books into separate references in " + e["id"])
            ref_books[ref] = intervals[0][0]
            books.update(names)
            references.update(names)
            hits[ref] = sorted({key for book, a, b in intervals
                                for c, d, key in by_book[book] if c <= b and a <= d})
            # A single source must contain each cited interval intact.
            full[ref] = sorted(set.intersection(*(
                {key for c, d, key in by_book[book] if c <= a and b <= d}
                for book, a, b in intervals)))
            if full[ref]:
                contained.update(names)
            if not hits[ref]:
                unplaced.append([e["id"], ref])
                missing.update(names)
        matches = set().union(*hits.values())
        covered.update(matches)
        anchors = ANCHORS.get(e["id"], [])
        keys = matches.union(anchors)
        methods = METHODS[e["kind"]]
        if e["era"] == "cosmos":
            methods = ["K.PHY.003", "K.PHY.015", "K.PHY.027"]
        elif e["era"] == "humanity" or e["id"] == "record-neanderthal":
            methods = ["K.HIS.001", "K.BIO.007", "K.HIS.006"]
        elif e["era"] == "second-temple":
            methods = ["K.HIS.041", "K.HIS.027"]
        e.update(matches=hits, contains=full, books=sorted(books), refBooks=ref_books, anchors=anchors, related=[],
                 readings={r: readings[r] for r in hits if r in readings},
                 dossiers=sorted(set().union(*(dossiers[k] for k in keys))),
                 results=sorted(set().union(*(conclusions[k] for k in keys))),
                 methods=methods)
        for k in [*keys, *e["dossiers"], *e["results"], *e["methods"]]:
            used.add(k)
    if ANCHORS.keys() - lookup.keys():
        raise ValueError("Unmatched contextual source mapping")
    pairs = set()
    for left, right, how in PAIRS:
        pair = frozenset((left, right))
        if len(pair) < 2 or pair in pairs or not how.strip():
            raise ValueError(f"Invalid comparison {left} {right}")
        pairs.add(pair)
        lookup[left]["related"].append([right, how])
        lookup[right]["related"].append([left, how])
    counts = Counter(e["kind"] for e in cases)
    coverage = {}
    for name, entries in sorted(by_book.items()):
        ids = {key for _, _, key in entries}
        coverage[name] = dict(cases=sum(name in e["books"] for e in cases),
                              references=references[name], unmatched=missing[name], contained=contained[name],
                              records=len(ids), reached=len(ids & covered), outside=sorted(ids - covered))
    return dict(eras=ERAS, cases=cases, books=coverage, titles={k: titles[k] for k in sorted(used)},
                stats=dict(kinds=dict(counts), records=len(cases), refs=sum(len(e["refs"]) for e in cases),
                           distinctReadings=len(readings), conflicts=sum(bool(r["conflicts"]) for r in readings.values()),
                           unlinked=len(unplaced), contained=sum(contained.values()),
                           scriptures=len(canonical), touched=len(covered),
                           reviewed=sum(bool(e["dossiers"]) for e in cases),
                           bound=sum(bool(e["results"]) for e in cases)),
                unlinked=unplaced, outside={k: records[k]["title"] for k in sorted(canonical-covered)})


def add_history(lib, kernel):
    data = make_map(kernel)
    for e in data["cases"]:
        key = "event:" + e["id"]
        areas = {"HIS"}
        if e["kind"] == "physical":
            areas.add({"life": "BIO", "humanity": "BIO"}.get(e["era"], "PHY"))
        if e["era"] in ("passion", "gospels", "apostles"):
            areas.add("CHR")
        if e["kind"] in ("miracle", "vision"):
            areas.add("HNG")
        detail = "\n\n".join([e["date"], " · ".join(e["refs"]), e["claim"], e["history"],
                              e["science"], e["test"], e["gap"]])
        lib.node(key, "Event", e["title"], detail, "explorer/history.html#" + e["id"], sorted(areas))
        lib.link("guide:history", "maps", key, e["era"])
        lib.link(key, "case_file", "resource:docs/research/history/" + e["file"] + ".json")
        for ref, r in e["readings"].items():
            lib.link(key, "grammar_replay", "resource:docs/research/history/replay.json", ref)
            if r["conflicts"] or r["gaps"]:
                lib.link(key, "reading_limit", "guide:history/speakers", ref)
        for ref, hits in e["matches"].items():
            for hit in hits:
                lib.link(key, "passage_overlap", hit, ref)
        for anchor in e["anchors"]:
            lib.link(key, "witness_reference", anchor)
        for method in e["methods"]:
            lib.link(key, "suggested_method", method)
        for other, reason in e["related"]:
            lib.link(key, "compare_case", "event:" + other, reason)
    return data


def export(data):
    OUT.mkdir(exist_ok=True, parents=True)
    (OUT / "history.json").write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf8")
    with (OUT / "history.csv").open("w", encoding="utf-8-sig", newline="") as f:
        writer = csv.writer(f)
        writer.writerow("id era date kind title claim history science test gap refs links registry dossiers conclusions readings conflicts".split())
        for e in data["cases"]:
            writer.writerow([e[k] for k in "id era date kind title claim history science test gap".split()] +
                            [" | ".join(v) for v in (e["refs"], e["links"],
                             sorted(set().union(*e["matches"].values(), e["anchors"])), e["dossiers"], e["results"],
                             e["readings"], [ref for ref, r in e["readings"].items() if r["conflicts"]])])


if __name__ == "__main__":
    result = make_map(json.loads((ROOT / "kernel/conclusions.json").read_bytes()))
    export(result)
    print(json.dumps(result["stats"], indent=2))
