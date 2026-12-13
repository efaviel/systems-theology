"""Check owned Lean imports and source hygiene before compiling the library."""

from collections import Counter
import pathlib
import re
import sys

lean_dir = pathlib.Path(__file__).resolve().parents[2] / "formal/ddf-lean"
targets = sorted(lean_dir.glob("*.lean")) + sorted((lean_dir / "DDF").rglob("*.lean"))
if not (lean_dir / "DDF/Audit.lean").is_file():
    sys.exit("Missing DDF.Audit in the Lean source directory.")


def strip_comments_and_strings(src: str) -> str:
    out = []
    i = 0
    n = len(src)
    block_depth = 0
    while i < n:
        if block_depth > 0:
            if src[i:i+2] == "/-":
                block_depth += 1
                i += 2
            elif src[i:i+2] == "-/":
                block_depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        elif src[i:i+2] == "/-":
            block_depth = 1
            i += 2
        elif src[i:i+2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i] == '"':
            i += 1
            while i < n:
                if src[i] == '\\':
                    i += 2
                elif src[i] == '"':
                    i += 1
                    break
                else:
                    if src[i] == "\n":
                        out.append("\n")
                    i += 1
            out.append('""')
        else:
            out.append(src[i])
            i += 1
    return "".join(out)

# References to a published chapter are legitimate citations. A file dependency
# on a manuscript would prevent the model from compiling independently.
manuscript_path = re.compile(
    r'(?i)(?:[/\\]books[/\\]|["\x27]books[/\\]|\.tex["\x27]|\\(?:input|include)\s*\{)'
)

bad_tokens = []
bad_emdash = []
bad_leak = []
bad_plausible_tactic = []

imports_text = {}
for path in targets:
    rel = path.relative_to(lean_dir).as_posix()
    raw = path.read_text(encoding="utf-8")
    if "\u2014" in raw or "&mdash;" in raw or "---" in raw:
        bad_emdash.append(rel)
    if match := manuscript_path.search(re.sub(r"https?://[^\s\x22]+", "", raw)):
        bad_leak.append(f"{rel}: matched {match.group(0)!r}")
    cleaned = strip_comments_and_strings(raw)
    imports_text[path] = cleaned
    for lineno, line in enumerate(cleaned.splitlines(), 1):
        if re.search(r'\b(sorry|admit)\b', line) or re.match(r'^\s*(?:private\s+|protected\s+)?axiom\b', line):
            bad_tokens.append(f"{rel}:{lineno}: {line.strip()}")
        if rel != "StressMain.lean" and re.search(r'\bplausible\b', line):
            bad_plausible_tactic.append(f"{rel}:{lineno}: {line.strip()}")

errors = []
if bad_tokens:
    errors.append("Forbidden sorry, admit, or global axiom declaration found:\n  " + "\n  ".join(bad_tokens[:20]))
if bad_emdash:
    errors.append("Forbidden em dash or triple hyphen found in:\n  " + "\n  ".join(bad_emdash[:20]))
if bad_leak:
    errors.append("Possible manuscript paths in the Lean project:\n  " + "\n  ".join(bad_leak[:20]))
if bad_plausible_tactic:
    errors.append("Disallowed plausible tactic outside StressMain.lean:\n  " + "\n  ".join(bad_plausible_tactic[:20]))

# Check zero orphan DDF modules (all DDF/*.lean and DDF/**/*.lean reachable from DDF.Audit)
def file_to_mod(p: pathlib.Path) -> str:
    rel = p.relative_to(lean_dir).with_suffix("")
    return ".".join(rel.parts)

owned_mods = {
    file_to_mod(p): p
    for p in targets
    if p.parent != lean_dir or p.name == "DDF.lean"
}
def extract_lean_imports(cleaned_text: str):
    """Extract imported Lean module names, normalizing French guillemets (`«DDF»`)
    and optional `public` / `private` / `meta` modifiers so quoted module paths
    cannot bypass the orphan or Stage 1 Philology isolation gates."""
    mods = []
    for m in re.finditer(r'(?m)^\s*(?:(?:public|private|meta)\s+)*import\s+([^\r\n;]+)', cleaned_text):
        tok = m.group(1).strip().split()[0]
        tok = tok.replace("«", "").replace("»", "")
        if tok:
            mods.append(tok)
    return mods

# Regression self-check for guillemet-quoted Lean import syntax
assert extract_lean_imports("import «DDF».Reality.InverseDivinitySolver\n") == [
    "DDF.Reality.InverseDivinitySolver"
], "Guillemet import extraction regression failed"

imports_map = {}
for mod, path in owned_mods.items():
    cleaned = imports_text[path]
    imps = extract_lean_imports(cleaned)
    imports_map[mod] = [im for im in imps if im in owned_mods]

reachable = set()
stack = ["DDF.Audit"]
while stack:
    cur = stack.pop()
    if cur in reachable or cur not in owned_mods:
        continue
    reachable.add(cur)
    stack.extend(imports_map.get(cur, []))

orphans = sorted(set(owned_mods.keys()) - reachable)
if orphans:
    errors.append("Orphan Lean modules not covered by DDF.Audit:\n  " + "\n  ".join(orphans))

# Import reachability and an exact inventory answer different questions. A new
# module can be reachable from DDF and still be absent from the audit list.
audit_path = owned_mods["DDF.Audit"]
audit_source = imports_text[audit_path]
chunk = audit_source.partition("private def expectedOwnedModulesBaseChunks")[2]
chunk = chunk.partition("def expectedOwnedModules (")[0]
listed = Counter(re.findall(r"`(DDF(?:\.[\w']+)*)", chunk))
expected = set(owned_mods) - {"DDF.Audit"}
for mod in sorted(expected - listed.keys()):
    errors.append(f"Missing from DDF.Audit.expectedOwnedModulesBaseChunks: {mod}")
for mod in sorted(listed.keys() - expected):
    errors.append(f"Obsolete DDF.Audit module: {mod}")
for mod, count in sorted(listed.items()):
    if count > 1:
        errors.append(f"Repeated DDF.Audit module: {mod} ({count} entries)")

# Compare the imported module count before Audit adds itself at runtime.
layers = audit_path.read_text(encoding="utf-8").partition("def expectedLayerCounts (")[2]
layers = layers.partition("def expectedTotalModules (")[0]
counts = re.findall(r'\("([A-Za-z]+)",\s*(\d+)\)', layers)
if sum(int(count) for _, count in counts) != len(expected):
    errors.append(f"DDF.Audit.expectedLayerCounts must cover {len(expected)} imported modules.")

# Stage 1 Philology DAG import isolation gate:
# No `DDF.Kernel.Philology*` module may directly or transitively import any
# DDF module outside `DDF.Sources.*` or `DDF.Kernel.Philology*` (ensuring
# Stage 1 original-language dossiers stay strictly isolated from Hinges,
# Rivals, Theology, Reality, and InverseDivinitySolver).
bad_phil_imports = []
for mod in sorted(owned_mods.keys()):
    if mod.startswith("DDF.Kernel.Philology"):
        seen = set()
        stk = list(imports_map.get(mod, []))
        while stk:
            dep = stk.pop()
            if dep in seen:
                continue
            seen.add(dep)
            if not (dep.startswith("DDF.Sources") or dep.startswith("DDF.Kernel.Philology")):
                bad_phil_imports.append(f"{mod} -> {dep}")
            stk.extend(imports_map.get(dep, []))
if bad_phil_imports:
    errors.append("Stage 1 Philology import isolation violated:\n  " + "\n  ".join(bad_phil_imports[:20]))

if errors:
    print("Lean verification static gate FAILED:", file=sys.stderr)
    for err in errors:
        print(err, file=sys.stderr)
    sys.exit(1)

print(f"Checked {len(targets)} Lean source files. DDF.Audit covers all {len(owned_mods)} library modules.")
