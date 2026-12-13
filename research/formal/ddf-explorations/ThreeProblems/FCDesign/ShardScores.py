"""Split a generated numerical module into independently checked source files.

Each shard imports exactly the earlier shards supplying its proof boundaries.
Materialize the results inside FCDesign to replay them with the parent Check.ps1 script.
The input must be an expanded ScoreProofs.py or PacketScores.py certificate.
"""

from argparse import ArgumentParser
from pathlib import Path
import re


def divide(source, name, out, budget):
    if not name.isascii() or not name.isidentifier() or budget < 4096:
        raise ValueError("Invalid module name or shard limit")
    text = source.read_text(encoding="utf-8")
    ns = "FCDesign." + name
    if text.count("namespace " + ns + "\n") != 1:
        raise ValueError("The source namespace does not match")
    first = text.index("private def c0 : Decisions")
    final = text.index("abbrev signed :=", first)
    base = text[:first].replace("private ", "")
    preamble = base[base.index("namespace " + ns):base.index("abbrev generators")]
    starts = list(re.finditer(r"^private def c(\d+) : Decisions", text[first:final], re.M))
    if any(int(match[1]) != j for j, match in enumerate(starts)):
        raise ValueError("Decisions must be indexed consecutively")
    parts = [text[first+match.start():first+starts[j+1].start() if j+1 < len(starts) else final]
             for j,match in enumerate(starts)]
    batch, batches, size = [], [], 0
    for j, part in enumerate(parts):
        if size and size + len(part) > budget:
            batches.append(batch)
            batch, size = [], 0
        batch.append(j)
        size += len(part)
    if batch:
        batches.append(batch)
    if not batches:
        raise ValueError("No proof boundaries found")
    ids = {j: k for k, group in enumerate(batches) for j in group}
    end = "\nend " + ns + "\n"
    base_name = name + "Base"
    def unit(k):
        return name + f"Part{k:04d}"
    files = {base_name: base + end}
    for k, group in enumerate(batches):
        body = "".join(parts[j] for j in group)
        refs = {int(v) for v in re.findall(r"\.boundary piece(\d+)\.full", body)}
        if any(j not in ids or ids[j] > k for j in refs):
            raise ValueError("Forward proof boundary dependency")
        deps = [unit(i) for i in sorted({ids[j] for j in refs if ids[j] != k})] or [base_name]
        imports = "".join("import FCDesign." + x + "\n" for x in deps)
        files[unit(k)] = imports + "\n" + preamble + body.replace("private ", "") + end
    files[name] = f"import FCDesign.{unit(len(batches)-1)}\n\n" + preamble + text[final:]
    out.mkdir(parents=True, exist_ok=True)
    for key, content in files.items():
        dest = out / (key + ".lean")
        if not dest.is_file() or dest.read_text(encoding="utf-8") != content:
            dest.write_text(content, encoding="utf-8")
    print(name, len(parts), "boundaries", len(batches), "shards",
          max(len(body.encode("utf-8")) for body in files.values()), "max bytes")
    return list(files)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("source", type=Path)
    parser.add_argument("--name", required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--max-bytes", default=250000, type=int)
    args = parser.parse_args()
    divide(args.source, args.name, args.out, args.max_bytes)
