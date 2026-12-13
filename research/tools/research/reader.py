"""Render the local guide subset as escaped HTML. Raw Markdown remains available."""
from html import escape
from pathlib import PurePosixPath
import posixpath
import re
from urllib.parse import quote, unquote, urlsplit

# Keep TeX source intact. An escaped dollar does not end an expression.
TOKEN = re.compile(r"`([^`]+)`|\[([^\]]+)\]\(([^\s()]+)\)|\*\*([^*]+)\*\*"
                   r"|(?<![\\$])(\$(?![\s$])(?:\\.|[^\\$\n])+(?<!\s)\$(?!\$))")
TABLE_TOKEN = re.compile(TOKEN.pattern + r"|(?<!\\)\|")
ANCHOR = re.compile(r'<a id="([A-Za-z0-9_-]+)"></a>')

STYLE = """
:root { color-scheme:dark; --ink:#dce5f3; --muted:#a9b9d0; --gold:#ffda92;
  --teal:#7fe0d6; --line:#34465e; --panel:#142134 }
* { box-sizing:border-box }
body { background:#0c1522; color:var(--ink); max-width:56rem; padding:1.5rem; margin:auto;
  font:17px/1.68 system-ui,sans-serif; overflow-wrap:anywhere }
body.guide { max-width:78rem }
header { display:flex; justify-content:space-between; gap:1rem; font-size:.9rem;
  border-bottom:1px solid var(--line); padding-bottom:1rem }
a { color:var(--teal); text-underline-offset:.2em }
a:hover, summary:hover { color:var(--gold) }
:focus-visible { outline:2px solid var(--teal); outline-offset:3px }
:target { scroll-margin-top:1rem }
h1,h2,h3,h4,h5,h6 { font-family:Georgia,serif; font-weight:500; line-height:1.25;
  color:var(--gold); margin:1.4em 0 .55em; text-wrap:pretty }
h1 { font-size:clamp(1.8rem,4vw,2.85rem); margin:.8em 0 1em; max-width:40ch }
h2 { font-size:1.75rem }
h3 { font-size:1.4rem }
h4,h5,h6 { font-size:1.12rem }
article { min-width:0 }
article > :first-child { margin-top:0 }
.guide .columns { display:grid; grid-template-columns:minmax(0,1fr) 18rem; gap:3rem }
.contents { grid-column:2; grid-row:1; position:sticky; top:1rem; align-self:start;
  max-height:calc(100vh - 2rem); overflow:auto; padding:0 1rem 1rem;
  border:1px solid var(--line); border-radius:.65rem; background:var(--panel);
  font-size:.9rem; line-height:1.45; scrollbar-color:var(--line) transparent }
.contents > strong { display:block; position:sticky; top:0; background:var(--panel);
  color:var(--gold); padding:.9rem 0; border-bottom:1px solid var(--line) }
.contents ol { list-style:none; margin:0; padding:0 }
.contents ol ol { padding-left:.8rem; margin:.2rem 0 .5rem; border-left:1px solid var(--line) }
.contents li { margin:.5rem 0 }
.contents a { display:block; color:var(--ink); padding:.2rem 0; text-decoration:none; scroll-margin-top:4rem }
.contents li li a, summary { color:var(--muted); font-size:.86rem }
.contents a:hover, .contents a:target { color:var(--teal); text-decoration:underline }
summary { cursor:pointer; padding:.2rem 0 }
.section-head { display:flex; align-items:baseline; gap:.8rem; margin-top:2.1rem;
  padding-top:1rem; border-top:1px solid var(--line) }
.section-head > :first-child { margin:0; flex:1 }
.back { color:var(--muted); font-size:.8rem; white-space:nowrap }
.skip { position:absolute; left:-100vw }
.skip:focus { left:1rem; top:1rem; z-index:1; padding:.5rem; background:var(--panel) }
code,pre { color:#ffe5bd; font:.93em/1.6 Consolas,monospace }
pre { padding:1rem; overflow:auto; background:var(--panel); border-radius:.4rem }
.math { border-left:3px solid var(--gold); white-space:pre-wrap }
.formula { color:#f9dfaf; font-family:"Cambria Math",Georgia,serif; white-space:pre-wrap }
.scroll { overflow:auto; margin:1.5rem 0 }
table { border-collapse:collapse; width:100%; font-size:.94em }
td,th { text-align:left; vertical-align:top; padding:.65rem; border-bottom:1px solid var(--line); min-width:8rem }
th { background:var(--panel) }
@media (max-width:56rem) {
  body { padding:1rem }
  .guide .columns { display:block }
  .contents { position:static; max-height:min(36vh,18rem); margin-bottom:1.5rem }
  .section-head { display:block; margin-top:1.6rem }
  .back { display:inline-block; padding:.4rem 0 }
}
@media print {
  header,.contents,.back,.skip { display:none }
  .guide .columns { display:block }
  body { max-width:none; background:white }
  body * { color:black !important; background:white !important }
  .scroll,pre { overflow:visible; white-space:pre-wrap }
  td,th { min-width:0 }
}
"""


def link_target(href, current, allowed):
    if href.startswith(("https://", "http://", "#")):
        return href
    try:
        url = urlsplit(href)
    except ValueError:
        return ""
    if url.scheme or url.netloc:
        return ""
    path = posixpath.normpath(posixpath.join(posixpath.dirname(current), unquote(url.path)))
    if path + "/README.md" in allowed:
        path += "/README.md"
    if path not in allowed:
        return ""
    target = "/" + quote(path)
    if url.fragment:
        target += "#" + quote(unquote(url.fragment))
    return target


def inline(line, current, allowed):
    pieces, end = [], 0
    for match in TOKEN.finditer(line):
        pieces.append(escape(line[end:match.start()]))
        code, label, href, bold, math = match.groups()
        if code:
            pieces.append("<code>" + escape(code) + "</code>")
        elif bold:
            pieces.append("<strong>" + escape(bold) + "</strong>")
        elif math:
            pieces.append('<span class="formula">' + escape(math) + '</span>')
        else:
            target = link_target(href, current, allowed)
            text = escape(label.strip("`"))
            pieces.append(f'<a href="{escape(target)}">{text}</a>' if target
                          else f'<span title="{escape(href)}">{text}</span>')
        end = match.end()
    pieces.append(escape(line[end:]))
    return "".join(pieces)


def table_cells(row):
    """Only a plain, unescaped pipe separates Markdown table cells."""
    parts, start = [], 1
    for token in TABLE_TOKEN.finditer(row, start):
        parts.append(row[start:token.start()].replace(r"\|", "|"))
        if token[0] == "|":
            yield "".join(parts).strip()
            parts.clear()
        else:
            parts.append(token[0])
        start = token.end()


def plain_label(text):
    # A linked heading must not put a second link inside its contents entry.
    return TOKEN.sub(lambda m: m[1] or (m[2] or "").strip("`") or m[4] or m[5], text)


def unique_id(base, used):
    anchor, i = base, 0
    while anchor in used:
        i += 1
        anchor = f"{base}-{i}"
    used.add(anchor)
    return anchor


def contents(headings):
    """Use the actual heading levels, including skipped levels and multiple roots."""
    roots = []
    stack = [(0, roots)]
    for level, anchor, label in headings:
        while level <= stack[-1][0]:
            stack.pop()
        children = []
        stack[-1][1].append((anchor, label, children))
        stack.append((level, children))

    def outline(items):
        parts = ["<ol>"]
        for anchor, label, children in items:
            parts.append(f'<li><a id="toc:{anchor}" href="#{anchor}">{escape(label)}</a>')
            if children:
                nested = outline(children)
                if len(children) > 6:
                    nested = f"<details><summary>{len(children)} subsections</summary>{nested}</details>"
                parts.append(nested)
            parts.append("</li>")
        return "".join(parts + ["</ol>"])

    return '<nav class="contents" aria-label="Contents"><strong>Contents</strong>' + outline(roots) + "</nav>"


def document(path, source, allowed):
    result, headings = [], []
    para, fence, table, math = [], False, False, False
    used = set()
    title = PurePosixPath(path).name

    def flush():
        if para:
            result.append("<p>" + inline(" ".join(para), path, allowed) + "</p>")
            para.clear()

    for line in source.splitlines() + [""]:
        s = line.strip()
        row = s.startswith("|") and s.endswith("|")
        if table and not row:
            result.append("</table></div>")
            table = False
        if fence and not s.startswith("```"):
            result.append(escape(line) + "\n")
        elif s.startswith("$$") or math:
            flush()
            if not math:
                result.append('<pre class="math">')
            result.append(escape(line) + "\n")
            math = not (s.endswith("$$") and (math or len(s) > 2))
            if not math:
                result.append("</pre>")
        elif s.startswith("```"):
            flush()
            result.append("</pre>" if fence else "<pre>")
            fence = not fence
        elif row:
            flush()
            cells = list(table_cells(s))
            if all(re.fullmatch(r":?-+:?", c) for c in cells):
                continue
            tag = "td" if table else "th"
            if not table:
                result.append('<div class="scroll" tabindex="0" role="region" aria-label="Data table"><table>')
                table = True
            result.append("<tr>" + "".join(f"<{tag}>{inline(c, path, allowed)}</{tag}>"
                                           for c in cells) + "</tr>")
        elif anchor_tag := ANCHOR.fullmatch(s):
            flush()
            anchor = unique_id(anchor_tag[1], used)
            result.append(f'<div id="{anchor}"></div>')
        elif match := re.match(r"^(#{1,6}) (.+)", s):
            flush()
            level, text = len(match[1]), match[2]
            base = re.sub(r"[^\w -]", "", text.lower()).replace(" ", "-")
            anchor = unique_id(base or "section", used)
            label = plain_label(text)
            if not result and level == 1:
                title = label
            else:
                headings.append((len(result), level, anchor, label))
            result.append(f'<h{level} id="{anchor}" tabindex="-1">{inline(text, path, allowed)}</h{level}>')
        elif not s:
            flush()
        else:
            if re.match(r"^(?:[-*]|\d+\.) ", s):
                flush()
            para.append(s)
    if fence or math:
        result.append("</pre>")

    # Build navigation from parsed headings, skipping examples in code and TeX.
    # Colons in generated control IDs prevent collisions with content slugs.
    long_guide = len(headings) >= 4 or (len(headings) >= 2 and len(source) >= 6000)
    heading = toc = skip = ""
    if long_guide:
        for index, _, anchor, _ in headings:
            back = f'<a class="back" href="#toc:{anchor}" aria-label="Back to contents">↑ Contents</a>'
            result[index] = f'<div class="section-head">{result[index]}{back}</div>'
        toc = contents([entry[1:] for entry in headings])
        if result[0].startswith("<h1 "):
            heading = result.pop(0)
        skip = '<a class="skip" href="#reader:body">Skip contents</a>'

    return f"""<!doctype html><html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>{escape(title)} · Research library</title>
<style>{STYLE}</style></head><body class="{'guide' if long_guide else 'note'}">
<header><a href="/explorer/library.html">← Research library</a><a href="?raw">Raw Markdown</a></header>
<main>{heading}{skip}<div class="columns">{toc}<article id="reader:body" tabindex="-1">
{''.join(result)}</article></div></main></body></html>""".encode("utf-8")
