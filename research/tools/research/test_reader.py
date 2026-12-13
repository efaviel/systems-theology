from html.parser import HTMLParser
import re
import unittest

from tools.research.reader import document


class Page(HTMLParser):
    """Collect the targets that a reader can reach, without a browser dependency."""

    def __init__(self, source, allowed=()):
        super().__init__()
        self.html = document("docs/research/guide.md", source, set(allowed)).decode()
        self.ids = []
        self.links = []
        self.tags = []
        self.in_link = False
        self.feed(self.html)
        self.close()

    def handle_starttag(self, tag, attrs):
        self.tags.append(tag)
        fields = dict(attrs)
        if "id" in fields:
            self.ids.append(fields["id"])
        if tag == "a":
            if self.in_link:
                raise AssertionError("Nested links")
            self.in_link = True
            self.links.append(fields["href"])

    def handle_endtag(self, tag):
        if tag == "a":
            self.in_link = False


class ReaderTests(unittest.TestCase):
    def test_short_notes_retain_source_and_routes(self):
        page = Page("# Note\n\n## First\n[local](math/)\n\n## Second\n[graph](../../explorer/library.html#study:cuts)",
                    ["docs/research/math/README.md", "explorer/library.html"])
        self.assertNotIn("nav", page.tags)
        self.assertIn("?raw", page.links)
        self.assertIn("/explorer/library.html", page.links)
        self.assertIn("/docs/research/math/README.md", page.links)
        self.assertIn("/explorer/library.html#study%3Acuts", page.links)

    def test_section_links_are_unique_and_reversible(self):
        page = Page("""# Guide
## Repeated
### Repeated
##### Deep
## Contents
## Reader body
## Ω
## !!!""")
        self.assertEqual(len(page.ids), len(set(page.ids)))
        self.assertIn('aria-label="Contents"', page.html)
        self.assertIn("Skip contents", page.html)
        for section in ("repeated", "repeated-1", "deep", "contents", "reader-body", "ω", "section"):
            for key in (section, "toc:" + section):
                self.assertIn(key, page.ids)
                self.assertIn("#" + key, page.links)
        self.assertTrue(all(link[1:] in page.ids for link in page.links if link.startswith("#")))

    def test_large_catalog_folds_subsections_but_preserves_chapter_anchors(self):
        page = Page('# Index\n## Edition\n' + "".join(
            f'<a id="chapter-{i:02}"></a>\n### Chapter {i}\n' for i in range(1, 44)))
        self.assertEqual(page.tags.count("details"), 1)
        self.assertIn("<summary>43 subsections</summary>", page.html)
        self.assertIn("chapter-05", page.ids)
        self.assertIn("#chapter-5", page.links)
        # Chapter 43 has both a fixed ID and a heading with the same slug.
        self.assertIn("chapter-43", page.ids)
        self.assertIn("#toc:chapter-43-1", page.links)

    def test_contents_escape_titles_and_do_not_nest_links(self):
        page = Page("""# <img src=x>
## [One & two](other.md)
## `Some code`
## **Names**
## <script>alert(1)</script>""", ["docs/research/other.md"])
        self.assertNotIn("script", page.tags)
        self.assertNotIn("img", page.tags)
        self.assertIn("&lt;script&gt;", page.html)
        self.assertEqual(page.links.count("/docs/research/other.md"), 1)
        self.assertIn(">One &amp; two</a>", page.html)
        self.assertIn(">Some code</a>", page.html)
        self.assertIn(">Names</a>", page.html)

    def test_long_text_and_examples(self):
        page = Page("# Long\n## A\n" + "text " * 1300 + """
```lean
# example
## ignored
<script>
```
$$
## not a heading
x < y
$$
## B""")
        self.assertEqual([i for i in page.ids if i.startswith("toc:")], ["toc:a", "toc:b"])
        self.assertIn("<pre># example", page.html)
        self.assertIn('&lt;script&gt;', page.html)
        self.assertIn('<pre class="math">$$\n## not a heading\nx &lt; y\n$$', page.html)

    def test_math_and_tables_preserve_delimiters(self):
        page = Page(r"""| Expression | Code | Text |
| :-- | :-- | :-- |
| $|x| \le \|y\|$ | `a|b` | before \| after |
```lean
def t := 3
```
$$x < y$$
The source is $\frac{x}{y}$ and `print("$5")`. Prices are $5 and $6.""")
        self.assertIn(r'<span class="formula">$|x| \le \|y\|$</span>', page.html)
        self.assertIn("<td><code>a|b</code></td>", page.html)
        self.assertIn("<td>before | after</td>", page.html)
        self.assertIn("</table></div><pre>def t", page.html)
        self.assertIn(r'<span class="formula">$\frac{x}{y}$</span>', page.html)
        self.assertIn('<pre class="math">$$x &lt; y$$', page.html)
        self.assertIn("Prices are $5 and $6.", page.html)

    def test_allowlist_and_malformed_links(self):
        page = Page("""[ok](safe.md) [skip](../secret.md) [bad](javascript:safe.md)
[remote](//outside/safe.md) [malformed](//[x) [quote](safe.md#x%22a)
[external](https://example.org/notes) [part](#topic)
<iframe src="safe.md"></iframe>""", ["docs/research/safe.md"])
        self.assertEqual(page.links.count("/docs/research/safe.md"), 1)
        self.assertIn("/docs/research/safe.md#x%22a", page.links)
        self.assertIn("https://example.org/notes", page.links)
        self.assertIn("#topic", page.links)
        self.assertFalse(any(re.search(r"outside|javascript|secret", link) for link in page.links))
        self.assertNotIn("iframe", page.tags)
