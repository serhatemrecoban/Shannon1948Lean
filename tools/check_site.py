"""Check local links, HTML anchors and source references in the Pages artifact."""

from html.parser import HTMLParser
from pathlib import Path
import re
import subprocess
from urllib.parse import unquote, urlsplit


ROOT = Path(__file__).resolve().parents[1]
SITE = ROOT / "site"
PROJECT = "/serhatemrecoban/Shannon1948Lean/"
REVISION = "e04b9d00f8ff412351834c7e62178c1a269fce28"
ENTRY_POINTS = (
    "index.html", "results.html", "discussion.html", "reproduce.html",
    "api/index.html", "blueprint/index.html", "blueprint/guide.html",
    "blueprint/dep_graph_document.html",
)


class Page(HTMLParser):
    def __init__(self, path):
        super().__init__(convert_charrefs=True)
        self.ids = set()
        self.links = []
        self.titles = 0
        self.path = path

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if element_id := attrs.get("id"):
            if element_id in self.ids:
                raise ValueError(f"{self.path}: duplicate id {element_id!r}")
            self.ids.add(element_id)
        if tag == "title":
            self.titles += 1
        for attribute in ("href", "src"):
            if value := attrs.get(attribute):
                self.links.append(value)


def check():
    pages = {}
    for path in SITE.rglob("*.html"):
        page = Page(path)
        page.feed(path.read_text(encoding="utf-8"))
        page.close()
        if page.titles != 1:
            raise ValueError(f"{path}: expected one document title")
        pages[path.resolve()] = page
    for relative in ENTRY_POINTS:
        if (SITE / relative).resolve() not in pages:
            raise ValueError(f"Missing entry point {relative}")

    blobs = {}
    errors = []
    count = 0
    for path, page in pages.items():
        for href in page.links:
            count += 1
            url = urlsplit(href)
            route = unquote(url.path)
            fragment = unquote(url.fragment)
            if url.netloc == "github.com" and route.startswith(PROJECT + "blob/"):
                rev, sep, filename = route[len(PROJECT + "blob/"):].partition("/")
                if not sep or rev not in {"main", REVISION}:
                    errors.append(f"{path.name}: unexpected project source URL {href}")
                    continue
                if rev == "main":
                    target = ROOT / filename
                    if not target.is_file():
                        errors.append(f"{path.name}: missing repository file {filename}")
                else:
                    if filename not in blobs:
                        content = subprocess.run(
                            ["git", "show", f"{REVISION}:{filename}"], cwd=ROOT, capture_output=True,
                        )
                        blobs[filename] = len(content.stdout.splitlines()) if content.returncode == 0 else -1
                    lines = blobs[filename]
                    line = re.fullmatch(r"L(\d+)(?:-L(\d+))?", fragment)
                    if lines < 0 or (line and max(int(n) for n in line.groups() if n) > lines):
                        errors.append(f"{path.name}: missing source or line for {href}")
                continue
            if url.netloc == "serhatemrecoban.github.io" and route.startswith("/Shannon1948Lean/"):
                target = SITE / route.removeprefix("/Shannon1948Lean/")
            elif url.scheme or url.netloc:
                continue
            else:
                target = path.parent / route if route else path
            target = target.resolve()
            if target.is_dir():
                target = target / "index.html"
            if not target.is_relative_to(SITE) or not target.is_file():
                errors.append(f"{path.relative_to(SITE)}: missing site target {href}")
            elif fragment and target in pages and fragment not in pages[target].ids:
                errors.append(f"{path.relative_to(SITE)}: missing anchor {href}")
    if errors:
        raise SystemExit("\n".join(errors))
    print(f"Checked {len(pages)} HTML pages and {count} link and resource references.")


if __name__ == "__main__":
    check()
