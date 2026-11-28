"""Render the static blueprint, reading linked declaration locations from the Lean source."""

import argparse
import re
from html import escape
from pathlib import Path

from entries import ENTRIES, GROUPS, UPSTREAM

ROOT = Path(__file__).resolve().parents[2]
OUTPUT = ROOT / "site/blueprint"
REPO = "https://github.com/serhatemrecoban/Shannon1948Lean"
REV = "f982a8ec49526551bb9ae4bb69ca420ef724174d"
PAGES = "https://serhatemrecoban.github.io/Shannon1948Lean"
LIB = "https://serhatemrecoban.github.io/LeanInfoTheory/"
LIB_SOURCE = ("https://github.com/serhatemrecoban/LeanInfoTheory/blob/"
              "d12af2d34d49ee493f55c8924cebff815b2953be/LeanInfoTheory/Shannon/")
NAME = "A Mathematical Theory of Communication"
TAGLINE = "Selected results from Shannon’s 1948 paper, formalized in Lean with LeanInfoTheory v0.3.0."
BY_KEY = {entry.key: entry for entry in ENTRIES}
VOCABULARY = {("symbol-error", "flip-first")}
EDGE_NOTES = {("reliable", "capacity-boundary"): "Used in the H ≤ C corollary"}


def external(url, label, classes=""):
    return (f'<a href="{escape(url, quote=True)}" class="{classes}" target="_blank" '
            f'rel="noopener noreferrer" aria-describedby="new-tab-hint">{escape(label)}</a>')


def render_page(filename, title, lead, body, width="blueprint-wrap"):
    def tab(file, label):
        current = ' aria-current="page"' if file == filename else ""
        return f'<a href="{file}"{current}>{label}</a>'

    canonical = PAGES + "/blueprint/" + ("" if filename == "index.html" else filename)
    section_current = "page" if filename == "index.html" else "location"
    return f'''<!doctype html>
<html lang="en"><head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="theme-color" content="#155799">
<meta name="description" content="{escape(lead, quote=True)}">
<link rel="canonical" href="{canonical}">
<link rel="icon" href="../assets/favicon.svg" type="image/svg+xml">
<link rel="stylesheet" href="../assets/site.css">
<link rel="stylesheet" href="../assets/blueprint.css">
<script defer src="../assets/site.js"></script><script defer src="../assets/blueprint.js"></script>
<title>{title} · {NAME}</title></head><body>
<a class="skip" href="#main">Skip to content</a>
<header class="site-header"><div class="wrap header-inner">
<p class="project-name"><a href="../index.html">{NAME}</a></p><p class="project-tagline">{TAGLINE}</p>
<nav class="nav" aria-label="Main navigation"><a href="../index.html">Overview</a><a href="index.html" aria-current="{section_current}">Blueprint</a><a href="../api/index.html">Lean API</a><a href="../discussion.html">Discussion</a><a href="../reproduce.html">Reproduce &amp; cite</a>{external(REPO,"GitHub","repo-link")}<a class="paper-link" href="../reproduce.html#paper">Paper</a>{external(LIB,"LeanInfoTheory")}</nav>
</div></header>
<main id="main" class="wrap {width}"><div class="page-intro"><h1>{title}</h1><p class="lead">{escape(lead)}</p></div>
<nav class="subnav" aria-label="Blueprint navigation">{tab("index.html","Statements")}{tab("dep_graph_document.html","Dependency graph")}{tab("guide.html","How the ideas connect")}</nav>
{body}
</main>
<footer class="site-footer"><div class="wrap footer-inner"><p>{NAME}<br>A LeanInfoTheory v0.3.0 case study · Lean 4.33.1</p><div class="footer-links">{external(REPO,"Source")}<a href="../reproduce.html#citation">Cite this work</a>{external(REPO+"/blob/main/AUTHORS.md","Credits")}</div></div></footer>
<span id="new-tab-hint" class="visually-hidden">Opens in a new tab</span></body></html>
'''


def source_list(entry):
    links = []
    for ref in entry.declarations:
        module, local = ref.split()
        name = "ShannonCaseStudy." + local
        filename = module + ".lean"
        relative = filename if (ROOT / filename).is_file() else "checks/" + filename
        lines = (ROOT / relative).read_text(encoding="utf-8").splitlines()
        decl_name = re.escape(local.split(".")[-1])
        pattern = re.compile(rf"^(?:noncomputable )?(?:def|theorem|lemma|abbrev) {decl_name}(?:\s|$)")
        location = next(i for i, line in enumerate(lines, 1) if pattern.search(line))
        url = f"{REPO}/blob/{REV}/{relative}#L{location}"
        links.append(f'<li><a class="bp-declaration" href="../api/{module}.html#{name}">{name}</a> '
                     f'{external(url, "Source line " + str(location), "small")}</li>')
    result = '<ul class="bp-sources">' + "".join(links) + "</ul>"
    if entry.key in UPSTREAM:
        upstream = [external(f"{LIB_SOURCE}{module}.lean#L{line}", name, "bp-declaration")
                    for module, line, name in UPSTREAM[entry.key]]
        result += ('<p class="small">From LeanInfoTheory v0.3.0</p><ul class="bp-sources">'
                   + "".join(f"<li>{link}</li>" for link in upstream) + "</ul>")
    return result


def statement_link(key, prefix="index.html"):
    return f'<a href="{prefix}#{key}">{escape(BY_KEY[key].title)}</a>'


def contents():
    groups = []
    for group, title in GROUPS.items():
        links = "".join(f"<li>{statement_link(e.key, '')}</li>" for e in ENTRIES if e.group == group)
        groups.append(f'<li><a href="#section-{group}">{title}</a><ul>{links}</ul></li>')
    return ('<aside class="bp-sidebar"><details open><summary>Contents</summary>'
            '<nav aria-label="Statement contents"><ol>' + "".join(groups) + '</ol></nav></details></aside>')


def dependency_list(entry):
    rows = []
    for key in entry.dependencies:
        edge = (key, entry.key)
        kind = "Definition used in this example" if edge in VOCABULARY else "Proof ingredient"
        rows.append(f'<li><span class="bp-edge-kind">{escape(EDGE_NOTES.get(edge, kind))}</span>{statement_link(key)}</li>')
    return '<ul class="bp-dependencies">' + "".join(rows) + "</ul>" if rows else ""


def statements():
    sections = []
    for group, title in GROUPS.items():
        articles = []
        for e in (entry for entry in ENTRIES if entry.group == group):
            related = dependency_list(e)
            deps = f"<details><summary>Prerequisites in this blueprint</summary>{related}</details>" if related else ""
            articles.append(f'''<article class="bp-entry" id="{e.key}" aria-labelledby="title-{e.key}">
<header><p class="bp-kicker">{escape(e.passage)}</p>
<h3 id="title-{e.key}">{escape(e.title)} <a class="bp-permalink" href="#{e.key}" aria-label="Permalink to {escape(e.title)}">¶</a></h3></header>
<div class="bp-statement"><p>{escape(e.statement)}</p></div>
<details class="bp-proof"><summary>Proof idea</summary><p>{escape(e.proof)}</p></details>
<details><summary>Lean declarations and source</summary>{source_list(e)}</details>{deps}
<p class="bp-graph-link"><a href="dep_graph_document.html#all-{e.key}">View in the dependency graph</a></p></article>''')
        sections.append(f'<section class="bp-section" id="section-{group}"><h2>{title}</h2>' + "\n".join(articles) + "</section>")
    return ('''<p class="bp-conventions">Section and page references follow the combined corrected edition of Shannon’s paper. The library measures entropy in nats using natural logarithms. Dividing by ln 2 converts nats to bits.</p>
<div class="bp-layout">''' + contents() + '<div class="bp-document">' + "\n".join(sections) + "</div></div>")


def graph_svg(view):
    groups = list(GROUPS) if view == "all" else [view]
    items = [e for e in ENTRIES if e.group in groups]
    widest = max(e.column for e in items)
    width = 60 + (widest + 1) * 235 + widest * 58
    y = 15
    locations = {}
    bands = []
    for group in groups:
        entries = [e for e in items if e.group == group]
        bands.append(f'<text class="graph-group-title" x="22" y="{y + 16}">{escape(GROUPS[group])}</text>')
        for e in entries:
            locations[e.key] = (26 + e.column * 293, y + 33 + e.row * 92)
        y += 60 + (max(e.row for e in entries) + 1) * 92

    edges, nodes = [], []
    for e in items:
        x, top = locations[e.key]
        for prev in e.dependencies:
            px, py = locations[prev]
            start, middle = px + 235, (px + 235 + x) // 2
            extra = " edge-statement" if (prev, e.key) in VOCABULARY else ""
            color = "vocab" if extra else "proof"
            edges.append(f'<path class="graph-edge{extra}" data-from="{prev}" data-to="{e.key}" '
                         f'd="M {start} {py+30} C {middle} {py+30}, {middle} {top+30}, {x-3} {top+30}" '
                         f'marker-end="url(#{view}-{color})"/>')
            note = EDGE_NOTES.get((prev, e.key))
            if note:
                edges.append(f'<g class="graph-edge-note"><path d="M {middle} {top-4} V {top+25}" '
                             f'aria-hidden="true"/><text x="{middle}" y="{top-8}">{escape(note)}</text></g>')
        # Keep the full title in the accessible name and use two lines on the canvas.
        words = e.title.split()
        pivot = min(range(1, len(words)), key=lambda i: abs(len(" ".join(words[:i])) - len(" ".join(words[i:]))))
        first, second = escape(" ".join(words[:pivot])), escape(" ".join(words[pivot:]))
        nodes.append(f'''<a class="graph-node" data-entry="{e.key}" id="{view}-{e.key}" href="index.html#{e.key}" aria-label="{escape(e.title)}">
<rect x="{x}" y="{top}" width="235" height="60" rx="9"></rect>
<text class="graph-label" x="{x+117}" y="{top+25}">{first}</text><text x="{x+117}" y="{top+44}">{second}</text></a>''')
    markers = "".join(f'<marker id="{view}-{kind}" markerWidth="7" markerHeight="7" refX="6" refY="3" orient="auto"><path d="M0,0 L6,3 L0,6" fill="none" stroke="{color}"/></marker>'
                      for kind, color in (("proof", "#398164"), ("vocab", "#6c8aa8")))
    return (f'<svg class="dependency-svg" aria-label="Dependencies for {escape(GROUPS.get(view, "all topics"))}" '
            f'viewBox="0 0 {width} {y}" width="{width}" height="{y}" xmlns="http://www.w3.org/2000/svg">'
            f'<defs>{markers}</defs>' + "".join(bands + edges + nodes) + "</svg>")


def graph():
    views = ["all", *GROUPS]
    options = "".join(f'<option value="{g}">{t}</option>' for g, t in GROUPS.items())
    entries = "".join(f'<option value="{e.key}">{e.title}</option>' for e in ENTRIES)
    canvases = []
    for view in views:
        hidden = '' if view == 'all' else ' hidden'
        canvases.append(f'<div class="graph-view" data-view="{view}"{hidden}>{graph_svg(view)}</div>')
    previews = "".join(f'''<template id="preview-{e.key}"><p class="label">{escape(GROUPS[e.group])}</p><h2>{e.title}</h2>
<p>{escape(e.statement)}</p><p><a href="index.html#{e.key}">Read the proof idea and Lean declarations</a></p></template>''' for e in ENTRIES)
    edges = "".join(f'<details><summary>{e.title}</summary>{dependency_list(e)}</details>' for e in ENTRIES if e.dependencies)
    return f'''<p>A node can group several Lean declarations, and an arrow can show a mathematical argument shared by their proofs. A solid arrow connects a proof ingredient to the result it supports. A dashed arrow connects a definition to an example that uses it. Select a statement to read it and highlight its immediate connections.</p>
<div class="graph-legend"><span><i aria-hidden="true"></i>Proof ingredient</span><span><i class="legend-statement" aria-hidden="true"></i>Definition used in an example</span></div>
<div class="graph-controls" hidden><label>View<select id="graph-view"><option value="all">Whole development</option>{options}</select></label>
<label>Locate an entry<select id="graph-entry"><option value="">Choose a statement…</option>{entries}</select></label>
<div class="graph-zoom" role="group" aria-label="Graph zoom"><button id="zoom-out" aria-label="Zoom out">−</button><button id="zoom-in" aria-label="Zoom in">+</button><button id="zoom-fit">Fit width</button><button id="zoom-readable">Readable size</button><button id="graph-reset">Reset</button><output id="zoom-label" aria-label="Zoom level"></output></div></div>
<div class="graph-layout"><div id="graph-canvas" class="graph-canvas" tabindex="0" role="region" aria-label="Scrollable dependency diagram">{"".join(canvases)}</div>
<aside id="graph-preview" class="graph-preview" aria-live="polite"><h2>Statement preview</h2><p>Choose a node to read its statement and follow the link to its proof.</p><p><a href="index.html">Browse all statements</a></p></aside></div>{previews}
<details class="graph-text"><summary>Read dependencies as text</summary>{edges}</details>'''


def generate(check=False):
    guide = Path(__file__).with_name("guide.html").read_text(encoding="utf-8")
    pages = {
        "index.html": ("Mathematical blueprint", "These statements give the assumptions and proof ideas for the selected results, their finite-alphabet specializations, and the worked examples. Each links to its Lean declarations.", statements(), "blueprint-wrap"),
        "dep_graph_document.html": ("Dependency graph", "Trace the finite probability, coding and fidelity arguments through their prerequisites.", graph(), "graph-wrap"),
        "guide.html": ("How the ideas connect", "Follow the formalization from information in a single observation to long blocks, noisy channels and fixed distortion.", guide, ""),
    }
    for filename, args in pages.items():
        target = OUTPUT / filename
        html = render_page(filename, *args)
        if check:
            if not target.is_file() or target.read_text(encoding="utf-8") != html:
                raise SystemExit(f"Regenerate {target.name}")
        else:
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(html, encoding="utf-8", newline="\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="report changes to the checked-in pages")
    generate(parser.parse_args().check)
