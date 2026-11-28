"""Generate the searchable reference from Lean. Build the project with Lake first.

Run without arguments to write the reference, --check to reproduce it with Lean,
or --check-render to compare the pages against their archived compiler data.
"""

import argparse
import hashlib
import html
import json
import re
import subprocess
import tomllib
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
ASSETS = ROOT / "tools" / "public_api"
API = ROOT / "site" / "api"
REPO = "https://github.com/serhatemrecoban/Shannon1948Lean"
SITE = "https://serhatemrecoban.github.io/Shannon1948Lean"
PAPER = "https://people.math.harvard.edu/~ctm/home/text/others/shannon/entropy/entropy.pdf"
SOURCE = "f982a8ec49526551bb9ae4bb69ca420ef724174d"
DEPENDENCY_FILES = ["lakefile.toml", "lake-manifest.json", "lean-toolchain"]

# Each heading connects a group of Lean modules to its mathematical statement.
MODULE_GROUPS = [
    ("Package and introductory examples", None,
     ["ShannonCaseStudy", "SC01PrefixConsumer", "SC01ChannelConsumer"]),
    ("Entropy and equivocation", "equivocation",
     ["SC02Equivocation", "SC02EquivocationExample"]),
    ("Binary prefix coding · Theorem 9, second proof", "prefix",
     ["SC03PrefixEstimate", "SC03PrefixExamples"]),
    ("Typical sequences and covering counts · Theorems 3 and 4", "typicality",
     ["SC04CoverCount", "SC04TypicalSequences", "SC04CoverExamples"]),
    ("Channel capacity · Figure 12a", "capacity",
     ["SC05Figure12aChannel", "SC05Figure12aCapacity", "SC05Figure12aChecks"]),
    ("Reliable transmission over a noisy channel · Theorem 11", "transmission",
     ["SC06SourceTransmission", "SC06TransmissionExamples", "SC08PrefixError",
      "SC08EndpointRates", "SC08CapacityBoundary"]),
    ("Fair-bit fidelity at fixed distortion", "fidelity",
     ["SC07FairBitFidelity", "SC07ExactDistortion", "SC07FidelityChecks"]),
]


def read(path):
    return path.read_text(encoding="utf-8")


def require(value, message):
    if not value:
        raise ValueError(message)


def source_modules():
    config = tomllib.loads(read(ROOT / "lakefile.toml"))
    targets = config["defaultTargets"]
    libraries = {lib["name"]: lib for lib in config["lean_lib"]}
    require(len(libraries) == len(targets) and set(libraries) == set(targets),
            "Select every default library and its source file")
    modules = {}
    for name in targets:
        require(re.fullmatch(r"[A-Za-z0-9_]+", name), f"Unexpected module name: {name}")
        modules[name] = (Path(libraries[name].get("srcDir", "")) / f"{name}.lean").as_posix()
    return modules


def source_hashes(modules):
    hashes = {}
    for path in [*modules.values(), *DEPENDENCY_FILES]:
        source = read(ROOT / path)
        reference = subprocess.check_output(
            ["git", "show", f"{SOURCE}:{path}"], cwd=ROOT, encoding="utf-8"
        )
        require(source == reference, f"{path} differs from linked source revision {SOURCE}")
        hashes[path] = hashlib.sha256(source.encode("utf-8")).hexdigest()
    return hashes


def extract(modules, output, build_root):
    rows = {name: [] for name in modules}
    seen_modules = set()
    for line in output.splitlines():
        if line.startswith("SHANNON_API_MODULE "):
            name = json.loads(line.removeprefix("SHANNON_API_MODULE "))
            require(name in modules and name not in seen_modules, f"Unexpected module: {name}")
            seen_modules.add(name)
        elif line.startswith("SHANNON_API_DECL "):
            row = json.loads(line.removeprefix("SHANNON_API_DECL "))
            rows[row["module"]].append(row)
        elif line.startswith("SHANNON_API_NO_RANGE "):
            raise ValueError(f"Missing source range: {line}")
    require(seen_modules == set(modules), "Compiler export omitted a project module")
    entries = []
    for module in modules:
        index = json.loads(read(build_root / ".lake/build/lib/lean" / f"{module}.ilean"))
        require(index["module"] == module, f"Invalid Lean index for {module}")
        named = {name for name in index["decls"]
                 if not any(part.startswith("_") for part in name.split("."))}
        records = sorted(rows[module], key=lambda row: (row["line"], row["name"]))
        require(len(records) == len(named) and {r["name"] for r in records} == named,
                f"Export and Lean's source declaration index disagree in {module}")
        for row in records:
            require(row["line"] == index["decls"][row["name"]][4] + 1,
                    f"Source position differs for {row['name']}")
        entries.extend(records)
    return entries


def verify(data, modules, hashes):
    require(data["source_commit"] == SOURCE and data["source_hashes"] == hashes
            and data["modules"] == modules, "Source pin, input digests or module inventory changed")
    names = set()
    for row in data["declarations"]:
        name = row["name"]
        require(name not in names and name.startswith("ShannonCaseStudy.")
                and not any(part.startswith("_") for part in name.split(".")),
                f"Unexpected API declaration: {name}")
        names.add(name)
        lines = read(ROOT / modules[row["module"]]).splitlines()
        require(row["kind"] in {"def", "theorem", "abbrev"} and 1 <= row["line"] <= row["end_line"] <= len(lines)
                and name.split(".")[-1] in lines[row["line"] - 1],
                f"Invalid source position or kind for {name}")
        require(bool(row["type"]) and "⋯" not in row["type"], f"Empty or truncated type for {name}")
    require(bool(names), "The API has no declarations")


def external(label, url, css=""):
    cls = f' class="{css}"' if css else ""
    return (f'<a{cls} href="{html.escape(url, quote=True)}" target="_blank" rel="noopener noreferrer" '
            f'title="Opens in a new tab">{label}</a>')


def shell(title, filename, content):
    public_links = (
        external("GitHub", REPO, "repo-link")
        + external("Paper", PAPER, "paper-link")
        + external("LeanInfoTheory", "https://serhatemrecoban.github.io/LeanInfoTheory/")
    )
    script = '<script src="api.js" defer></script>' if filename == "index.html" else ""
    current = "page" if filename == "index.html" else "location"
    description = ("Search definitions and theorems in the Lean formalization of selected "
                   "results from Shannon’s 1948 paper." if filename == "index.html" else
                   f"Imports, public declarations and Lean source for the {title} module.")
    return f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="description" content="{html.escape(description, quote=True)}">
<meta name="theme-color" content="#155799"><link rel="canonical" href="{SITE}/api/{filename}">
<title>{html.escape(title)} · Shannon 1948 Lean API</title><link rel="icon" href="../assets/favicon.svg" type="image/svg+xml">
<link rel="stylesheet" href="../assets/site.css"><link rel="stylesheet" href="api.css">{script}</head><body>
<a class="skip" href="#main">Skip to content</a>
<header class="site-header"><div class="wrap header-inner"><p class="project-name"><a href="../index.html">A Mathematical Theory of Communication</a></p>
<p class="project-tagline">Selected results from Shannon’s 1948 paper, formalized in Lean with LeanInfoTheory v0.3.0.</p>
<nav class="nav" aria-label="Main navigation"><a href="../index.html">Overview</a><a href="../blueprint/index.html">Blueprint</a><a href="index.html" aria-current="{current}">Lean API</a><a href="../discussion.html">Discussion</a><a href="../reproduce.html">Reproduce &amp; cite</a>{public_links}</nav></div></header>
<main class="wrap api-page" id="main">{content}</main>
<footer class="site-footer"><div class="wrap footer-inner"><p>Shannon 1948 Lean API · LeanInfoTheory v0.3.0 · Lean 4.33.1</p><div class="footer-links"><a href="index.html">API index</a><a href="../reproduce.html">Reproduce &amp; cite</a>{external("Repository", REPO)}</div></div></footer>
</body></html>
'''


def short_name(name):
    return name.removeprefix("ShannonCaseStudy.")


def render_index(data, counts):
    topics = {module: title for title, _, modules in MODULE_GROUPS for module in modules}
    require(set(topics) == set(counts), "Each public module needs a topic in the API index")
    rows = []
    for row in data["declarations"]:
        terms = " ".join(row[key] for key in ["name", "module", "kind", "type", "documentation"])
        terms += " " + topics[row["module"]]
        entry_url = f'{row["module"]}.html#{row["name"]}'
        rows.append(f'<li data-api-entry data-search="{html.escape(terms, quote=True)}">'
                    f'<a href="{entry_url}"><code>{short_name(row["name"])}</code></a> '
                    f'<span class="small">{row["kind"]}</span><div class="small">{row["module"]}</div></li>')
    groups = []
    for title, _, modules in MODULE_GROUPS:
        links = "".join(f'<li><a href="{name}.html"><code>{name}</code></a> '
                        f'<span class="small">{plural(counts[name], "declaration")}</span></li>'
                        for name in modules)
        groups.append(f'<h3>{title}</h3><ul class="api-module-list">{links}</ul>')
    total = len(rows)
    return shell("Search", "index.html", f'''
<div class="page-intro"><h1>Lean API documentation</h1>
<p class="lead">Search the project’s {total} definitions and theorems, or <a href="#modules">browse the modules by topic</a>. Each declaration links to its Lean source. The <a href="../results.html">results guide</a> explains the corresponding mathematics.</p></div>
<section class="api-search" aria-labelledby="search-heading"><h2 id="search-heading">Search declarations</h2>
<div id="api-search-controls" hidden><label for="api-query">Search by name, topic or Lean type</label>
<input id="api-query" type="search" autocomplete="off" placeholder="Try noisy channel, distortion or IsLeast" aria-controls="api-results"></div>
<p id="api-count" role="status">{total} declarations.</p>
<ul id="api-results" class="api-search-results" tabindex="0" aria-label="Matching declarations">{"".join(rows)}</ul></section>
<section aria-labelledby="modules"><h2 id="modules">Modules by topic</h2>{"".join(groups)}</section>
<p class="small">{external("Source revision " + SOURCE[:8], REPO + "/tree/" + SOURCE)} · <a href="api-data.json">Download the API data</a></p>
''')


def plural(number, label):
    return f"{number} {label}" if number == 1 else f"{number} {label}s"


def render_module(module, path, rows):
    source_link = f"{REPO}/blob/{SOURCE}/{path}"
    filename = module + ".html"
    topic, anchor, _ = next(group for group in MODULE_GROUPS if module in group[2])
    topic_link = (f' · <a href="../results.html#{anchor}">{topic}</a>' if anchor else "")
    content = f'''<div class="page-intro"><p class="eyebrow">Module reference</p><h1><code>{module}</code></h1>
<p class="lead">{plural(len(rows), "public declaration")}.</p><pre><code>import {module}</code></pre>
<p><a href="index.html">API index</a> · {external("Module source", source_link)}{topic_link}</p></div>'''
    if not rows:
        return shell(module, filename, content + "<p>The package root imports the LeanInfoTheory units module.</p>")
    anchors = "".join(f'<li><a href="#{r["name"]}"><code>{short_name(r["name"])}</code></a></li>' for r in rows)
    content += (f'<nav class="api-module-contents" aria-label="Module declarations"><details>'
                f'<summary>Declarations in this module</summary><ul>{anchors}</ul></details></nav>')
    for row in rows:
        name = row["name"]
        doc = html.escape(row["documentation"].strip())
        doc_html = f'<pre class="api-docstring">{doc}</pre>' if doc else ""
        line = row["line"]
        link = external(f"Source line {line}", f"{source_link}#L{line}")
        content += (f'<article class="api-declaration" id="{name}"><p class="label">{row["kind"]} · {link}</p>'
                    f'<h2><a href="#{name}"><code>{name}</code></a></h2>{doc_html}'
                    f'<pre class="api-type" tabindex="0" aria-label="Elaborated Lean type"><code>'
                    f'{html.escape(row["type"])}</code></pre></article>\n')
    return shell(module, filename, content)


def outputs(data):
    modules = data["modules"]
    rows = {module: [] for module in modules}
    for entry in data["declarations"]:
        rows[entry["module"]].append(entry)
    files = {f"{module}.html": render_module(module, path, rows[module]) for module, path in modules.items()}
    files["index.html"] = render_index(data, {module: len(items) for module, items in rows.items()})
    files["api-data.json"] = json.dumps(data, indent=2, ensure_ascii=False) + "\n"
    for asset in ["api.js", "api.css"]:
        files[asset] = read(ASSETS / asset)
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--check-render", action="store_true")
    args = parser.parse_args()
    modules = source_modules()
    hashes = source_hashes(modules)
    if args.check_render:
        data = json.loads(read(API / "api-data.json"))
    else:
        result = subprocess.run(["lake", "--wfail", "lean", str(ASSETS / "Export.lean"), "--",
                                 "-DwarningAsError=true"], cwd=ROOT, capture_output=True,
                                text=True, encoding="utf-8")
        if result.returncode:
            diagnostics = [line for line in (result.stdout + result.stderr).splitlines()
                           if not line.startswith("SHANNON_API_")]
            raise ValueError("Lean export failed:\n" + "\n".join(diagnostics[-20:]))
        data = {"source_commit": SOURCE, "source_hashes": hashes, "modules": modules,
                "declarations": extract(modules, result.stdout, ROOT)}
    verify(data, modules, hashes)
    rendered = outputs(data)
    API.mkdir(parents=True, exist_ok=True)
    existing = {path.name for path in API.iterdir()}
    require(existing <= rendered.keys(), f"Unexpected API files: {existing - rendered.keys()}")
    for name, body in rendered.items():
        if args.check or args.check_render:
            require(read(API / name) == body, f"Generated API differs: {name}")
        else:
            (API / name).write_text(body, encoding="utf-8", newline="\n")
    print(f"{len(data['declarations'])} declarations, {len(modules)} modules, {len(rendered)} API files.")


if __name__ == "__main__":
    main()
