#!/usr/bin/env python3
"""Static manuscript audit. No verifier import, external packages or TeX required."""
import ast
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Enable assertions.")

here = Path(__file__).resolve().parent
tex = (here / "main.tex").read_text(encoding="utf-8")
tree = ast.parse((here / "verify.py").read_text(encoding="utf-8"))
nodes = list(ast.walk(tree))
assignments = {n.targets[0].id: n.value for n in tree.body if isinstance(n, ast.Assign)
               and isinstance(n.targets[0], ast.Name)}


def value(key):
    return ast.literal_eval(assignments[key])


def numbers(s):
    return re.findall(r"[0-9]+(?:\.[0-9]+)?", s)


def unique(keys):
    counts = Counter(keys)
    assert all(v == 1 for v in counts.values()), counts
    return set(counts)


def flatten(seq):
    if isinstance(seq, (list, tuple)):
        for item in seq:
            yield from flatten(item)
    else:
        yield str(seq)


def number_arg(node):
    if isinstance(node, ast.Constant):
        return str(node.value)
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "F":
        if len(node.args) == 1 and isinstance(node.args[0], ast.Constant):
            return str(node.args[0].value)
    return None


# Ignore drawing coordinates and RGB channels only in the numeric audit.
# Captions and all surrounding manuscript text stay in the audited stream.
picture = re.compile(r"\\begin\{picture\}.*?\\end\{picture\}", re.S)
rgb = re.compile(r"^\\definecolor\{\w+\}\{RGB\}\{\d+,\d+,\d+\}$", re.M)
math_tex = rgb.sub("", picture.sub("", tex))
assert r"\definecolor" not in math_tex

# Require exact literal spelling, including leading zeros. Check fraction
# components together, in order, without reducing to lowest terms.
literals = {s for n in nodes if isinstance(n, ast.Constant) for s in numbers(str(n.value))}
tokens = numbers(math_tex)
assert set(tokens) <= literals, sorted(set(tokens) - literals)
ratios = set()
for n in nodes:
    if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "F":
        if len(n.args) == 2:
            ratios.add(tuple(map(number_arg, n.args)))
    if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Div):
        ratios.add((number_arg(n.left), number_arg(n.right)))
inline = re.findall(r"(?<![\w.^])(\d+(?:\.\d+)?)/(\d+(?:\.\d+)?)", math_tex)
display = re.findall(r"\\frac\{(\d+)\}\s*\{(\d+)\}", math_tex)
assert set(inline + display) <= ratios, set(inline + display) - ratios
fractions = ("DELTA5", "DELTA6", "SCALED5", "EXAMPLE5", "FINITE5", "CEILING")
big = [tuple(map(number_arg, assignments[k].args)) for k in fractions]
assert display == big, display
assert big[2][0] == big[0][0] and int(big[2][1])*16 == int(big[0][1])
assert math_tex.count(r"\tfrac12") == 1 and ("1", "2") in ratios
assert not re.search(r"\\(?:d|t)?frac(?!\{|12)", math_tex)

# Compare table rows in order against the data used for actual counts.
tables = re.findall(r"\\begin\{tabular\}[^\n]*\n(.*?)\\end\{tabular\}", tex, re.S)
assert len(tables) == 4
comparison, *tables = tables
rows = [line.split("&") for line in comparison.splitlines() if "&" in line]
assert numbers(rows[0][1]) == ["5", "3", "4"] and numbers(rows[0][2]) == ["6", "21", "25"]
assert [r[0].strip() for r in rows[1:]] == [
    "Ma--Zhao v1, displayed family, optimized", "Ma--Zhao, reweighted $13$ classes",
    r"Theorem~\ref{bounds}", "Ratio to displayed family", "Ratio to reweighted examples"]


def scientific(cell):
    match = re.fullmatch(r"\$(\d+\.\d+)\\cdot10\^(?:\{(-?\d+)\}|(-?\d))\$", cell.strip().rstrip("\\"))
    assert match, cell
    return match[1], int(match[2] or match[3])


assert tuple(scientific(row[1])+scientific(row[2]) for row in rows[1:]) == value("COMPARISON")
expected = []
for total, key in (("260929", "SMALL"), ("432735", "DENSE")):
    expected.extend([total, *flatten(value(key))])
assert numbers(tables[0]) == expected
units = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == "unit5")
branch = next(n for n in ast.walk(units) if isinstance(n, ast.IfExp))
expected = ["143693", *flatten(ast.literal_eval(branch.orelse)),
            "143963", *flatten(ast.literal_eval(branch.body))]
assert numbers(tables[1]) == expected
rows = [line.split("&")[1:] for line in tables[2].splitlines() if line.startswith("$")]
assert tables[2].count("$H,p$ &") == 1
for column, key in enumerate(("DIRECT", "LIFT")):
    assert numbers(" ".join(row[column] for row in rows)) == list(flatten(value(key)))
stairs = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == "stairs5")
for assignment in stairs.body[1:3]:
    printed = ",".join(flatten(ast.literal_eval(assignment.value)))
    assert printed in tex, printed
assert ",".join(value("OMITTED_PAIRS")) in tex
assert all(t in tex for t in value("STAIR_PAIRS"))

# Reference integrity, actual theorem counters, and numerical bibliography.
labels = unique(re.findall(r"\\label\{([^}]+)\}", tex))
refs = re.findall(r"\\(?:eq)?ref\{([^}]+)\}", tex)
assert set(refs) <= labels, set(refs) - labels
keys = re.findall(r"\\bibitem\{([^}]+)\}", tex)
citations = {x.strip() for s in re.findall(r"\\cite(?:\[[^]]+\])?\{([^}]+)\}", tex)
             for x in s.split(",")}
assert unique(keys) == citations == set(value("BIBLIOGRAPHY"))
assert r"\cite[Proposition~1]{BHS}" in tex
assert tex.count(r"\cite[Section~9]{Keevash}") == 2
assert r"\cite[Lemmas~2.1 and~3.1]{MZ}" in tex
assert not re.search(r"round[0-9]|verify\\_all|Related finite censuses", tex)
sections = ["intro", "five", "six", "sign", "family", "obstructions", "verification"]
equations = ["profit", "profiles", "sixcount", "energy", "conc", "center", "sample", "one"]
assert re.findall(r"\\section\{[^}]+\}\\label\{([^}]+)\}", tex) == sections
numbered = re.findall(r"\\begin\{(equation|align)\}(.*?)\\end\{\1\}", tex, re.S)
assert [re.findall(r"\\label\{([^}]+)\}", block) for _, block in numbered] == [[k] for k in equations]
assert set(re.findall(r"\\eqref\{([^}]+)\}", tex)) <= set(equations)
lemmas = ["lem:" + name for name in (
    "profit", "k5free", "profiles", "k6free", "sixcount", "liftcap",
    "conc", "supp8", "ord9", "signmatrix", "center", "altfam", "edit", "oneins", "twoins")]
figures = ["fig:core", "fig:k6", "fig:alt6"]
groups = {"section": sections, "equation": equations, "figure": figures}
for kind in ("theorem", "proposition", "lemma"):
    names = re.findall(r"\\begin\{" + kind + r"\}(?:\[[^]]+\])?\\label\{([^}]+)\}", tex)
    assert len(names) == tex.count(r"\begin{" + kind + "}")
    if kind == "lemma":
        assert names == lemmas
    else:
        assert {k: i for i, k in enumerate(names, 1)} == value(kind.upper() + "S")
    groups[kind] = names

# Bind each label to its own caption, outside the drawing. Keep checking
# citations, references and environment nesting on the full source.
blocks = re.findall(r"\\begin\{figure\}\[t\](.*?)\\end\{figure\}", tex, re.S)
assert len(blocks) == len(figures) == tex.count(r"\begin{figure}") == len(picture.findall(tex))
assert tex.count(r"\caption{") == len(figures)
for block, key in zip(blocks, figures):
    assert len(picture.findall(block)) == 1
    caption = block.split(r"\end{picture}", 1)[1].strip()
    assert re.fullmatch(r"\\caption\{.+\}\s*\\label\{" + key + r"\}", caption, re.S), key
    assert re.findall(r"\\label\{([^}]+)\}", block) == [key]

assert labels == set().union(*groups.values())
for kind, names in groups.items():
    pattern = kind.title() + r"s?[~\s]+\\ref\{([^}]+)\}(?:(?:--| and[~\s]+)\\ref\{([^}]+)\})?"
    targets = {key for pair in re.findall(pattern, tex) for key in pair if key}
    assert targets <= set(names), (kind, targets - set(names))
    if kind in ("lemma", "figure"):
        assert targets == set(names), (kind, set(names) - targets)

aux_path = here / "main.aux"
if aux_path.exists():
    aux = aux_path.read_text(encoding="utf-8")
    assert unique(re.findall(r"^\\newlabel\{([^}]+)\}", aux, re.M)) == labels
    for group in groups.values():
        for i, key in enumerate(group, 1):
            assert r"\newlabel{" + key + "}{{" + str(i) + "}" in aux, key
    assert re.findall(r"\\bibcite\{([^}]+)\}\{(\d+)\}", aux) == [
        (key, str(i)) for i, key in enumerate(keys, 1)]
    assert set(re.findall(r"\\citation\{([^}]+)\}", aux)) == citations
for key in keys:
    item = tex.split(r"\bibitem{" + key + "}", 1)[1].split(r"\bibitem")[0]
    assert numbers(item) == value("BIBLIOGRAPHY")[key].split(), key
# Numbered results inside bibliographic locators are external references.
body = re.sub(r"\\cite(?:\[[^]]+\])?\{[^}]+\}", "", tex)
assert not re.search(r"\\(?:setcounter|addtocounter)|(?:Theorem|Proposition|Lemma|Figure)~?\s*\d+", body)
title = re.search(r"\\title\{([^}]+)\}", tex)[1].replace("$", "").replace(r"\'a", "á")
assert title == re.search(r"pdftitle=\{([^}]+)\}", tex)[1]
# A sampled Bezier curve also contains the Markdown link delimiter "](".
markup = re.sub(r"\\qbezier\[\d+\](?=\()", r"\\qbezier", tex)
assert not re.search(r"(?m)^\s*(?:#{1,6}\s|[-*+]\s|>\s|~~~)|\*\*|\x60|\]\(|\$\$", markup)
stack = []
for action, name in re.findall(r"\\(begin|end)\{([^}]+)\}", tex):
    if action == "begin":
        stack.append(name)
    else:
        assert stack.pop() == name
assert not stack

# Guard the order of all reviewed tokens against transpositions and edits
# to another valid literal. This regression guard supplements the comparisons.
signed = re.findall(r"[+-]?\d+(?:\.\d+)?", math_tex)
fingerprint = sha256(" ".join(signed).encode("ascii")).hexdigest()
assert fingerprint == "7b69bde8726115b4a3a8b578c33f8e1f0f84351f37f3f5fef638474e85d0faea", "Numeric stream changed"
print(len(tokens), "number tokens,", len(inline + display) + 1, "literal fractions,",
      len(labels), "unique labels,", len(refs), "references,", len(keys), "citations")
print("All four tables, numbered results, figures, bibliography, PDF title and markup passed.")
