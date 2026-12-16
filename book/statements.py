"""Insert theorem headers from the local Lean sources into the book appendix."""
from collections import Counter
from pathlib import Path
import re

BOOK = Path(__file__).resolve().parent
CHAPTERS = BOOK / "chapters"
SYMBOLS = {
    "∂": r"\partial",
    "\\": r"\setminus",
    "ᶜ": r"{}^{c}",
    "ᵢ": r"{}_i", "ₗ": r"{}_l", "⁅": r"[\mkern-2mu[", "⁆": r"]\mkern-2mu]",
    "∏": r"\textstyle\prod",
    "↦": r"\mapsto", "ζ": r"\zeta",
    "Ω": r"\Omega",
    "≥": r"\ge",
    "𝐃": r"\mathbf{D}", "ₙ": r"{}_n",
    "α": r"\alpha", "⦃": r"\{\mkern-5mu\{", "⦄": r"\}\mkern-5mu\}",
    "ᵐ": r"{}^m", "₀": r"{}_0", "⊕": r"\oplus",
    "∫": r"\textstyle\int",
    "≃": r"\simeq",
    "β": r"\beta", "⟪": r"\langle\!\langle", "⟫": r"\rangle\!\rangle",
    "∘": r"\circ", "κ": r"\kappa", "χ": r"\chi", "δ": r"\delta", "σ": r"\sigma",
    "∅": r"\emptyset", "⊆": r"\subseteq",
    "𝕜": r"\Bbbk", "⨅": r"\inf", "⨆": r"\sup",
    "ι": r"\iota", "γ": r"\gamma", "μ": r"\mu", "ν": r"\nu",
    "⬝": r"\cdot",
    "ℝ": r"\mathbb{R}", "ℂ": r"\mathbb{C}", "𝓝": r"\mathcal{N}",
    "∀": r"\forall", "∑": r"\textstyle\sum", "•": r"\bullet", "ᵥ": r"{}_v",
    "π": r"\pi", "ψ": r"\psi", "τ": r"\tau", "η": r"\eta",
    "∧": r"\land", "≤": r"\le", "≠": r"\ne", "↔": r"\leftrightarrow",
    "→": r"\to", "₁": r"{}_1", "₂": r"{}_2", "₃": r"{}_3",
    "∃": r"\exists", "ᶠ": r"{}^f", "∈": r"\in", "¬": r"\neg",
    "√": r"\surd", "θ": r"\theta", "ω": r"\omega", "φ": r"\varphi",
    "ℤ": r"\mathbb{Z}", "ℕ": r"\mathbb{N}", "Φ": r"\Phi", "⊤": r"\top",
    "∉": r"\notin", "Γ": r"\Gamma", "∨": r"\lor", "↑": r"\uparrow",
    "⟨": r"\langle", "⟩": r"\rangle", "‖": r"\Vert",
    "Δ": r"\Delta", "ε": r"\varepsilon", "ρ": r"\rho",
    "×": r"\times", "ᴴ": r"{}^{\mathrm H}", "ᵀ": r"{}^{\mathrm T}",
    "⇑": r"\Uparrow", "ξ": r"\xi", "Ψ": r"\Psi",
    "⁻": r"{}^{-}", "¹": r"{}^1",
}
ESCAPES = {"^": r"\textasciicircum{}", "_": r"\_", "{": r"\{", "}": r"\}"}


def typeset(line):
    """Preserve indentation and use the book's math fonts for Lean's symbols."""
    def tex(c):
        if c in SYMBOLS:
            return "$" + SYMBOLS[c] + "$"
        if not c.isascii() or c in r"\$#&%~":
            raise ValueError(f"Missing TeX rendering for {c!r} in {line}")
        return ESCAPES.get(c, c)

    indent = len(line) - len(line.lstrip())
    content = rf"\hspace*{{{indent * .525:g}em}}" + "".join(map(tex, line.strip()))
    return rf"\leanline{{{content}}}"


def statement(match):
    module, name, key = match.groups()
    path = module + ".lean"
    source = (BOOK.parent / path).read_text()
    starts = list(re.finditer(rf"^(?:theorem|lemma) {re.escape(name)}(?=\s|:)", source, re.M))
    if len(starts) != 1:
        raise ValueError(f"Expected exactly one theorem {name} in {path}")
    start = starts[0].start()
    # A default argument may also end a line with := (e.g. fundamentalGap).
    # Only a top-level assignment can start the proof.
    block = re.match(r"[^\n]+(?:\n +[^\n]+)*", source[start:])[0]
    # A direct proof term may also start on the same line (e.g. iterate H A ...).
    # In a type containing a top-level let, its binding precedes the proof.
    for candidate in re.finditer(r" :=", block):
        line = block[block.rfind("\n", 0, candidate.start()) + 1:candidate.start()]
        if re.search(r"\blet\s+[^;]*$", line):
            continue
        header = block[:candidate.start()]
        if all(header.count(a) == header.count(b) for a, b in ("()", "[]", "{}", "⟨⟩")):
            break
    else:
        raise ValueError(f"Cannot extract the statement of {name} in {path}")
    lines = header.splitlines()
    code = r"\par ".join(map(typeset, lines))
    number = source.count("\n", 0, start) + 1
    return rf"\entry{{{key or name}}}{{{path}}}{{{number}}}{{{code}}}"


def main():
    template = (CHAPTERS / "lean.tex").read_text()
    entries = re.compile(r"\\statement\{([\w/]+)\}\{(\w+(?:\.\w+)*)\}(?:\[(\w+)\])?")
    targets = Counter(key or name for _, name, key in entries.findall(template))
    links = Counter(key for chapter in CHAPTERS.glob("*.tex")
                    for key in re.findall(r"\\lean\{(\w+)\}", chapter.read_text()))
    for key in targets.keys() | links.keys():
        if targets[key] != 1 or links[key] != 1:
            raise ValueError(f"{key} has {targets[key]} statements and {links[key]} links")
    (BOOK / "lean-statements.tex").write_text(entries.sub(statement, template))


if __name__ == "__main__":
    main()
