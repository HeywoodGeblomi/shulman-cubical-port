#!/usr/bin/env python3
"""Render the shulman-cubical-port v0.1.1 technical one-pager (ReportLab, US Letter), then the 300 DPI PNG.

    python3 make_onepagers.py

Writes, in the repository root:
    shulman-cubical-port-one-pager-v0.1.1.pdf / .png

Every statement on the page comes from the committed README.md, SETUP.md, RELATED.md,
src/SortSpec/README.md or the module sources. The PNG step needs pdftoppm (poppler-utils)
and stamps 300 DPI. A-tier release: technical one-pager only, no CDPS page.
"""
import shutil
import subprocess
from pathlib import Path

from reportlab.lib.pagesizes import letter
from reportlab.pdfgen import canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib import colors

pdfmetrics.registerFont(TTFont("DejaVu", "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf"))
pdfmetrics.registerFont(TTFont("DejaVu-Bold", "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf"))

ROOT = Path(__file__).resolve().parent
W, H = letter
LM, RM = 46, W - 46

INK = colors.HexColor("#111111")
MUT = colors.HexColor("#555555")
ACC = colors.HexColor("#0b3d91")
GOOD = colors.HexColor("#1b7f3b")
HEADBG = colors.HexColor("#e8eef8")
LINE = colors.HexColor("#bbbbbb")


class Page:
    def __init__(self, out, title):
        self.c = canvas.Canvas(str(out), pagesize=letter)
        self.c.setTitle(title)
        self.c.setAuthor("Heywood Geblomi")
        self.y = H - 44

    def header(self, kicker, title, subtitle, byline):
        c = self.c
        y = self.y
        c.setFillColor(MUT); c.setFont("DejaVu-Bold", 8)
        c.drawString(LM, y, kicker)
        y -= 26
        c.setFillColor(INK); c.setFont("DejaVu-Bold", 22)
        c.drawString(LM, y, title)
        y -= 17
        c.setFillColor(ACC); c.setFont("DejaVu-Bold", 11.5)
        c.drawString(LM, y, subtitle)
        y -= 14
        c.setFillColor(MUT); c.setFont("DejaVu", 9)
        c.drawString(LM, y, byline)
        y -= 10
        c.setStrokeColor(INK); c.setLineWidth(1); c.line(LM, y, RM, y)
        self.y = y

    def para(self, text, size=9, leading=11.6, font="DejaVu", color=INK, indent=0):
        c = self.c
        y = self.y
        c.setFont(font, size); c.setFillColor(color)
        line = ""
        for w in text.split():
            t = (line + " " + w).strip()
            if c.stringWidth(t, font, size) > RM - LM - indent:
                c.drawString(LM + indent, y, line); y -= leading; line = w
            else:
                line = t
        if line:
            c.drawString(LM + indent, y, line); y -= leading
        self.y = y
        return y

    def head(self, text):
        c = self.c
        y = self.y - 6
        c.setFillColor(ACC); c.setFont("DejaVu-Bold", 11)
        c.drawString(LM, y, text)
        self.y = y - 13

    def bullets(self, items, size=8.6, leading=10.9):
        for label, text in items:
            self.bullet(label, text, size, leading)
            self.y -= 1.0

    def bullet(self, label, text, size, leading):
        c = self.c
        c.setFillColor(ACC); c.setFont("DejaVu-Bold", size)
        c.drawString(LM + 2, self.y, "\u2022")
        indent = 12
        words = []
        if label:
            words.append(("b", label))
        for w in text.split():
            words.append(("n", w))
        avail = RM - LM - indent

        def width(parts):
            tot = 0
            for i, (k, w) in enumerate(parts):
                f = "DejaVu-Bold" if k == "b" else "DejaVu"
                tot += c.stringWidth(w, f, size)
                if i:
                    tot += c.stringWidth(" ", "DejaVu", size)
            return tot

        def draw(parts, y):
            x = LM + indent
            for i, (k, w) in enumerate(parts):
                if i:
                    x += c.stringWidth(" ", "DejaVu", size)
                f = "DejaVu-Bold" if k == "b" else "DejaVu"
                c.setFont(f, size)
                c.setFillColor(INK)
                c.drawString(x, y, w)
                x += c.stringWidth(w, f, size)

        line = []
        for wd in words:
            if line and width(line + [wd]) > avail:
                draw(line, self.y); self.y -= leading; line = [wd]
            else:
                line.append(wd)
        if line:
            draw(line, self.y); self.y -= leading

    def table(self, cols, hdr, rows, rh=15, size=8.3):
        c = self.c
        y = self.y
        top = y + 4
        c.setFillColor(HEADBG); c.rect(LM, y - 4, RM - LM, rh, stroke=0, fill=1)
        c.setFillColor(INK); c.setFont("DejaVu-Bold", size)
        for x, h in zip(cols, hdr):
            c.drawString(x + 3, y, h)
        y -= rh
        for r in rows:
            for i, (x, val) in enumerate(zip(cols, r)):
                c.setFillColor(GOOD if (i == len(r) - 1 and val == "clean") else INK)
                c.setFont("DejaVu-Bold" if i in (0, len(r) - 1) else "DejaVu", size)
                c.drawString(x + 3, y, val)
            c.setStrokeColor(LINE); c.setLineWidth(0.4); c.line(LM, y - 4, RM, y - 4)
            y -= rh
        c.setStrokeColor(LINE); c.line(LM, top, RM, top)
        self.y = y - 2

    def footer(self, left, right):
        c = self.c
        y = self.y - 5
        c.setStrokeColor(LINE); c.line(LM, y, RM, y)
        y -= 11
        c.setFillColor(MUT); c.setFont("DejaVu", 7.5)
        c.drawString(LM, y, left)
        c.drawRightString(RM, y, right)
        self.y = y

    def save(self):
        print(self.c._filename, "bottom y =", round(self.y, 1))
        self.c.showPage(); self.c.save()


def stat_cards(p, items, h=62):
    c = p.c
    y = p.y
    gap = 10
    w = (RM - LM - gap * (len(items) - 1)) / len(items)
    for k, (big, l1, l2, col) in enumerate(items):
        x = LM + k * (w + gap)
        c.setFillColor(colors.HexColor("#f3f6fb")); c.rect(x, y - h, w, h, stroke=0, fill=1)
        c.setFillColor(col); c.rect(x, y - h, 4, h, stroke=0, fill=1)
        c.setFont("DejaVu-Bold", 22); c.drawString(x + 14, y - 27, big)
        c.setFillColor(INK); c.setFont("DejaVu", 8.0)
        c.drawString(x + 14, y - 41, l1)
        c.drawString(x + 14, y - 52, l2)
    p.y = y - h - 9


def main_page():
    out = ROOT / "shulman-cubical-port-one-pager-v0.1.1.pdf"
    p = Page(out, "shulman-cubical-port v0.1.1: Shulman's idempotents, three results in Cubical Agda")
    p.header(
        "SHULMAN-CUBICAL-PORT  /  v0.1.1  /  CUBICAL AGDA",
        "SHULMAN'S IDEMPOTENTS IN CUBICAL AGDA",
        "Three results from Idempotents in intensional type theory, checked with --safe.",
        "Heywood Geblomi  |  January 1, 2027  |  v0.1.1  |  Agda 2.8.0.2, agda/cubical v0.9",
    )
    p.y -= 14
    stat_cards(p, [
        ("3 / 3", "targets clean: Theorems 3.7, 5.3, 4.6", "no holes; none excluded from --safe", GOOD),
        ("0", "postulates in the clean modules", "univalence is a theorem, not an axiom", ACC),
        ("6 / 6", "negative controls rejected", "each for its expected error", ACC),
    ])
    p.para("shulman-cubical-port is a Cubical Agda port of M. Shulman, Idempotents in intensional type theory "
           "(LMCS 12(3:9), 2016, arXiv:1507.03634). It depends only on agda/cubical v0.9. Every .agda file begins "
           "with {-# OPTIONS --cubical --safe --guardedness #-}. The guardedness flag is needed because cubical-0.9 "
           "is compiled with it, and it is compatible with --safe.")

    p.head("The three targets")
    p.table(
        [LM, LM + 330, LM + 418, LM + 480],
        ["statement", "paper", "where", "status"],
        [
            ("Every pre-idempotent on an hSet splits", "Thm 3.7", "Port/SetLevel", "clean"),
            ("Every quasi-idempotent (f, I, J) splits", "Thm 5.3", "Sequential", "clean"),
            ("f(Z) = Z + C on BAut(C) is a pre-idempotent that does not split", "Thm 4.6", "NonSplitting", "clean"),
        ],
    )

    p.head("What is proved")
    p.bullets([
        ("(1) Set level.",
         "Theorem3-7: if X is an hSet, every pre-idempotent f : X \u2192 X splits. The splitting goes through "
         "\u03a3 x. f x = x, and the coherence J is automatic on sets."),
        ("(2) Quasi-idempotents.",
         "quasiIdempotent\u2192splits: a quasi-idempotent is a pre-idempotent (f, I) together with "
         "J x : ap_f (I x) = I (f x) (Def 3.5). Every such triple splits, by the sequential-limit construction "
         "\u03a3 (a : \u2115 \u2192 X) \u03a0 n. f (a (n+1)) = a n."),
        ("(3) The counterexample.",
         "C is the Cantor space \u2115 \u2192 Bool, and X is BAut C = \u03a3 (Z : Type) \u2016 Z \u2261 C \u2016\u2081. "
         "f Z = Z \u2294 C, and the witness I\u2084\u2081 makes f a pre-idempotent. f-not-quasiIdempotent shows that no I and J "
         "exist for f, so by Lemma 3.6 f has no splitting at any universe level (Theorem4-6 \u2113'). "
         "The paper's own witness is incoherent (I\u2084\u2081-incoherent)."),
        ("How (3) is proved.",
         "The naturality square of an arbitrary I along the flip loop of f base = C + C; elements fixed by "
         "flip + id lie in the last summand; J at the basepoint (C , \u2223refl\u2223) contradicts this. No delooping of a "
         "group is used."),
        ("Hypotheses.",
         "Univalence and propositional truncation (Assumption 4.4). Univalence is a theorem in Cubical Agda, "
         "truncation is a HIT, and function extensionality is built in. Nothing is postulated."),
    ])

    p.head("Also in the repository")
    p.bullets([
        ("Classifying space.",
         "Port/BAut.agda proves paths in BAut Y \u2243 equivalences, \u03a9(BAut Y, base) \u2243 Aut Y, and connectedness. "
         "Target (3) does not need them."),
        ("Decidable-subset retract.",
         "Port/CheddarPanama.agda: an inhabited decidable subtype of a set is a retract of the ambient set, "
         "with a Fano-plane line as a worked example."),
        ("SortSpec, stages 1\u201318.",
         "A symmetry-invariant sort specification on BAut (Fin n): bin fibres as coset spaces, the Coxeter "
         "presentation and Matsumoto's theorem, the 8-puzzle (exactly half the boards are solvable), the sign as "
         "a determinant, a constructive \u03c9-cpo starter with Kleene's least fixed point, and for integer matrices "
         "det (A\u1d40) \u2261 det A and det (A \u00b7\u2098 B) \u2261 det A \u00b7 det B, with S\u2099 / A\u2099 \u2245 \u2124/2."),
        ("Negative controls.",
         "N1 wrong splitting, N2 postulate, N3 false coherence, N4 hole, N5 TERMINATING and N6 constant "
         "retraction must all be rejected, and CI checks each was rejected for its expected error."),
    ])

    p.head("Verification for this release")
    p.para("Rebuilt locally with Agda 2.8.0.2 and agda/cubical v0.9: sha256sum -c SHA256SUMS passed; the "
           "forbidden-construct scan found 0 violations in src/Port (9 files) and src/SortSpec (20 files), and "
           "flagged the planted postulate, hole and TERMINATING pragma in the negative controls; "
           "build_all.sh typechecked src/Everything.agda (exit 0); all 6 negative controls were rejected for the "
           "expected reason. GitHub CI on main at 4569e1d was green.", size=8.6, leading=10.9)

    p.head("Honest scope")
    p.para("Corollary 4.7, the independence result for MLTT, is a metatheorem and is not stated internally; the "
           "internal refutation is not-all-preIdempotents-split. The SortSpec modules do not treat the geometric "
           "side of Grassmannians or flag varieties, determinants over a general commutative ring, or domain "
           "theory beyond \u03c9-chains. Nothing in this repository has been proposed or submitted upstream. "
           "Version 0.1.1 is a packaging release: it adds this one-pager as a PDF and a 300 DPI PNG, plus Zenodo "
           "metadata. The Agda sources, the MIT license and the v0.1.0 tag are unchanged. The v0.1.0 GitHub "
           "Release has no attached assets.", size=8.5, leading=10.8)

    p.footer("README.md  |  src/SortSpec/README.md  |  github.com/HeywoodGeblomi/shulman-cubical-port", "MIT License")
    p.save()
    return out


def to_png(pdf):
    if not shutil.which("pdftoppm"):
        raise SystemExit("pdftoppm (poppler-utils) is required for the 300 DPI PNG")
    stem = pdf.parent / pdf.name[:-len(".pdf")]
    subprocess.run(["pdftoppm", "-png", "-r", "300", "-singlefile", str(pdf), str(stem)], check=True)
    png = pdf.parent / (stem.name + ".png")
    try:
        from PIL import Image
        im = Image.open(png)
        im.save(png, dpi=(300, 300))
    except ImportError:
        pass
    print("wrote", png)


if __name__ == "__main__":
    to_png(main_page())
