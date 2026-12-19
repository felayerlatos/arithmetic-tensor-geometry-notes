"""Build the optional single-volume PDF; not needed for mathematical checks.
Tested with pypdf 6.21.4 and reportlab 4.4.9. No external font files.
"""
from io import BytesIO
from pathlib import Path
from argparse import ArgumentParser
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from pypdf import PdfReader, PdfWriter
from pypdf.annotations import Link
from pypdf.generic import Fit

ROOT = Path(__file__).resolve().parent
REPO = "https://github.com/felayerlatos/arithmetic-tensor-geometry-notes/tree/sketches-v1.0/sketches"
BOOKS = [
    ("one-bit/Budget", "One bit less", "One-way communication with errors"),
    ("agreement/Agreement", "The three-quarter threshold", "Approximate quadratic answers"),
    ("agreement/Transfer", "A finite template for cheap predictions", "Five-bit supplement"),
    ("communication/Communication", "The price of a quadratic answer", "Promise versus extension"),
    ("moment/Moment", "How many bits force a quadratic shadow?", "Finite rings and unrestricted degree"),
    ("shift/Shift", "When random measurements stop working", "Random binary rows with margins"),
    ("cyclic/Cyclic", "Half the shifts", "Consecutive cyclic channels"),
    ("xor-shadow/Shadow", "Five spare squares for a prescribed XOR parity", "Independent finite problem"),
]
W, H = 612, 792
ink = "#102F3C"
teal = "#006A65"
red = "#A8462B"
muted = "#455E6A"
rule = "#CAD7D6"
paper = "#FFFEFA"


def front(start):
    """Return two front pages and zero-based links to the articles."""
    buf = BytesIO()
    c = canvas.Canvas(buf, pagesize=(W, H), invariant=1)
    links = []

    def text(x, y, s, font="Helvetica", size=11, col=ink, right=False):
        c.setFillColor(HexColor(col))
        c.setFont(font, size)
        width = c.stringWidth(s, font, size)
        assert (x-width if right else x) >= 36 and (x if right else x+width) <= 576, s
        (c.drawRightString if right else c.drawString)(x, y, s)

    def bar(y):
        c.setLineWidth(.55)
        c.setStrokeColor(HexColor(rule))
        c.line(50, y, 562, y)

    def box(x, y, w, h, color):
        c.setFillColor(HexColor(color))
        c.rect(x, y, w, h, stroke=0, fill=1)

    def base(n, label):
        box(0, 0, W, H, paper)
        box(50, 732, 12, 12, teal)
        text(70, 734, "MATHWORKBENCH    /    "+label, "Helvetica-Bold", 9, teal)
        text(562, 734, "19  DEC  2026      /      1.0", "Helvetica-Bold", 9, muted, True)
        bar(719)
        bar(57)
        text(50, 37, "felayerlatos    /    AI-assisted working papers    /    Not peer reviewed",
             "Helvetica", 9, muted)
        text(562, 37, str(n).zfill(2), "Helvetica-Bold", 10, teal, True)

    base(1, "RESEARCH READER")
    text(50, 664, "Quadratic answers", "Times-Bold", 44)
    text(50, 627, "at finite precision", "Times-Roman", 40, teal)
    text(50, 589, "How often can a cheap sketch be right?  How much does one fewer bit cost?",
         "Times-Italic", 14)
    text(50, 561, "Eight papers on sums of squares, approximation and communication.",
         "Helvetica", 11, muted)
    text(50, 518, "CONTENTS     /     SELECT A TITLE", "Helvetica-Bold", 9, teal)
    text(562, 518, "PDF PAGE", "Helvetica-Bold", 9, muted, True)
    for i, (path, title, subtitle) in enumerate(BOOKS):
        y = 485-50*i
        bar(y+21)
        text(50, y, str(i+1).zfill(2), "Helvetica-Bold", 10, red if i==0 else teal)
        text(85, y, title, "Times-Bold", 14)
        text(85, y-15, subtitle, "Helvetica", 9.5, muted)
        dest = start[Path(path).stem]
        text(562, y-3, str(dest+1), "Helvetica-Bold", 12, ink, True)
        links.append((0, (44, y-22, 564, y+16), dest))
    bar(105)
    text(50, 82, "Reading guide and code", "Helvetica-Bold", 10, teal)
    text(562, 82, "2", "Helvetica-Bold", 11, teal, True)
    links.append((0, (45, 70, 565, 100), 1))
    c.showPage()

    base(2, "READING GUIDE")
    text(50, 665, "Three questions, three baselines", "Times-Bold", 29)
    text(50, 638, "The same sum of squares is used throughout. The information available changes.",
         "Helvetica", 11, muted)

    def block(y, tag, title, lines, dest, page=1):
        bar(y+18)
        text(50, y, tag, "Helvetica-Bold", 9, teal)
        number = start[dest]+page
        text(562, y, "OPEN    /    "+str(number), "Helvetica-Bold", 9, red, True)
        links.append((1,(46,y-37,564,y+14),number-1))
        text(50, y-28, title, "Times-Bold", 18)
        for j, s in enumerate(lines):
            text(50, y-52-16*j, s, "Helvetica", 10.6)

    block(587, "01     /     THE MESSAGE", "Can Bob get away with one bit less?", [
        "Fix a quadratic answer on all inputs. Alice and Bob have independent uniform shares.",
        "For a one-way protocol, saving one bit from that answer's exact cost forces asymptotic",
        "error at least 1/6 on its highest bit. A family reaches this bound by merging quartets.",
        "The finite proof of the merging inequality is in Budget.lean; the Fourier input is on paper."
    ], "Budget", 2)
    block(442, "02     /     THE SKETCH", "How often can a small quadratic sketch be right?", [
        "Draw two independent uniform factors. Give the decoder measurements of their outer",
        "product, not the factors. At three, four and five bits the limiting high-bit thresholds are",
        "3/4, 21/32 and 37/64. At five bits, separate fits to the four parity classes overestimate",
        "the optimum. A common quadratic rule cannot choose those fits independently."
    ], "Transfer", 7)
    block(297, "03     /     THE PROMISE", "Does the answer have to work off the promise?", [
        "Modulo eight an outer-product promise alone admits linear communication. Requiring",
        "a single quadratic extension on the whole domain changes the exponent to the square",
        "root of two. This is a restriction on the function, not on the protocol. The geometric",
        "comparison is a cited input, not a theorem checked by the included Lean files."
    ], "Communication")
    bar(177)
    text(50, 155, "SOURCE AND REPLAY", "Helvetica-Bold", 9, teal)
    text(50, 132, "Open the versioned source, Lean scripts and finite experiments", "Helvetica-Bold", 11, teal)
    links.append((1, (45, 122, 542, 149), REPO))
    text(50, 105, "Each article keeps its own printed page numbers. Use the PDF outline to jump between", "Helvetica", 10, muted)
    text(50, 90, "sections. The source package distinguishes fresh checks from saved replay reports.", "Helvetica", 10, muted)
    c.showPage()
    c.save()
    return PdfReader(BytesIO(buf.getvalue())), links


def build(out):
    papers = [(Path(path).stem, name, PdfReader(ROOT/(path+".pdf"))) for path, name, _ in BOOKS]
    start = {}
    n = 2
    for stem, _, reader in papers:
        start[stem] = n
        n += len(reader.pages)
    cover, links = front(start)
    writer = PdfWriter()
    writer.add_metadata({"/Title": "Quadratic answers at finite precision",
                         "/Author": "felayerlatos", "/Subject": "Research reader, 19 December 2026"})
    for page in cover.pages:
        writer.add_page(page)
    writer.add_outline_item("Contents", 0)
    writer.add_outline_item("Reading guide", 1)

    # Each article has its own namespace of LaTeX destinations. Resolve them
    # *before* merging, so e.g. section.1 never points into a different paper.
    for stem, name, reader in papers:
        offset = start[stem]
        named = reader.named_destinations
        for i, page in enumerate(reader.pages):
            writer.add_page(page, excluded_keys=["/Annots"])
            for ref in page.get("/Annots", []):
                a = ref.get_object()
                assert a["/Subtype"] == "/Link"
                action = a["/A"]
                kind = action["/S"]
                if kind == "/GoTo":
                    target = offset + reader.get_destination_page_number(named[action["/D"]])
                elif kind == "/GoToR":
                    target = start[Path(action["/F"]).stem] + int(action["/D"][0])
                else:
                    assert kind == "/URI" and action["/URI"].startswith("https://")
                    target = str(action["/URI"])
                links.append((offset+i, tuple(float(x) for x in a["/Rect"]), target))
        parent = writer.add_outline_item(name, offset, is_open=False)

        def outline(lst, root):
            last = root
            for dest in lst:
                if isinstance(dest, list):
                    outline(dest, last)
                else:
                    idx = offset + reader.get_destination_page_number(dest)
                    last = writer.add_outline_item(dest.title, idx, parent=root)
        outline(reader.outline, parent)
    for source, rect, target in links:
        link = (Link(rect=rect, target_page_index=target, fit=Fit.fit())
                if isinstance(target, int) else Link(rect=rect, url=target))
        writer.add_annotation(source, link)
    writer.write(out)
    merged = PdfReader(out)
    assert len(merged.pages) == n
    assert sum(len(p.get("/Annots", [])) for p in merged.pages) == len(links)
    ix = [0]*n
    for source, _, target in links:
        obj = merged.pages[source]["/Annots"][ix[source]].get_object()
        ix[source] += 1
        if isinstance(target, int):
            assert obj["/Dest"][0].idnum == merged.pages[target].indirect_reference.idnum
        else:
            assert obj["/A"]["/URI"] == target
    for stem, _, reader in papers:
        for i, original in enumerate(reader.pages):
            copy = merged.pages[start[stem]+i]
            assert copy.get_contents().get_data() == original.get_contents().get_data()
    print(f"{n} pages, {len(links)} links, all article page streams matched.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="a new PDF file, outside the paper directories")
    target = parser.parse_args().output
    if target.suffix.lower() != ".pdf" or target.exists():
        parser.error("select a new .pdf path")
    build(target)
