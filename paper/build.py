"""Build the English preprint. Run python3 paper/build.py from the root."""

import argparse
from io import BytesIO
from pathlib import Path

from pypdf import PdfReader, PdfWriter
from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas
import typst


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
OUT = ROOT / "output" / "pdf" / "goss-square-bound.pdf"
TITLE = "The square bound for fixed-length progression discrepancy"
AUTHOR = "Alejandro Perez-Valseca"


def furniture(pages, size):
    """Produce the running heads and folios directly in PDF coordinates."""
    buffer = BytesIO()
    w, h = size
    margin = 72
    c = Canvas(buffer, pagesize=size, invariant=1, pageCompression=1)
    c.setTitle(TITLE)
    c.setAuthor(AUTHOR)
    for i in range(1, pages + 1):
        c.setStrokeColor(HexColor("#A4B8BA"))
        c.setLineWidth(0.45)
        c.line(margin, 43, w-margin, 43)
        c.setFillColor(HexColor("#315B60"))
        c.setFont("Helvetica", 8.3)
        c.drawString(margin, 28, "Alejandro Perez-Valseca")
        c.drawRightString(w-margin, 28, f"{i}   /   {pages}")
        if i > 1:
            c.setFillColor(HexColor("#395B60"))
            c.setFont("Helvetica", 8.3)
            c.drawString(margin, h-33, "FIXED-LENGTH PROGRESSION DISCREPANCY")
            c.drawRightString(w-margin, h-33, "22 DECEMBER 2026")
            c.line(margin, h-41, w-margin, h-41)
        c.showPage()
    c.save()
    return PdfReader(buffer)


def build():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--body", action="store_true", help="save just the typeset article")
    args = parser.parse_args()
    body = typst.compile(str(HERE / "square.typ"), root=str(HERE),
                         ignore_system_fonts=True, timestamp=1797969600, pdf_tags=False)
    reader = PdfReader(BytesIO(body))
    # There is one section per page. A changed font or line break must not
    # silently move a heading or leave an overflow page in the final PDF.
    if len(reader.pages) != 30 or len(reader.outline) != len(reader.pages):
        raise ValueError("Check section breaks in square.typ")
    for i, bookmark in enumerate(reader.outline):
        if (reader.get_destination_page_number(bookmark) != i
                or not bookmark.title.startswith(f"{i+1}. ")):
            raise ValueError(f"Check the placement of section {i+1}")
    if args.body:
        dst = ROOT / "tmp" / "pdfs" / "body.pdf"
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(body)
        print(len(reader.pages), "pages", dst)
        return
    page = reader.pages[0].mediabox
    layers = furniture(len(reader.pages), (float(page.width), float(page.height)))
    result = PdfWriter(clone_from=reader)
    for p, frame in zip(result.pages, layers.pages, strict=True):
        p.merge_page(frame, over=True)
        p.compress_content_streams()
    result.add_metadata({"/Title": TITLE, "/Author": AUTHOR,
                         "/Subject": "A computer-assisted proof of Goss's conjecture",
                         "/Keywords": "arithmetic progressions, discrepancy, Erdos 176"})
    OUT.parent.mkdir(exist_ok=True, parents=True)
    with OUT.open("wb") as stream:
        result.write(stream)
    print(len(result.pages), "pages", OUT)


if __name__ == "__main__":
    build()
