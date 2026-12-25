"""Derive both reading copies from the complete Tectonic PDF. Requires PyMuPDF."""
from pathlib import Path
import sys

import pymupdf as pdf


def reading_copies(source):
    book = pdf.open(source)
    toc = book.get_toc(simple=False)
    starts = {title: page - 1 for level, title, page, _ in toc if level == 1}
    split = starts["Technical supplement and proof routes"]
    refs = starts["References"]
    assert 0 < split < refs < len(book)
    files = [source.with_name(f"{source.stem}-{suffix}.pdf")
             for suffix in ("main", "technical-supplement")]
    ranges = [[(0, split), (refs, len(book))], [(split, len(book))]]
    indices = [{n: i for i, n in enumerate(n for lo, hi in group for n in range(lo, hi))}
               for group in ranges]
    names = book.resolve_names()
    for part, target in enumerate(files):
        copy = pdf.open()
        here, other = indices[part], indices[1 - part]
        meta = book.metadata
        meta["subject"] = ("Main text" if part == 0 else "Technical supplement") + " with references"
        copy.set_metadata(meta)
        for start, stop in ranges[part]:
            copy.insert_pdf(book, from_page=start, to_page=stop - 1, links=False)
        copy.set_page_labels([dict(startpage=here[n], firstpagenum=n + 1, style="D")
                              for n, _ in ranges[part]])

        # Tectonic writes named destinations in PDF coordinates. Preserve the
        # exact position even on jumps between the two files in one folder.
        for n, i in here.items():
            annotations = []
            for link in book[n].get_links():
                raw = book.xref_object(link["xref"])
                xref = copy.get_new_xref()
                copy.update_object(xref, raw)
                if link["kind"] == pdf.LINK_NAMED:
                    dest = names[link["nameddest"]]
                    k, (x, y) = dest["page"], dest["to"]
                    if k in here:
                        action = f"/S /GoTo /D [{copy.page_xref(here[k])} 0 R"
                    else:
                        sibling = pdf.get_pdf_str(files[1 - part].name)
                        action = f"/S /GoToR /F {sibling} /D [{other[k]}"
                    copy.xref_set_key(xref, "A", f"<<{action} /XYZ {x} {y} null]>>")
                elif link["kind"] != pdf.LINK_URI:
                    raise ValueError(f"Unexpected link on page {n+1}")
                annotations.append(f"{xref} 0 R")
            copy.xref_set_key(copy.page_xref(i), "Annots", "[" + " ".join(annotations) + "]")
        outline = []
        for level, title, page, dest in toc:
            if page - 1 in here:
                y = names[dest["nameddest"]]["to"][1]
                outline.append([level, title, here[page - 1] + 1, book[page - 1].rect.height - y])
        copy.set_toc(outline)
        copy.save(target, garbage=3, deflate=True)
        print(f"{target.name} ({len(copy)} pages)")
        copy.close()
    book.close()


if __name__ == "__main__":
    reading_copies(Path(sys.argv[1]).resolve())
