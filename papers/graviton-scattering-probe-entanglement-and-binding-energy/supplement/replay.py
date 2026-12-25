"""Run the published Julia examples from a fresh, temporary working tree."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import re
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
FLAGS = ["--startup-file=no", "--history-file=no", "--compiled-modules=existing",
         "--check-bounds=yes", "-t1", "-O1"]


def prepare(work):
    """Copy the two bundles, the four standalone programs and the inline examples."""
    for name in ("controls", "wave-controls"):
        with ZipFile(HERE / (name + ".zip")) as z:
            z.extractall(work / name)
    bulk = work / "controls" / "113-bulk-tensors"
    waves = work / "wave-controls" / "113-bulk-tensors"
    doc = (HERE / "README.md").read_text(encoding="utf-8")
    table = re.findall(r"^\| \x60([a-z_]+_check)\.jl\x60 \| ([0-9,]+) \| R\d+", doc, re.M)
    expected = {stem: int(n.replace(",", "")) for stem, n in table}
    files = [bulk / (stem + ".jl") for stem in expected]
    files.extend(waves / (stem + "_check.jl") for stem in
                 ("past_clamp", "counting_grid", "response_release"))
    for src in sorted(HERE.glob("*.jl")):
        (work / src.name).write_bytes(src.read_bytes())
        files.append(work / src.name)
    blocks = re.findall(r"^(~~~|\x60{3})julia\n(.*?)^\1\s*$", doc, re.M | re.S)
    for i, (_, program) in enumerate(blocks):
        if "programs = [" in program:
            continue  # Manual drivers would run subsets of the archive again.
        target = bulk / f"inline{i:02}.jl"
        if target.exists():
            raise ValueError(f"Duplicate source {target.name}")
        target.write_text(program, encoding="utf-8")
        files.append(target)
    tests = {file.stem: file for file in files}
    if (len(expected), len(blocks), len(files), len(tests)) != (98, 48, 150, 150):
        raise ValueError("Unexpected control inventory. Use the complete pinned supplement.")
    if not all(file.is_file() for file in files):
        raise FileNotFoundError("Missing control source")
    expected["inline33"] = 182
    return tests, expected


def run(file, julia, expected):
    env = dict(os.environ, JULIA_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1",
               OMP_NUM_THREADS="1", JULIA_COLORS="no")
    proc = subprocess.run([julia, *FLAGS, file.name], cwd=file.parent, env=env,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    # Julia switches from seconds to e.g. 1m14.0s for longer test sets.
    rows = re.findall(rb"\|[ \t]+(\d+)[ \t]+(\d+)[ \t]+\S+s[ \t]*\r?$", proc.stdout, re.M)
    count = sum(int(n) for n, _ in rows)
    if (proc.returncode or not rows or len(rows) != proc.stdout.count(b"Test Summary:")
            or any(n != total for n, total in rows)
            or count != expected.get(file.stem, count)):
        raise RuntimeError(f"{file.name} failed or changed count\n"
                           + proc.stdout.decode("utf-8", errors="replace"))
    print(f"{file.stem}: {count}", flush=True)
    return count


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--julia", default="julia", help="Julia executable (tested with 1.12.3)")
    cli.add_argument("--jobs", default=1, type=int, help="parallel Julia processes")
    cli.add_argument("--only", help="one program stem, e.g. inline33 for the Bell estimate")
    args = cli.parse_args()
    if args.jobs < 1:
        cli.error("Use a positive number of jobs")
    julia = str(Path(args.julia).resolve()) if Path(args.julia).is_file() else args.julia
    subprocess.run([julia, "--version"], check=True)
    with TemporaryDirectory() as tmp:
        tests, expected = prepare(Path(tmp))
        if args.only and args.only not in tests:
            cli.error("Unknown program name")
        files = [tests[args.only]] if args.only else list(tests.values())
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            total = sum(pool.map(lambda file: run(file, julia, expected), files))
        if not args.only and total != 101_915:
            raise RuntimeError(f"Unexpected assertion count {total}")
        unit = "program" if len(files) == 1 else "programs"
        print(f"{len(files)} {unit}, {total} assertions including repeats")


if __name__ == "__main__":
    main()
