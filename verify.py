"""Offline checks for Erdős 332. Run from the checkout with lake env python3 verify.py."""
from hashlib import sha256
from pathlib import Path
import json
import re
import subprocess
import sys

allowed = {"Classical.choice", "propext", "Quot.sound"}
targets = ['Erdos332.erdos_332_exact', 'Erdos332.erdos_332', 'Erdos332.erdos_332_common', 'Erdos332.erdos_332_cost', 'Erdos332.erdos_332_coverage', 'Erdos332.erdos_332_unbounded', 'Erdos332.erdos_332_catalogue', 'Erdos332.erdos_332_uniform', 'Erdos332.erdos_332_simultaneous', 'Erdos332.erdos_332_strict', 'Erdos332.erdos_332_all_samples']


def require(ok, reason):
    if not ok:
        raise SystemExit(str(reason))


def check_sources():
    src = {}
    for record in Path("SHA256SUMS").read_text().splitlines():
        digest, name = record.split("  ", 1)
        p = Path(name)
        require(not p.is_absolute() and ".." not in p.parts and not p.is_symlink(), name)
        require(sha256(p.read_bytes()).hexdigest() == digest, name)
        if p.suffix == ".lean":
            src[name] = p.read_text()
    actual = {str(f) for f in Path(".").rglob("*.lean")
              if ".lake" not in f.parts and ".git" not in f.parts}
    require(len(src) == 3 and set(src) == actual, "Lean source inventory mismatch")
    cfg = json.loads(Path("comparator.json").read_text())
    require(cfg["theorem_names"] == targets and not cfg.get("definition_names")
            and set(cfg["permitted_axioms"]) == allowed, "Unexpected comparison")
    challenge = src["Challenge.lean"]
    solution = src["Solution.lean"]
    require(len(challenge.splitlines()) <= 300 and len(challenge.encode()) <= 32768,
            "Challenge size")
    require(challenge.count("sorry") == 11 and challenge.endswith("  sorry\n\nend\nend Erdos332\n"),
            "Exactly eleven isolated Challenge statements may have placeholders")
    for target in targets:
        beginning = "theorem " + target.split(".")[-1] + " "
        def heading(body):
            return body[body.index(beginning):].split(" := by", 1)[0].strip()
        require(heading(challenge) == heading(solution), "Target mismatch in " + target)
    def shared(text):
        start = text.index("@[expose] public section")
        end = text.index("end Probe\nopen Probe",start) + len("end Probe\nopen Probe")
        return text[start:end]
    require(shared(challenge) == shared(solution), "Shared definitions differ")
    fc = Path("reference/332.lean.txt").read_text()
    require(sha256(fc.encode()).hexdigest() ==
            "e94aecc3ce051a3caba3e50a1d4496932d2b791b6ac295302daa9d5756f7ea2a",
            "Changed Formal Conjectures snapshot")

    def between(s, t):
        start = fc.index(s)
        return fc[start:fc.index(t, start)].strip()

    for original in (
        between("noncomputable def D_A", "/--"),
        between("def HasBoundedGaps", "def erdos_332.answer"),
        between("theorem erdos_332 (A", "  sorry")):
        require(challenge.count(original) == solution.count(original) == 1, "Changed FC source")
    print("PASS original D_A, HasBoundedGaps, main signature and all additional targets")

    deps = {}
    for name, body in src.items():
        require(len(body.splitlines()) <= 10000 and re.search(r"^module\s*$", body, re.M), name)
        if name != "Challenge.lean":
            require(not re.search(r"(?m)^\s*(#eval|run_cmd|unsafe |axiom |opaque |initialize )"
                                  r"|native_decide|IO\.|Lean\.Elab|\b(sorry|admit)\b", body), name)
        imports = re.findall(r"(?m)^(?:public |private )?import (\S+)", body)
        deps[name] = [i.replace(".", "/") + ".lean" for i in imports
                      if not i.startswith("Mathlib.")]
    require(not deps["Challenge.lean"], "Local proof dependency of the Challenge")
    reached = set()

    def visit(name):
        require(name != "Challenge.lean" and name in deps, name)
        if name not in reached:
            reached.add(name)
            for imp in deps[name]:
                visit(imp)

    visit("Audit332.lean")
    require(reached == actual - {"Challenge.lean"}, "Incomplete replay closure")
    print("PASS 3 modules, 2 in the audit closure, separate comparison target")


def check_reports():
    passed = []
    for module, count in (("Audit332", 35),):
        cmd = ["lean", "-j1", "-s65520", "-DwarningAsError=true", "-E", "hasSorry",
               module + ".lean"]
        result = subprocess.run(cmd, check=True, text=True, stdout=subprocess.PIPE)
        print(result.stdout, end="")
        rows = result.stdout.splitlines()
        require(len(rows) == count, (module, len(rows), count))
        for row in rows:
            match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", row)
            require(match and set(match.group(2).split(", ")) <= allowed, row)
            passed.append(match.group(1))
    require(len(set(passed)) == 35 and set(targets) <= set(passed), "Missing axiom report")
    print("PASS 35 reports using only propext, Classical.choice and Quot.sound")


if __name__ == "__main__":
    require(sys.argv[1:] in ([], ["--sources"]), "Optional flag: --sources")
    check_sources()
    if not sys.argv[1:]:
        check_reports()
