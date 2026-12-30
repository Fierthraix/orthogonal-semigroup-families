"""Validate the actual output of Lean's #print axioms."""
import re, sys
from pathlib import Path

requested = re.findall(r"^#print axioms (\S+)", Path("Audit.lean").read_text(), re.M)
log = Path(sys.argv[1]).read_text()
seen = []
for match in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log):
    name, axioms = match.groups()
    seen.append(name)
    if axioms:
        unexpected = set(re.split(r",\s*", axioms.strip())) - {"propext", "Quot.sound", "Classical.choice"}
        if unexpected:
            raise SystemExit(f"Unexpected dependencies in {name}: {unexpected}")
if not requested or seen != requested:
    raise SystemExit(f"Incomplete audit. Requested {requested}, received {seen}.")
print(f"Checked {len(seen)} declarations.")