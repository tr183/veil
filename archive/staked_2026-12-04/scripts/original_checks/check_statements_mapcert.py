#!/usr/bin/env python3
"""Check that every declaration of MapCert_Statements.lean appears word for word in MapCert.lean.

A theorem's statement is its text up to `:= by` (the statements file proves nothing: each proof there is `sorry`);
every other declaration (def, structure, abbrev) must appear whole. Usage:
  check_statements_match.py statements/MapCert_Statements.lean StakedResponsibility/MapCert.lean
"""
import re, sys

stm, prf = (open(p).read() for p in sys.argv[1:3])
blocks = re.split(r"\n(?=(?:/--|theorem |def |noncomputable |structure |abbrev |/-!|end |section |variable |namespace ))", stm)
bad = n = 0
for b in blocks:
    b = b.rstrip()
    if not b or b.startswith(("/-!", "section", "end", "variable", "namespace", "import", "open")):
        continue
    if b.startswith("/--") and "\n" not in b.strip():
        continue
    n += 1
    key = b.split(":= by\n  sorry")[0] if ":= by\n  sorry" in b else b
    if key not in prf:
        bad += 1
        print("NOT FOUND:\n" + key[:300] + "\n")
print(f"{n} declarations, {bad} not found")
sys.exit(1 if bad else 0)
