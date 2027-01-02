# Palomar Registry `v0.4` Verification Bundle (`CollatzAnalytic`)

This directory accompanies [../formalization.yaml](../formalization.yaml) to enable one-command mechanical verification of the complete `H014`--`H022` 11-Wall (`W1`--`W11`) `q >= 5` generalized Krasikov--Lagarias formalization (`20` compiled `CollatzAnalytic` modules total, `41,740` lines, `1,192` public + `56` private proved theorems/lemmas, `0` `sorry`, `0` warnings).

## Files

- [../formalization.yaml](../formalization.yaml) -- Official Palomar Registry `v0.4` metadata and paper-to-Lean alignment manifest (`sorry_count: 0`, `sorry_in_definitions: 0`, `axioms: [propext, Classical.choice, Quot.sound]`).
- [comparator.json](comparator.json) -- List of `50` headline audited `CollatzAnalytic.*` theorems spanning `H014`--`H022` and the permitted axiom set (`propext`, `Quot.sound`, `Classical.choice`).
- [AxiomsAudit.lean](AxiomsAudit.lean) -- Standalone Lean 4 script printing `#print axioms` for every theorem listed in `comparator.json`.

## Mechanical Verification Commands

```bash
# 1. Full Lake build (6,487 jobs, 0 errors, 0 warnings)
lake --dir formal_mathlib build CollatzAnalytic

# 2. Verify zero forbidden tokens across the entire package
! rg -n "\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b" \
    formal_mathlib/CollatzAnalytic/ formal_mathlib/CollatzAnalytic.lean

# 3. Run the standalone 50-theorem Palomar axiom audit
lake --dir formal_mathlib env lean formal_mathlib/palomar/AxiomsAudit.lean
```

Every output line from step 3 depends strictly on a subset of `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms).
