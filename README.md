# c26-spectral-graphs

Formalized spectral graph invariants, A2'' orbit-quotient intertwining, Foster driving-point impedance, and star-hub MSF bounds for the 26-vertex C26(D3h) fullerene graph in Lean 4 / Mathlib4.

## Modules
- `C26Spectral/GraphCore.lean`: 26-vertex C26(D3h) `SimpleGraph`, 3-regularity, A2'' quotient intertwining, cubic `nu^3 - 8*nu^2 + 16*nu - 6 = 0`, IVT root bracket `(0.48586307, 0.48586308)`, uniqueness on `[0,1]`, Ramanujan window, and L5 eigenpairs.
- `C26Spectral/FosterAndGraphInvariants.lean`: Exact A2'' resolvent inverse, North-South Foster driving-point impedance `Z_NS(u)` (integer zeros `-1, -4`, pole-zero interlacing), A1'' orthogonality, cubic discriminants, general star-hub MSF eigenratio bounds, and 39-edge Cheeger cut (`|S|=12, |dS|=6`).

## Verify Locally
```bash
lake exe cache get && lake build && lake env lean scripts/audit_axioms.lean
```

## Methodology
Proofs were developed with LLM assistance and machine-checked in Lean 4 (`v4.37.0-rc2`) using standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero `native_decide`. Human review on statement faithfulness and Mathlib idiomaticity is welcome.
