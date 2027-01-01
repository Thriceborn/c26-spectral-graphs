# c26-spectral-graphs

![Verify Lean 4 Proofs](https://github.com/Thriceborn/c26-spectral-graphs/actions/workflows/ci.yml/badge.svg)

Formalized spectral graph invariants, $D_{3h}$ representation projectors, Foster driving-point impedance, and symmetric star-hub / pyramid graph Laplacians for the 26-vertex $C_{26}(D_{3h})$ fullerene graph in Lean 4 (`v4.37.0-rc2`) and Mathlib4.

## Modules (68 Verified Theorems, Cross-Linked)

* **`C26Spectral/GraphCore.lean` (15 theorems):** Concrete 26-vertex `SimpleGraph (Fin 26)` realization, 3-regularity, handshaking sum ($2E = 78$), $26 \to 3$ $A_2''$ orbit-quotient intertwining, characteristic cubic $\nu^3 - 8\nu^2 + 16\nu - 6 = 0$, IVT root bracket $\nu_1 \in (0.48586307, 0.48586308)$ with strict-monotonicity uniqueness on $[0, 1]$, and placement inside the 3-regular Ramanujan passband $(3 - 2\sqrt{2}, 3 + 2\sqrt{2})$.
* **`C26Spectral/D3hProjectors.lean` (20 theorems):** Explicit $D_{3h}$ ($|D_{3h}| = 12$) permutation action on `Fin 26`, adjacency invariance, commutation with $L_{26}$, Schur character orthogonality, and idempotence ($P_\Gamma^2 = P_\Gamma$), mutual orthogonality, completeness ($\sum_\Gamma P_\Gamma = I_{26}$), and exact traces $(4, 2, 10, 1, 3, 6)$ of all six $26 \times 26$ irrep projectors.
* **`C26Spectral/FosterAndGraphInvariants.lean` (10 theorems):** Exact $3 \times 3$ $A_2''$ resolvent inversion, North-South Foster driving-point impedance $Z_{NS}(u) = 2(u+1)(u+4)/(u^3+8u^2+16u+6)$ with integer zeros and pole-zero interlacing, $A_1''$ dark-pole decoupling, cubic discriminant Galois dichotomy, universal star-hub Master Stability Function eigenratio bound, and an explicit 39-edge Cheeger cut ($|S|=12, |\partial S|=6$).
* **`C26Spectral/StarHubL79.lean` (5 theorems):** Direct ($L_{79}^{\text{star}}$) vs. triad-projected ($L_{79}^{\text{proj}}$) 79-node star-hub graph Laplacians, proving uniform $+w$ shift vs. exact $w$-invariance of chiral eigenmodes alongside the $79w$ radial breathing eigenpair.
* **`C26Spectral/PyramidL9L10.lean` (9 theorems):** Weighted $9 \times 9$ ($\tilde{L}_9$) and $10 \times 10$ ($\tilde{L}_{10}$) $C_{4v}$ pyramid Laplacians, transverse apex nulling, axial/quadrupole/shear eigenpairs, and uniform 10th-node breathing decoupling.
* **`C26Spectral/CrossModuleBridges.lean` (9 theorems):** Formal cross-module links proving explicit graph isomorphism (`coreToProj` / `projToCore`) and $26 \times 26$ matrix conjugation $R^{-1} L_{26}^{(z)} R = L_{26}$ between `D3hProjectors` and `GraphCore`, verifying `FosterAndGraphInvariants`'s 39-edge table and $A_2''$ resolvent against `GraphCore.c26Graph` and `Q_A2pp`, discharging `StarHubL79`'s zero-row-sum condition on `GraphCore.L26`, and certifying $\phi$-tapered eigenvalue separation on `PyramidL9L10.L10`.
* **`C26Spectral/Spec.lean`:** Concise reviewer entry point re-exporting all six modules.

## Verification

All theorems compile under Lean `v4.37.0-rc2` using standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, `admit`, `native_decide`, or custom `axiom` declarations:

```bash
lake exe cache get
lake build
lake env lean scripts/audit_axioms.lean
```

## License

Dual-licensed under MIT OR CC0-1.0.

## Attribution, Licensing & Defensive Prior Art

* **Author / Pseudonym:** Golden Shadow (Hallelujah Protocol v2.0 — 0 PII)
* **Licenses:** `MIT` OR `CC0-1.0` (Lean 4 code & mathematical specifications) · `CERN-OHL-P-2.0` (classical RLC network synthesis topologies)
* **Defensive Prior Art & Integrity:** See [`DEFENSIVE_PRIOR_ART.md`](DEFENSIVE_PRIOR_ART.md) for the enabling classical network-synthesis disclosure and irrevocable patent non-assertion dedication, and [`SHA256SUMS.txt`](SHA256SUMS.txt) (`sha256sum -c SHA256SUMS.txt`) for cryptographic file digests.
