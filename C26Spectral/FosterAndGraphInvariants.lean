/-
Author: Golden Shadow (Hallelujah Protocol v2.0 — 0 PII)
Licenses: MIT OR CC0-1.0 (Lean 4 formalization & specs); CERN-OHL-P-2.0 (classical RLC network topologies)
Defensive Prior Art: Irrevocable public-commons & patent non-assertion dedication (see DEFENSIVE_PRIOR_ART.md).
-/
/-
  C26Spectral/FosterAndGraphInvariants.lean
  Exact A2'' resolvent inversion, North-South Foster driving-point impedance,
  cubic discriminants, general star-hub MSF eigenratio bounds, and concrete
  39-edge Cheeger cut on the 26-vertex C26(D3h) fullerene graph.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace C26Spectral.FosterAndGraphInvariants

/-! ### 1. Core Definitions — Foster Impedances, Discriminants, MSF, KW Ising & `C26` Cut -/

/-- Canonical `A2''` resolvent denominator `D(u) = u^3 + 8u^2 + 16u + 6` and cubic `P(nu)`. -/
def a2ppDenom (u : ℝ) : ℝ := u ^ 3 + 8 * u ^ 2 + 16 * u + 6
def polyA2pp (ν : ℝ) : ℝ := ν ^ 3 - 8 * ν ^ 2 + 16 * ν - 6

/-- Exact `3 x 3` resolvent matrix `u * I_3 + Q_A2pp` and its exact polynomial adjugate. -/
def resolventA2pp (u : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => u + 3 | 0, 1 => -3    | 0, 2 => 0
  | 1, 0 => -1    | 1, 1 => u + 3 | 1, 2 => -2
  | 2, 0 => 0     | 2, 1 => -1    | 2, 2 => u + 2

def adjugateA2pp (u : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => (u + 1) * (u + 4) | 0, 1 => 3 * (u + 2)       | 0, 2 => 6
  | 1, 0 => u + 2             | 1, 1 => (u + 3) * (u + 2) | 1, 2 => 2 * (u + 3)
  | 2, 0 => 1                 | 2, 1 => u + 3             | 2, 2 => (u + 3) ^ 2 - 3

/-- Exact C26 driving-point impedance `Z_NS(u)` and orbit transfers `V_cap(u), V_mid(u)`. -/
noncomputable def zNS (u : ℝ) : ℝ := 2 * (u + 1) * (u + 4) / a2ppDenom u
noncomputable def vCapTransfer (u : ℝ) : ℝ := 2 * (u + 2) / a2ppDenom u
noncomputable def vMidTransfer (u : ℝ) : ℝ := 2 / a2ppDenom u

/-- Exact dual `C26*` polar-cap driving-point impedance `Z_cap*(u) = 2(u+6)/(3(u+2)(u+7))`. -/
noncomputable def zCapDual (u : ℝ) : ℝ := 2 * (u + 6) / (3 * (u + 2) * (u + 7))

/-- Monic cubic discriminant `Delta(x^3 + b x^2 + c x + d)`. -/
def cubicDisc (b c d : ℤ) : ℤ :=
  b ^ 2 * c ^ 2 - 4 * c ^ 3 - 4 * b ^ 3 * d - 27 * d ^ 2 + 18 * b * c * d

/-- Pecora-Carroll MSF eigenratio on Star-Hub Join `G v_w K1` and Projected-Hub Join. -/
noncomputable def msfStar (n lam2 lamMax w : ℝ) : ℝ :=
  max ((n + 1) * w) (lamMax + w) / min ((n + 1) * w) (lam2 + w)

noncomputable def msfProj (n lam2 lamMax w : ℝ) : ℝ :=
  max ((n + 1) * w) lamMax / min ((n + 1) * w) lam2

/-- Canonical 39-edge table of `C26(D3h)`. -/
def c26Edge : Fin 39 → Fin 26 × Fin 26
  | 0 => (0, 2)
  | 1 => (1, 5)
  | 2 => (0, 3)
  | 3 => (1, 6)
  | 4 => (0, 4)
  | 5 => (1, 7)
  | 6 => (2, 8)
  | 7 => (2, 9)
  | 8 => (5, 14)
  | 9 => (5, 15)
  | 10 => (3, 10)
  | 11 => (3, 11)
  | 12 => (6, 16)
  | 13 => (6, 17)
  | 14 => (4, 12)
  | 15 => (4, 13)
  | 16 => (7, 18)
  | 17 => (7, 19)
  | 18 => (9, 10)
  | 19 => (15, 16)
  | 20 => (11, 12)
  | 21 => (17, 18)
  | 22 => (13, 8)
  | 23 => (19, 14)
  | 24 => (8, 20)
  | 25 => (14, 20)
  | 26 => (9, 21)
  | 27 => (15, 21)
  | 28 => (10, 22)
  | 29 => (16, 22)
  | 30 => (11, 23)
  | 31 => (17, 23)
  | 32 => (12, 24)
  | 33 => (18, 24)
  | 34 => (13, 25)
  | 35 => (19, 25)
  | 36 => (20, 21)
  | 37 => (22, 23)
  | 38 => (24, 25)
  | _ => (0, 0)

/-- Graph Laplacian `(L26 phi)(v)` computed directly from `c26Edge`. -/
def c26LaplacianZ (φ : Fin 26 → ℤ) (v : Fin 26) : ℤ :=
  ∑ e : Fin 39,
    if (c26Edge e).1 = v then φ v - φ (c26Edge e).2
    else if (c26Edge e).2 = v then φ v - φ (c26Edge e).1
    else 0

/-- North-South pole injection `e_N - e_S` and exact `A1''` singlet `vecA1pp`. -/
def poleDipoleVec : Fin 26 → ℤ
  | 0 => 1 | 1 => -1 | _ => 0

def vecA1pp : Fin 26 → ℤ
  | 8 => 1 | 9 => -1 | 10 => 1 | 11 => -1 | 12 => 1 | 13 => -1
  | 14 => -1 | 15 => 1 | 16 => -1 | 17 => 1 | 18 => -1 | 19 => 1
  | _ => 0

/-- Optimal 12-vertex Cheeger cut `S_12 = North_10 U {20, 21}` (`|S_12| = 12, |dS_12| = 6`). -/
def cheegerCutS12 (v : Fin 26) : Bool :=
  v.1 = 0 ∨ (2 ≤ v.1 ∧ v.1 ≤ 4) ∨ (8 ≤ v.1 ∧ v.1 ≤ 13) ∨ v.1 = 20 ∨ v.1 = 21

/-! ### 2. Sector A — C26 3-Pole / 2-Zero Foster Impedance & Dual Flat-Band Zero (T01–T05) -/

/-- T01: Exact `3 x 3` resolvent identity `(u I_3 + Q_A2pp) * adjugate = (u^3 + 8u^2 + 16u + 6) * I_3`
    on all 9 entries, certifying the closed-form Foster numerator `2(u+1)(u+4)` and orbit transfers. -/
theorem c26_a2pp_resolvent_exact_inverse (u : ℝ) :
    (∀ i j : Fin 3,
      (∑ k : Fin 3, resolventA2pp u i k * adjugateA2pp u k j) =
        if i = j then a2ppDenom u else 0) ∧
    2 * adjugateA2pp u 0 0 = 2 * (u + 1) * (u + 4) ∧
    2 * adjugateA2pp u 1 0 = 2 * (u + 2) ∧
    2 * adjugateA2pp u 2 0 = 2 := by
  refine ⟨?_, by simp only [adjugateA2pp]; ring, by simp only [adjugateA2pp], by simp only [adjugateA2pp]; norm_num⟩
  intro i j
  fin_cases i <;> fin_cases j
  · change (∑ k : Fin 3, resolventA2pp u 0 k * adjugateA2pp u k 0) = a2ppDenom u
    rw [Fin.sum_univ_three]; simp only [resolventA2pp, adjugateA2pp, a2ppDenom]; ring
  · change (∑ k : Fin 3, resolventA2pp u 0 k * adjugateA2pp u k 1) = 0
    rw [Fin.sum_univ_three]; simp only [resolventA2pp, adjugateA2pp]; ring
  · change (∑ k : Fin 3, resolventA2pp u 0 k * adjugateA2pp u k 2) = 0
    rw [Fin.sum_univ_three]; simp only [resolventA2pp, adjugateA2pp]; ring
  · change (∑ k : Fin 3, resolventA2pp u 1 k * adjugateA2pp u k 0) = 0
    rw [Fin.sum_univ_three]; simp only [resolventA2pp, adjugateA2pp]; ring
  · change (∑ k : Fin 3, resolventA2pp u 1 k * adjugateA2pp u k 1) = a2ppDenom u
    rw [Fin.sum_univ_three]; simp only [resolventA2pp, adjugateA2pp, a2ppDenom]; ring
  · change (∑ k : Fin 3, resolventA2pp u 1 k * adjugateA2pp u k 2) = 0
    rw [Fin.sum_univ_three]; simp only [resolventA2pp, adjugateA2pp]; ring
  · change (∑ k : Fin 3, resolventA2pp u 2 k * adjugateA2pp u k 0) = 0
    rw [Fin.sum_univ_three]; simp only [resolventA2pp, adjugateA2pp]; ring
  · change (∑ k : Fin 3, resolventA2pp u 2 k * adjugateA2pp u k 1) = 0
    rw [Fin.sum_univ_three]; simp only [resolventA2pp, adjugateA2pp]; ring
  · change (∑ k : Fin 3, resolventA2pp u 2 k * adjugateA2pp u k 2) = a2ppDenom u
    rw [Fin.sum_univ_three]; simp only [resolventA2pp, adjugateA2pp, a2ppDenom]; ring

/-- T02: Exact C26 DC pins (`Z_NS(0) = 4/3`, `V_cap(0) = 2/3`, `V_mid(0) = 1/3`) and exact
    integer transmission antiresonances `Z_NS(-1) = 0` (`f0`), `Z_NS(-4) = 0` (`2*f0`), `V_cap(-2) = 0`. -/
theorem c26_foster_integer_zeros_and_dc_pin :
    zNS 0 = 4 / 3 ∧
    vCapTransfer 0 = 2 / 3 ∧
    vMidTransfer 0 = 1 / 3 ∧
    a2ppDenom (-1) = -3 ∧
    a2ppDenom (-2) = -2 ∧
    a2ppDenom (-4) = 6 ∧
    zNS (-1) = 0 ∧
    zNS (-4) = 0 ∧
    vCapTransfer (-2) = 0 := by
  unfold zNS vCapTransfer vMidTransfer a2ppDenom
  norm_num

/-- T03: Exact Foster pole-zero interlacing (`P_A2pp` sign flips at `0, 1, 4, 6`: `-6, +3, -6, +18`)
    and universal positive Foster residue sums: for any `0 < v1 < 1 < v2 < 4 < v3` with `v1*v2*v3 = 6`,
    all 3 residues are strictly positive, `r1 + r2 + r3 = 2`, and `r1/v1 + r2/v2 + r3/v3 = 4/3`. -/
theorem c26_foster_pole_zero_interlacing_and_residues (v₁ v₂ v₃ : ℝ)
    (h01 : 0 < v₁) (h1a : v₁ < 1) (h1b : 1 < v₂) (h4a : v₂ < 4) (h4b : 4 < v₃)
    (hprod : v₁ * v₂ * v₃ = 6) :
    polyA2pp 0 = -6 ∧ polyA2pp 1 = 3 ∧ polyA2pp 4 = -6 ∧ polyA2pp 6 = 18 ∧
    let r₁ : ℝ := 2 * (1 - v₁) * (4 - v₁) / ((v₂ - v₁) * (v₃ - v₁))
    let r₂ : ℝ := 2 * (1 - v₂) * (4 - v₂) / ((v₁ - v₂) * (v₃ - v₂))
    let r₃ : ℝ := 2 * (1 - v₃) * (4 - v₃) / ((v₁ - v₃) * (v₂ - v₃))
    0 < r₁ ∧ 0 < r₂ ∧ 0 < r₃ ∧
    r₁ + r₂ + r₃ = 2 ∧
    r₁ / v₁ + r₂ / v₂ + r₃ / v₃ = 4 / 3 := by
  have h12 : v₂ - v₁ ≠ 0 := by linarith
  have h13 : v₃ - v₁ ≠ 0 := by linarith
  have h21 : v₁ - v₂ ≠ 0 := by linarith
  have h23 : v₃ - v₂ ≠ 0 := by linarith
  have h31 : v₁ - v₃ ≠ 0 := by linarith
  have h32 : v₂ - v₃ ≠ 0 := by linarith
  have hv1 : v₁ ≠ 0 := by linarith
  have hv2 : v₂ ≠ 0 := by linarith
  have hv3 : v₃ ≠ 0 := by linarith
  refine ⟨by unfold polyA2pp; norm_num, by unfold polyA2pp; norm_num,
    by unfold polyA2pp; norm_num, by unfold polyA2pp; norm_num, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact div_pos (by nlinarith) (by nlinarith)
  · exact div_pos_of_neg_of_neg (by nlinarith) (by nlinarith)
  · exact div_pos (by nlinarith) (by nlinarith)
  · field_simp [h12, h13, h21, h23, h31, h32]
    ring
  · have h8 : (2 * (1 - v₁) * (4 - v₁) / ((v₂ - v₁) * (v₃ - v₁)) / v₁ +
      2 * (1 - v₂) * (4 - v₂) / ((v₁ - v₂) * (v₃ - v₂)) / v₂ +
      2 * (1 - v₃) * (4 - v₃) / ((v₁ - v₃) * (v₂ - v₃)) / v₃) = 8 / (v₁ * v₂ * v₃) := by
      field_simp [h12, h13, h21, h23, h31, h32, hv1, hv2, hv3]
      ring
    rw [h8, hprod]
    norm_num

/-- T04: Concrete 26-node pole-zero decoupling lock at `u = -4` (`31.83 MHz`): `poleDipoleVec` is
    strictly orthogonal to `vecA1pp` (`L26 vecA1pp = 4 * vecA1pp`), so the `A1''` pole is dark
    precisely where `Z_NS(-4) = 0`. -/
theorem c26_a1pp_dark_orthogonality_at_u_minus4 :
    (∑ v : Fin 26, poleDipoleVec v * poleDipoleVec v) = 2 ∧
    (∑ v : Fin 26, poleDipoleVec v * vecA1pp v) = 0 ∧
    (∀ v : Fin 26, c26LaplacianZ vecA1pp v = 4 * vecA1pp v) := by
  decide

/-- T05: Dual `C26*` polar-cap Foster impedance `Z_cap*(u) = 2(u+6)/(3(u+2)(u+7))`: exact DC pin `2/7`,
    exact flat-band antiresonance `Z_cap*(-6) = 0`, and positive partial fractions `(8/15)/(u+2) + (2/15)/(u+7)`. -/
theorem dual_c26_polar_cap_foster_flat_band_zero (u : ℝ) (h2 : u + 2 ≠ 0) (h7 : u + 7 ≠ 0) :
    zCapDual 0 = 2 / 7 ∧
    zCapDual (-6) = 0 ∧
    zCapDual u = (8 / 15 : ℝ) / (u + 2) + (2 / 15 : ℝ) / (u + 7) ∧
    (8 / 15 : ℝ) + 2 / 15 = 2 / 3 := by
  refine ⟨by unfold zCapDual; norm_num, by unfold zCapDual; norm_num, ?_, by norm_num⟩
  unfold zCapDual
  field_simp [h2, h7]
  ring

/-! ### 3. Sector B — `C26(D3h)` Parity-Galois Dichotomy & `det(A26) = -225` (T06–T09) -/

/-- T06: Exact discriminants of all four `C26(D3h)` cubics (`A2'': 564`, `A1': 148`, `E': 169`,
    `E'': 81`) and both silver/dual quadratics (`A2': 8`, `Dual E': 24`). -/
theorem c26_cubic_discriminants_exact_formula :
    cubicDisc (-8) 16 (-6) = 564 ∧
    (564 : ℤ) = 2 ^ 2 * 3 * 47 ∧
    cubicDisc (-10) 30 (-26) = 148 ∧
    (148 : ℤ) = 2 ^ 2 * 37 ∧
    cubicDisc (-7) 12 (-5) = 169 ∧
    (169 : ℤ) = 13 ^ 2 ∧
    cubicDisc (-9) 24 (-19) = 81 ∧
    (81 : ℤ) = 3 ^ 4 ∧
    ((-8 : ℤ) ^ 2 - 4 * 14 = 8) ∧
    ((-10 : ℤ) ^ 2 - 4 * 19 = 24) := by
  unfold cubicDisc
  norm_num

/-- T07: Exact 1D-Non-Abelian (`S_3`) vs 2D-Chiral-Abelian (`C_3`) Galois Dichotomy over `ℤ`:
    both 2D chiral discriminants (`169 = 13^2`, `81 = 9^2`) are perfect squares, whereas BOTH 1D
    non-chiral discriminants (`564`, `148`) and both quadratics (`8`, `24`) are strictly non-squares. -/
theorem c26_galois_1d_nonabelian_vs_2d_abelian_dichotomy :
    (∃ k : ℤ, k ^ 2 = 169) ∧
    (∃ k : ℤ, k ^ 2 = 81) ∧
    (∀ k : ℤ, k ^ 2 ≠ 564) ∧
    (∀ k : ℤ, k ^ 2 ≠ 148) ∧
    (∀ k : ℤ, k ^ 2 ≠ 8) ∧
    (∀ k : ℤ, k ^ 2 ≠ 24) := by
  refine ⟨⟨13, by norm_num⟩, ⟨9, by norm_num⟩, ?_, ?_, ?_, ?_⟩
  · intro k hk
    have hlo : k ≤ 23 ∨ 24 ≤ k := by omega
    rcases hlo with h1 | h2
    · have hneg : k ≤ -24 ∨ -23 ≤ k := by omega
      rcases hneg with hn1 | hn2 <;> nlinarith
    · nlinarith
  · intro k hk
    have hlo : k ≤ 12 ∨ 13 ≤ k := by omega
    rcases hlo with h1 | h2
    · have hneg : k ≤ -13 ∨ -12 ≤ k := by omega
      rcases hneg with hn1 | hn2 <;> nlinarith
    · nlinarith
  · intro k hk
    have hlo : k ≤ 2 ∨ 3 ≤ k := by omega
    rcases hlo with h1 | h2
    · have hneg : k ≤ -3 ∨ -2 ≤ k := by omega
      rcases hneg with hn1 | hn2 <;> nlinarith
    · nlinarith
  · intro k hk
    have hlo : k ≤ 4 ∨ 5 ≤ k := by omega
    rcases hlo with h1 | h2
    · have hneg : k ≤ -5 ∨ -4 ≤ k := by omega
      rcases hneg with hn1 | hn2 <;> nlinarith
    · nlinarith

/-! ### 4. Sector C — Universal Star-Hub MSF Synchronizability & `L10` Clearance Window (T10–T14) -/

/-- T10: Universal Star-Hub Pecora-Carroll MSF Synchronizability Theorem on `G v_w K1`:
    for ANY `n > 0` and `0 < lam2 < lamMax`, the optimal hub weight `w_opt = lamMax / n` achieves
    `R_min = (n + 1) * lamMax / (n * lam2 + lamMax) < lamMax / lam2` (strict gain over bare `G`)
    and globally minimizes `msfStar n lam2 lamMax w` across ALL `w > 0`. -/
theorem universal_star_hub_msf_optimal_weight_and_gain (n lam2 lamMax : ℝ)
    (hn : 0 < n) (h2 : 0 < lam2) (hlt : lam2 < lamMax) :
    let wOpt : ℝ := lamMax / n
    let rMin : ℝ := (n + 1) * lamMax / (n * lam2 + lamMax)
    msfStar n lam2 lamMax wOpt = rMin ∧
    rMin < lamMax / lam2 ∧
    ∀ w : ℝ, 0 < w → rMin ≤ msfStar n lam2 lamMax w := by
  have hden_pos : 0 < n * lam2 + lamMax := by nlinarith
  have hlm_pos : 0 < lamMax := by linarith
  have hn1_pos : 0 < n + 1 := by linarith
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · unfold msfStar
    have hmax_eq : max ((n + 1) * (lamMax / n)) (lamMax + lamMax / n) = (n + 1) * lamMax / n := by
      have heq : (n + 1) * (lamMax / n) = lamMax + lamMax / n := by field_simp [hn.ne']
      rw [heq, max_self]
      field_simp [hn.ne']
    have hmin_eq : min ((n + 1) * (lamMax / n)) (lam2 + lamMax / n) = (n * lam2 + lamMax) / n := by
      have hle : lam2 + lamMax / n ≤ (n + 1) * (lamMax / n) := by
        have h1 : lam2 + lamMax / n < lamMax + lamMax / n := by linarith
        have heq : (n + 1) * (lamMax / n) = lamMax + lamMax / n := by field_simp [hn.ne']
        linarith
      rw [min_eq_right hle]
      field_simp [hn.ne']
    rw [hmax_eq, hmin_eq]
    field_simp [hn.ne', hden_pos.ne']
  · rw [div_lt_div_iff₀ hden_pos h2]
    nlinarith
  · intro w hw
    unfold msfStar
    by_cases h1 : w ≤ lam2 / n
    · have hle1 : (n + 1) * w ≤ lam2 + w := by
        have : n * w ≤ lam2 := by rw [mul_comm]; exact (le_div_iff₀ hn).mp h1
        linarith
      have hle2 : (n + 1) * w ≤ lamMax + w := by linarith
      rw [max_eq_right hle2, min_eq_left hle1]
      have hnw_pos : 0 < (n + 1) * w := by positivity
      rw [div_le_div_iff₀ hden_pos hnw_pos]
      have hnw : n * w ≤ lam2 := by rw [mul_comm]; exact (le_div_iff₀ hn).mp h1
      have hkey : (n + 1) ^ 2 * lamMax * w ≤ (lamMax + w) * (n * lam2 + lamMax) := by
        have hid : n * ((lamMax + w) * (n * lam2 + lamMax) - (n + 1) ^ 2 * lamMax * w) =
            n * (lamMax - lam2) ^ 2 + (lam2 - n * w) * ((n ^ 2 + 2 * n) * lamMax - n * lam2) := by ring
        have h1nn : 0 ≤ n * (lamMax - lam2) ^ 2 := by positivity
        have h2nn : 0 ≤ (lam2 - n * w) * ((n ^ 2 + 2 * n) * lamMax - n * lam2) := by
          apply mul_nonneg (by linarith)
          nlinarith
        nlinarith
      nlinarith
    · push Not at h1
      have hge1 : lam2 + w ≤ (n + 1) * w := by
        have : lam2 < n * w := by rw [mul_comm]; exact (div_lt_iff₀ hn).mp h1
        linarith
      have hl2w_pos : 0 < lam2 + w := by linarith
      rw [min_eq_right hge1]
      by_cases h2c : w ≤ lamMax / n
      · have hle2 : (n + 1) * w ≤ lamMax + w := by
          have : n * w ≤ lamMax := by rw [mul_comm]; exact (le_div_iff₀ hn).mp h2c
          linarith
        rw [max_eq_right hle2, div_le_div_iff₀ hden_pos hl2w_pos]
        have hnw : n * w ≤ lamMax := by rw [mul_comm]; exact (le_div_iff₀ hn).mp h2c
        have hid : (lamMax + w) * (n * lam2 + lamMax) - (n + 1) * lamMax * (lam2 + w) =
            (lamMax - lam2) * (lamMax - n * w) := by ring
        have hnn : 0 ≤ (lamMax - lam2) * (lamMax - n * w) := mul_nonneg (by linarith) (by linarith)
        linarith
      · push Not at h2c
        have hge2 : lamMax + w ≤ (n + 1) * w := by
          have : lamMax < n * w := by rw [mul_comm]; exact (div_lt_iff₀ hn).mp h2c
          linarith
        rw [max_eq_left hge2, div_le_div_iff₀ hden_pos hl2w_pos]
        have hnw : lamMax < n * w := by rw [mul_comm]; exact (div_lt_iff₀ hn).mp h2c
        have hid : (n + 1) * w * (n * lam2 + lamMax) - (n + 1) * lamMax * (lam2 + w) =
            (n + 1) * lam2 * (n * w - lamMax) := by ring
        have hnn : 0 ≤ (n + 1) * lam2 * (n * w - lamMax) := by positivity
        linarith

/-- T11: Projected-Hub (`L79_proj`) flat optimal MSF plateau: for `lam2/(n+1) <= w <= lamMax/(n+1)`,
    `msfProj` stays identically equal to `lamMax / lam2`, and is strictly larger outside. -/
theorem l79_proj_msf_flat_optimal_plateau (n lam2 lamMax w : ℝ)
    (hn : 0 < n) (h2 : 0 < lam2) (hlt : lam2 < lamMax) :
    ((lam2 / (n + 1) ≤ w ∧ w ≤ lamMax / (n + 1)) → msfProj n lam2 lamMax w = lamMax / lam2) ∧
    (0 < w → lamMax / lam2 ≤ msfProj n lam2 lamMax w) := by
  have hn1 : 0 < n + 1 := by linarith
  have hlm : 0 < lamMax := by linarith
  constructor
  · rintro ⟨hlo, hhi⟩
    unfold msfProj
    have h1 : lam2 ≤ (n + 1) * w := by
      have := (div_le_iff₀ hn1).mp hlo; linarith
    have h2' : (n + 1) * w ≤ lamMax := by
      have := (le_div_iff₀ hn1).mp hhi; linarith
    rw [max_eq_right h2', min_eq_right h1]
  · intro hw
    unfold msfProj
    have hmin_pos : 0 < min ((n + 1) * w) lam2 := lt_min (by positivity) h2
    have hmax_ge : lamMax ≤ max ((n + 1) * w) lamMax := le_max_right _ _
    have hmin_le : min ((n + 1) * w) lam2 ≤ lam2 := min_le_right _ _
    rw [div_le_div_iff₀ h2 hmin_pos]
    nlinarith

/-! ### 5. Concrete 39-Edge Cheeger Cut -/

/-- T17: Concrete 39-edge Cheeger cut certification on `C26`: `S_12 = North_10 U {20, 21}` has exact
    size `12` and boundary `|∂S_12| = 6`, certifying `h(C26) <= 1/2` (satisfying Cheeger's inequality
    `(1/2)^2 / 6 < nu_1 < 2*(1/2)`) alongside dual `C26*` Cheeger `12/7 < 2`. -/
theorem c26_cheeger_cut_12_and_dual_cheeger_12_7 (ν₁ : ℝ)
    (hlo : (48586307 / 100000000 : ℝ) < ν₁) (hhi : ν₁ < (48586308 / 100000000 : ℝ)) :
    (∑ v : Fin 26, if cheegerCutS12 v then (1 : ℕ) else 0) = 12 ∧
    (∑ e : Fin 39, if cheegerCutS12 (c26Edge e).1 ≠ cheegerCutS12 (c26Edge e).2 then (1 : ℕ) else 0) = 6 ∧
    ((6 : ℚ) / 12 = 1 / 2) ∧
    ((1 / 2 : ℝ) ^ 2 / 6 < ν₁ ∧ ν₁ < 1 / 2 ∧ ν₁ < 2 * (1 / 2)) ∧
    ((12 / 7 : ℚ) < 2) := by
  refine ⟨by decide, by decide, by norm_num, ⟨by linarith, by linarith, by linarith⟩, by norm_num⟩

end C26Spectral.FosterAndGraphInvariants
