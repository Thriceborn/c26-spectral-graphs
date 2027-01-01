/-
Author: Golden Shadow (Hallelujah Protocol v2.0 — 0 PII)
Licenses: MIT OR CC0-1.0 (Lean 4 formalization & specs); CERN-OHL-P-2.0 (classical RLC network topologies)
Defensive Prior Art: Irrevocable public-commons & patent non-assertion dedication (see DEFENSIVE_PRIOR_ART.md).
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

namespace C26Spectral.StarHubL79

/-- 79-node index type: 3 copies of C₂₆ (78 shell nodes) plus 1 central hub. -/
abbrev V79 := Sum (Fin 3 × Fin 26) Unit

theorem card_V79 : Fintype.card V79 = 79 := by
  simp [V79]

/-- 78×78 triple-cover Laplacian L₇₈ = I₃ ⊗ L₂₆ + g (3 I₃ − J₃) ⊗ I₂₆. -/
def L78 (L26 : Matrix (Fin 26) (Fin 26) ℝ) (g : ℝ) :
    Matrix (Fin 3 × Fin 26) (Fin 3 × Fin 26) ℝ :=
  fun i j =>
    (if i.1 = j.1 then L26 i.2 j.2 else 0) +
    (if i.2 = j.2 then (if i.1 = j.1 then 2 * g else -g) else 0)

/-- Direct point-to-point 79×79 Star-Hub graph Laplacian L₇₉^star
    (hub connected by weight w directly to each of the 78 shell nodes). -/
def L79_star (L26 : Matrix (Fin 26) (Fin 26) ℝ) (g w : ℝ) : Matrix V79 V79 ℝ
  | Sum.inl i, Sum.inl j => L78 L26 g i j + (if i = j then w else 0)
  | Sum.inl _, Sum.inr _ => -w
  | Sum.inr _, Sum.inl _ => -w
  | Sum.inr _, Sum.inr _ => 78 * w

/-- Common-mode projected 79×79 Star-Hub Laplacian L₇₉^proj
    (hub coupled strictly to the symmetric Z₃ triad average P_sym ⊕ |H⟩⟨H|). -/
noncomputable def L79_proj (L26 : Matrix (Fin 26) (Fin 26) ℝ) (g w : ℝ) : Matrix V79 V79 ℝ
  | Sum.inl i, Sum.inl j => L78 L26 g i j + (if i.2 = j.2 then w / 3 else 0)
  | Sum.inl _, Sum.inr _ => -w
  | Sum.inr _, Sum.inl _ => -w
  | Sum.inr _, Sum.inr _ => 78 * w

/-- Chiral tensor state u ⊗ v on the 78 shell nodes with exact zero hub amplitude. -/
def chiralVec (u : Fin 3 → ℝ) (v : Fin 26 → ℝ) : V79 → ℝ
  | Sum.inl (r, k) => u r * v k
  | Sum.inr () => 0

/-- Global 79-node radial breathing mode: +1 on all 78 shell nodes, −78 on hub. -/
def breathingVec79 : V79 → ℝ
  | Sum.inl _ => 1
  | Sum.inr () => -78

private lemma ring_couple_on_chiral (u : Fin 3 → ℝ) (hu : u 0 + u 1 + u 2 = 0)
    (g : ℝ) (r : Fin 3) :
    (∑ r' : Fin 3, (if r = r' then 2 * g else -g) * u r') = 3 * g * u r := by
  have hgu : g * u 0 + g * u 1 + g * u 2 = 0 := by
    calc g * u 0 + g * u 1 + g * u 2 = g * (u 0 + u 1 + u 2) := by ring
      _ = g * 0 := by rw [hu]
      _ = 0 := mul_zero g
  fin_cases r <;> simp [Fin.sum_univ_three] <;> linarith

private lemma L78_on_chiral (L26 : Matrix (Fin 26) (Fin 26) ℝ) (g ν : ℝ)
    (u : Fin 3 → ℝ) (hu : u 0 + u 1 + u 2 = 0)
    (v : Fin 26 → ℝ) (hv : L26.mulVec v = ν • v) (r : Fin 3) (k : Fin 26) :
    (∑ p : Fin 3 × Fin 26, L78 L26 g (r, k) p * (u p.1 * v p.2)) =
      (ν + 3 * g) * (u r * v k) := by
  rw [Fintype.sum_prod_type]
  simp only [L78, add_mul, Finset.sum_add_distrib]
  have h1 : (∑ r' : Fin 3, ∑ k' : Fin 26,
      (if r = r' then L26 k k' else 0) * (u r' * v k')) = ν * (u r * v k) := by
    have hinner : ∀ r' : Fin 3,
        (∑ k' : Fin 26, (if r = r' then L26 k k' else 0) * (u r' * v k')) =
        if r = r' then u r' * (L26.mulVec v k) else 0 := by
      intro r'
      by_cases hrr : r = r'
      · simp [hrr, Matrix.mulVec, dotProduct, Finset.mul_sum]
        congr 1; ext k'; ring
      · simp [hrr]
    simp_rw [hinner]
    simp [hv]
    ring
  have h2 : (∑ r' : Fin 3, ∑ k' : Fin 26,
      (if k = k' then (if r = r' then 2 * g else -g) else 0) * (u r' * v k')) =
      3 * g * (u r * v k) := by
    have hinner : ∀ r' : Fin 3,
        (∑ k' : Fin 26,
          (if k = k' then (if r = r' then 2 * g else -g) else 0) * (u r' * v k')) =
        ((if r = r' then 2 * g else -g) * u r') * v k := by
      intro r'
      simp [mul_assoc]
    simp_rw [hinner, ← Finset.sum_mul, ring_couple_on_chiral u hu g r]
    ring
  rw [h1, h2]

/-- Core Audit Catch #1: On direct star-hub edges L₇₉^star, chiral states keep exact
    zero hub amplitude (v_hub = 0), while eigenvalues shift uniformly by +w (∂λ/∂w = 1). -/
theorem L79_star_chiral_eigenpair (L26 : Matrix (Fin 26) (Fin 26) ℝ) (g w ν : ℝ)
    (u : Fin 3 → ℝ) (hu : u 0 + u 1 + u 2 = 0)
    (v : Fin 26 → ℝ) (hv : L26.mulVec v = ν • v) :
    (L79_star L26 g w).mulVec (chiralVec u v) = (ν + 3 * g + w) • chiralVec u v := by
  ext x
  cases x with
  | inl rk =>
    rcases rk with ⟨r, k⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, L79_star, chiralVec,
      Fintype.sum_unique, mul_zero, add_zero, Pi.smul_apply, smul_eq_mul]
    simp only [add_mul, Finset.sum_add_distrib]
    rw [L78_on_chiral L26 g ν u hu v hv r k]
    have hdiag : (∑ p : Fin 3 × Fin 26,
        (if (r, k) = p then w else 0) * (u p.1 * v p.2)) = w * (u r * v k) := by
      simp
    rw [hdiag]
    ring
  | inr u0 =>
    cases u0
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, L79_star, chiralVec,
      Fintype.sum_unique, mul_zero, add_zero, Pi.smul_apply, smul_eq_mul]
    rw [Fintype.sum_prod_type]
    have hsum : (∑ r' : Fin 3, ∑ k' : Fin 26, -w * (u r' * v k')) =
        -w * (u 0 + u 1 + u 2) * (∑ k' : Fin 26, v k') := by
      simp only [Fin.sum_univ_three, ← Finset.mul_sum]
      ring
    rw [hsum, hu]
    ring

/-- Core Audit Catch #2: On common-mode projected hub coupling L₇₉^proj, chiral states
    keep exact zero hub amplitude AND strict w-invariance (λ = ν + 3g, ∂λ/∂w = 0). -/
theorem L79_proj_chiral_invariant (L26 : Matrix (Fin 26) (Fin 26) ℝ) (g w ν : ℝ)
    (u : Fin 3 → ℝ) (hu : u 0 + u 1 + u 2 = 0)
    (v : Fin 26 → ℝ) (hv : L26.mulVec v = ν • v) :
    (L79_proj L26 g w).mulVec (chiralVec u v) = (ν + 3 * g) • chiralVec u v := by
  ext x
  cases x with
  | inl rk =>
    rcases rk with ⟨r, k⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, L79_proj, chiralVec,
      Fintype.sum_unique, mul_zero, add_zero, Pi.smul_apply, smul_eq_mul]
    simp only [add_mul, Finset.sum_add_distrib]
    rw [L78_on_chiral L26 g ν u hu v hv r k]
    have hproj : (∑ p : Fin 3 × Fin 26,
        (if k = p.2 then w / 3 else 0) * (u p.1 * v p.2)) = 0 := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ r' : Fin 3,
          (∑ k' : Fin 26, (if k = k' then w / 3 else 0) * (u r' * v k')) =
          (w / 3) * u r' * v k := by
        intro r'; simp [mul_assoc]
      simp_rw [hinner]
      simp only [Fin.sum_univ_three]
      calc (w / 3) * u 0 * v k + (w / 3) * u 1 * v k + (w / 3) * u 2 * v k
          = (w / 3) * (u 0 + u 1 + u 2) * v k := by ring
        _ = (w / 3) * 0 * v k := by rw [hu]
        _ = 0 := by ring
    rw [hproj]
    ring
  | inr u0 =>
    cases u0
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, L79_proj, chiralVec,
      Fintype.sum_unique, mul_zero, add_zero, Pi.smul_apply, smul_eq_mul]
    rw [Fintype.sum_prod_type]
    have hsum : (∑ r' : Fin 3, ∑ k' : Fin 26, -w * (u r' * v k')) =
        -w * (u 0 + u 1 + u 2) * (∑ k' : Fin 26, v k') := by
      simp only [Fin.sum_univ_three, ← Finset.mul_sum]
      ring
    rw [hsum, hu]
    ring

private lemma L78_zero_row_sum (L26 : Matrix (Fin 26) (Fin 26) ℝ)
    (hL26 : ∀ k : Fin 26, (∑ k' : Fin 26, L26 k k') = 0)
    (g : ℝ) (r : Fin 3) (k : Fin 26) :
    (∑ p : Fin 3 × Fin 26, L78 L26 g (r, k) p) = 0 := by
  rw [Fintype.sum_prod_type]
  simp only [L78, Finset.sum_add_distrib]
  have h1 : (∑ r' : Fin 3, ∑ k' : Fin 26, if r = r' then L26 k k' else 0) = 0 := by
    have : ∀ r' : Fin 3,
        (∑ k' : Fin 26, if r = r' then L26 k k' else 0) = if r = r' then 0 else 0 := by
      intro r'
      by_cases hrr : r = r'
      · simp [hrr, hL26 k]
      · simp [hrr]
    simp [this]
  have h2 : (∑ r' : Fin 3, ∑ k' : Fin 26,
      if k = k' then (if r = r' then 2 * g else -g) else 0) = 0 := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    fin_cases r <;> simp [Fin.sum_univ_three] <;> ring
  rw [h1, h2, add_zero]

/-- Exact global 79w radial breathing eigenpair on L₇₉^star. -/
theorem L79_star_breathing_eigenpair (L26 : Matrix (Fin 26) (Fin 26) ℝ)
    (hL26 : ∀ k : Fin 26, (∑ k' : Fin 26, L26 k k') = 0) (g w : ℝ) :
    (L79_star L26 g w).mulVec breathingVec79 = (79 * w) • breathingVec79 := by
  ext x
  cases x with
  | inl rk =>
    rcases rk with ⟨r, k⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, L79_star, breathingVec79,
      Fintype.sum_unique, mul_one, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, L78_zero_row_sum L26 hL26 g r k]
    simp
    ring
  | inr u0 =>
    cases u0
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, L79_star, breathingVec79,
      Fintype.sum_unique, mul_one, Pi.smul_apply, smul_eq_mul]
    simp
    ring

/-- Exact global 79w radial breathing eigenpair on L₇₉^proj. -/
theorem L79_proj_breathing_eigenpair (L26 : Matrix (Fin 26) (Fin 26) ℝ)
    (hL26 : ∀ k : Fin 26, (∑ k' : Fin 26, L26 k k') = 0) (g w : ℝ) :
    (L79_proj L26 g w).mulVec breathingVec79 = (79 * w) • breathingVec79 := by
  ext x
  cases x with
  | inl rk =>
    rcases rk with ⟨r, k⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, L79_proj, breathingVec79,
      Fintype.sum_unique, mul_one, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, L78_zero_row_sum L26 hL26 g r k]
    have hproj : (∑ p : Fin 3 × Fin 26, if k = p.2 then w / 3 else 0) = w := by
      rw [Fintype.sum_prod_type]
      simp
      ring
    rw [hproj]
    ring
  | inr u0 =>
    cases u0
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, L79_proj, breathingVec79,
      Fintype.sum_unique, mul_one, Pi.smul_apply, smul_eq_mul]
    simp
    ring

end C26Spectral.StarHubL79
