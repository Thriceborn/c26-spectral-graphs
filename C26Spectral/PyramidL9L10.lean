/-
Author: Golden Shadow (Hallelujah Protocol v2.0 — 0 PII)
Licenses: MIT OR CC0-1.0 (Lean 4 formalization & specs); CERN-OHL-P-2.0 (classical RLC network topologies)
Defensive Prior Art: Irrevocable public-commons & patent non-assertion dedication (see DEFENSIVE_PRIOR_ART.md).
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

namespace C26Spectral.PyramidL9L10

/-- Octagonal base cycle adjacency on vertices 0..7. -/
def octAdj (i j : Nat) : Bool :=
  (i < 8 && j < 8) && ((i + 1) % 8 == j || (j + 1) % 8 == i)

/-- Exact 9×9 weighted Laplacian L̃₉(w_s) of the 8+1 C₄ᵥ concave-base pyramid
    (base octagon 0..7 with unit base weight, apex node 8 with slant weight w_s). -/
def L9 (ws : ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
  fun i j =>
    if i = j then
      if i.val = 8 then 8 * ws else 2 + ws
    else if i.val = 8 || j.val = 8 then -ws
    else if octAdj i.val j.val then -1
    else 0

theorem L9_symmetric (ws : ℝ) : (L9 ws).transpose = L9 ws := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [L9, octAdj]

theorem L9_zero_row_sum (ws : ℝ) :
    (L9 ws).mulVec (fun _ => (1 : ℝ)) = 0 := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, L9, octAdj, Fin.sum_univ_succ] <;> ring

/-- Genuine apex nulling on the actual 9×9 operator L̃₉: any transverse shell state
    (v 8 = 0 and zero base sum) produces strictly zero net force at apex node 8. -/
theorem L9_transverse_apex_null (ws : ℝ) (v : Fin 9 → ℝ)
    (hApex : v 8 = 0)
    (hBase : v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 = 0) :
    (L9 ws).mulVec v 8 = 0 := by
  have h7 : v 7 = -(v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6) := by linarith
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, L9, octAdj]
  norm_num
  rw [hApex, h7]
  ring

/-- Exact 8:1 axial apex-focusing eigenpair of L̃₉: L̃₉ v_axial = (9 w_s) v_axial. -/
def axialVec9 : Fin 9 → ℝ := ![-1, -1, -1, -1, -1, -1, -1, -1, 8]

theorem L9_axial_focusing_eigenpair (ws : ℝ) :
    (L9 ws).mulVec axialVec9 = (9 * ws) • axialVec9 := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, L9, octAdj, axialVec9, Fin.sum_univ_succ] <;> ring

/-- Exact B₁ outer-corner quadrupole eigenpair of L̃₉: eigenvalue 2 + w_s, zero at apex. -/
def quadB1Vec9 : Fin 9 → ℝ := ![1, 0, -1, 0, 1, 0, -1, 0, 0]

theorem L9_quadB1_eigenpair (ws : ℝ) :
    (L9 ws).mulVec quadB1Vec9 = (2 + ws) • quadB1Vec9 := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, L9, octAdj, quadB1Vec9, Fin.sum_univ_succ]

/-- Exact B₂ indented-midpoint quadrupole eigenpair of L̃₉: eigenvalue 2 + w_s, zero at apex. -/
def quadB2Vec9 : Fin 9 → ℝ := ![0, 1, 0, -1, 0, 1, 0, -1, 0]

theorem L9_quadB2_eigenpair (ws : ℝ) :
    (L9 ws).mulVec quadB2Vec9 = (2 + ws) • quadB2Vec9 := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, L9, octAdj, quadB2Vec9, Fin.sum_univ_succ]

/-- Exact A₁ radial shear eigenpair of L̃₉: eigenvalue 4 + w_s, zero at apex. -/
def radialShearVec9 : Fin 9 → ℝ := ![1, -1, 1, -1, 1, -1, 1, -1, 0]

theorem L9_radialShear_eigenpair (ws : ℝ) :
    (L9 ws).mulVec radialShearVec9 = (4 + ws) • radialShearVec9 := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, L9, octAdj, radialShearVec9, Fin.sum_univ_succ] <;> ring

/-- Exact 10×10 weighted Laplacian L̃₁₀(w_s, w_b, w_a) adding centered observer node 9
    coupled to base (w_b) and apex 8 (w_a). -/
def L10 (ws wb wa : ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  fun i j =>
    if i = j then
      if i.val = 8 then 8 * ws + wa
      else if i.val = 9 then 8 * wb + wa
      else 2 + ws + wb
    else if (i.val = 8 && j.val = 9) || (i.val = 9 && j.val = 8) then -wa
    else if i.val = 8 || j.val = 8 then -ws
    else if i.val = 9 || j.val = 9 then -wb
    else if octAdj i.val j.val then -1
    else 0

def observerBreathVec10 : Fin 10 → ℝ := ![-1, -1, -1, -1, -1, -1, -1, -1, -1, 9]
def apexFocusVec10 : Fin 10 → ℝ := ![-1, -1, -1, -1, -1, -1, -1, -1, 8, 0]

/-- Under uniform star-hub coupling (w_b = w_a = w), the observer breathing mode
    has exact eigenvalue 10w on L̃₁₀, decoupled from w_s. -/
theorem L10_observer_breathing_eigenpair (ws w : ℝ) :
    (L10 ws w w).mulVec observerBreathVec10 = (10 * w) • observerBreathVec10 := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, L10, octAdj, observerBreathVec10, Fin.sum_univ_succ] <;> ring

/-- Under uniform star-hub coupling (w_b = w_a = w), the 8:1 apex-focusing mode
    has exact eigenvalue 9w_s + w and exact zero amplitude at observer node 9. -/
theorem L10_apex_focusing_eigenpair (ws w : ℝ) :
    (L10 ws w w).mulVec apexFocusVec10 = (9 * ws + w) • apexFocusVec10 := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, L10, octAdj, apexFocusVec10, Fin.sum_univ_succ] <;> ring

end C26Spectral.PyramidL9L10
