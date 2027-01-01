/-
Author: Golden Shadow (Hallelujah Protocol v2.0 — 0 PII)
Licenses: MIT OR CC0-1.0 (Lean 4 formalization & specs); CERN-OHL-P-2.0 (classical RLC network topologies)
Defensive Prior Art: Irrevocable public-commons & patent non-assertion dedication (see DEFENSIVE_PRIOR_ART.md).
-/
import C26Spectral.GraphCore
import C26Spectral.D3hProjectors
import C26Spectral.FosterAndGraphInvariants
import C26Spectral.StarHubL79
import C26Spectral.PyramidL9L10

namespace C26Spectral.CrossModuleBridges

/-- Explicit vertex relabeling from orbit-paired North/South indexing (`GraphCore` & `Foster`)
    to monotone z-coordinate indexing (`D3hProjectors`). -/
def coreToProj (i : Fin 26) : Fin 26 :=
  match i.val with
  | 0 => 0  | 1 => 25 | 2 => 1  | 3 => 2  | 4 => 3  | 5 => 22 | 6 => 23 | 7 => 24
  | 8 => 4  | 9 => 5  | 10 => 6 | 11 => 7 | 12 => 8 | 13 => 9
  | 14 => 16 | 15 => 17 | 16 => 18 | 17 => 19 | 18 => 20 | 19 => 21
  | 20 => 10 | 21 => 11 | 22 => 12 | 23 => 13 | 24 => 14 | 25 => 15
  | _ => 0

/-- Inverse vertex relabeling from monotone z-coordinate indexing back to orbit-paired indexing. -/
def projToCore (i : Fin 26) : Fin 26 :=
  match i.val with
  | 0 => 0  | 1 => 2  | 2 => 3  | 3 => 4  | 4 => 8  | 5 => 9  | 6 => 10 | 7 => 11
  | 8 => 12 | 9 => 13 | 10 => 20 | 11 => 21 | 12 => 22 | 13 => 23 | 14 => 24 | 15 => 25
  | 16 => 14 | 17 => 15 | 18 => 16 | 19 => 17 | 20 => 18 | 21 => 19
  | 22 => 5  | 23 => 6  | 24 => 7  | 25 => 1
  | _ => 0

theorem core_proj_relabeling_bijection :
    (∀ i : Fin 26, projToCore (coreToProj i) = i) ∧
    (∀ j : Fin 26, coreToProj (projToCore j) = j) := by
  decide

theorem graphCore_d3hProjectors_adj_isomorphism :
    ∀ u v : Fin 26,
      C26Spectral.GraphCore.c26Adj u v = C26Spectral.D3hProjectors.c26Edge (coreToProj u) (coreToProj v) := by
  decide

theorem permMat_projToCore_mul_coreToProj :
    C26Spectral.D3hProjectors.permMat projToCore * C26Spectral.D3hProjectors.permMat coreToProj = 1 := by
  ext u v
  simp only [Matrix.mul_apply, C26Spectral.D3hProjectors.permMat, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (coreToProj v)]
  · have h : projToCore (coreToProj v) = v := core_proj_relabeling_bijection.1 v
    simp [h]
  · intro x _ hx
    simp [hx]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

theorem graphCore_L26_conj_d3hProjectors_c26Lap :
    C26Spectral.D3hProjectors.permMat projToCore * C26Spectral.D3hProjectors.c26Lap * C26Spectral.D3hProjectors.permMat coreToProj =
      C26Spectral.GraphCore.L26 := by
  ext u v
  simp only [Matrix.mul_apply, C26Spectral.D3hProjectors.permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (coreToProj v)]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (coreToProj u)]
    · have hu : projToCore (coreToProj u) = u := core_proj_relabeling_bijection.1 u
      have hinj : (coreToProj u = coreToProj v) ↔ (u = v) := by
        constructor
        · intro h
          have := congrArg projToCore h
          rwa [core_proj_relabeling_bijection.1, core_proj_relabeling_bijection.1] at this
        · intro h; rw [h]
      have hadj : C26Spectral.D3hProjectors.c26Edge (coreToProj u) (coreToProj v) = C26Spectral.GraphCore.c26Adj u v :=
        (graphCore_d3hProjectors_adj_isomorphism u v).symm
      simp only [hu, ↓reduceIte, one_mul, C26Spectral.D3hProjectors.c26Lap, C26Spectral.D3hProjectors.c26Adj,
        Matrix.of_apply, C26Spectral.GraphCore.L26, hinj, hadj]
      by_cases huv : u = v
      · subst huv
        have hirr : C26Spectral.GraphCore.c26Adj u u = false := C26Spectral.GraphCore.c26Adj_irrefl u
        simp [hirr]
      · by_cases ha : (C26Spectral.GraphCore.c26Adj u v = true) <;> simp [huv, ha]
    · intro x _ hx
      have hne : u ≠ projToCore x := by
        intro h; apply hx; rw [h, core_proj_relabeling_bijection.2]
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro x _ hx
    simp [hx]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

theorem foster_edge_table_matches_c26Graph :
    (∀ e : Fin 39,
      C26Spectral.GraphCore.c26Graph.Adj (C26Spectral.FosterAndGraphInvariants.c26Edge e).1 (C26Spectral.FosterAndGraphInvariants.c26Edge e).2) ∧
    (∀ e1 e2 : Fin 39, C26Spectral.FosterAndGraphInvariants.c26Edge e1 = C26Spectral.FosterAndGraphInvariants.c26Edge e2 → e1 = e2) := by
  exact ⟨by decide, by decide⟩

theorem foster_resolvent_and_cubic_match_graphCore (u ν : ℝ) :
    Matrix.of (C26Spectral.FosterAndGraphInvariants.resolventA2pp u) =
      u • (1 : Matrix (Fin 3) (Fin 3) ℝ) + C26Spectral.GraphCore.Q_A2pp ∧
    C26Spectral.FosterAndGraphInvariants.polyA2pp ν = C26Spectral.GraphCore.a2ppCubic ν := by
  refine ⟨?_, rfl⟩
  ext i j
  fin_cases i <;> fin_cases j
  · change C26Spectral.FosterAndGraphInvariants.resolventA2pp u 0 0 =
      (u • (1 : Matrix (Fin 3) (Fin 3) ℝ) + C26Spectral.GraphCore.Q_A2pp) 0 0
    simp [C26Spectral.FosterAndGraphInvariants.resolventA2pp, C26Spectral.GraphCore.Q_A2pp]
  · change C26Spectral.FosterAndGraphInvariants.resolventA2pp u 0 1 =
      (u • (1 : Matrix (Fin 3) (Fin 3) ℝ) + C26Spectral.GraphCore.Q_A2pp) 0 1
    simp [C26Spectral.FosterAndGraphInvariants.resolventA2pp, C26Spectral.GraphCore.Q_A2pp]
  · change C26Spectral.FosterAndGraphInvariants.resolventA2pp u 0 2 =
      (u • (1 : Matrix (Fin 3) (Fin 3) ℝ) + C26Spectral.GraphCore.Q_A2pp) 0 2
    simp [C26Spectral.FosterAndGraphInvariants.resolventA2pp, C26Spectral.GraphCore.Q_A2pp]
  · change C26Spectral.FosterAndGraphInvariants.resolventA2pp u 1 0 =
      (u • (1 : Matrix (Fin 3) (Fin 3) ℝ) + C26Spectral.GraphCore.Q_A2pp) 1 0
    simp [C26Spectral.FosterAndGraphInvariants.resolventA2pp, C26Spectral.GraphCore.Q_A2pp]
  · change C26Spectral.FosterAndGraphInvariants.resolventA2pp u 1 1 =
      (u • (1 : Matrix (Fin 3) (Fin 3) ℝ) + C26Spectral.GraphCore.Q_A2pp) 1 1
    simp [C26Spectral.FosterAndGraphInvariants.resolventA2pp, C26Spectral.GraphCore.Q_A2pp]
  · change C26Spectral.FosterAndGraphInvariants.resolventA2pp u 1 2 =
      (u • (1 : Matrix (Fin 3) (Fin 3) ℝ) + C26Spectral.GraphCore.Q_A2pp) 1 2
    simp [C26Spectral.FosterAndGraphInvariants.resolventA2pp, C26Spectral.GraphCore.Q_A2pp]
  · change C26Spectral.FosterAndGraphInvariants.resolventA2pp u 2 0 =
      (u • (1 : Matrix (Fin 3) (Fin 3) ℝ) + C26Spectral.GraphCore.Q_A2pp) 2 0
    simp [C26Spectral.FosterAndGraphInvariants.resolventA2pp, C26Spectral.GraphCore.Q_A2pp]
  · change C26Spectral.FosterAndGraphInvariants.resolventA2pp u 2 1 =
      (u • (1 : Matrix (Fin 3) (Fin 3) ℝ) + C26Spectral.GraphCore.Q_A2pp) 2 1
    simp [C26Spectral.FosterAndGraphInvariants.resolventA2pp, C26Spectral.GraphCore.Q_A2pp]
  · change C26Spectral.FosterAndGraphInvariants.resolventA2pp u 2 2 =
      (u • (1 : Matrix (Fin 3) (Fin 3) ℝ) + C26Spectral.GraphCore.Q_A2pp) 2 2
    simp [C26Spectral.FosterAndGraphInvariants.resolventA2pp, C26Spectral.GraphCore.Q_A2pp]

theorem graphCore_L26_zero_row_sum :
    ∀ k : Fin 26, (∑ k' : Fin 26, C26Spectral.GraphCore.L26 k k') = 0 := by
  let l26Z (i j : Fin 26) : ℤ :=
    if i = j then 3 else if C26Spectral.GraphCore.c26Adj i j then -1 else 0
  have hZ : ∀ k : Fin 26, (∑ k' : Fin 26, l26Z k k') = 0 := by decide
  have hcast_entry : ∀ i j : Fin 26, C26Spectral.GraphCore.L26 i j = (l26Z i j : ℝ) := by
    intro i j
    simp only [C26Spectral.GraphCore.L26, l26Z]
    split_ifs <;> norm_num
  intro k
  simp_rw [hcast_entry]
  rw [← Int.cast_sum, hZ k, Int.cast_zero]

theorem starHub_L79_breathing_on_c26 (g w : ℝ) :
    (C26Spectral.StarHubL79.L79_star C26Spectral.GraphCore.L26 g w).mulVec C26Spectral.StarHubL79.breathingVec79 =
      (79 * w) • C26Spectral.StarHubL79.breathingVec79 ∧
    (C26Spectral.StarHubL79.L79_proj C26Spectral.GraphCore.L26 g w).mulVec C26Spectral.StarHubL79.breathingVec79 =
      (79 * w) • C26Spectral.StarHubL79.breathingVec79 :=
  ⟨C26Spectral.StarHubL79.L79_star_breathing_eigenpair C26Spectral.GraphCore.L26 graphCore_L26_zero_row_sum g w,
   C26Spectral.StarHubL79.L79_proj_breathing_eigenpair C26Spectral.GraphCore.L26 graphCore_L26_zero_row_sum g w⟩

theorem pyramid_L10_golden_observer_eigenvalue_separation :
    let φ : ℝ := (1 + Real.sqrt 5) / 2
    (C26Spectral.PyramidL9L10.L10 φ 1 1).mulVec C26Spectral.PyramidL9L10.observerBreathVec10 =
      (10 : ℝ) • C26Spectral.PyramidL9L10.observerBreathVec10 ∧
    (C26Spectral.PyramidL9L10.L10 φ 1 1).mulVec C26Spectral.PyramidL9L10.apexFocusVec10 =
      (9 * φ + 1) • C26Spectral.PyramidL9L10.apexFocusVec10 ∧
    (4 + φ + 1 < (10 : ℝ) ∧ (10 : ℝ) < 9 * φ + 1) := by
  dsimp only
  have hobs := C26Spectral.PyramidL9L10.L10_observer_breathing_eigenpair ((1 + Real.sqrt 5) / 2) 1
  rw [mul_one] at hobs
  have hapx := C26Spectral.PyramidL9L10.L10_apex_focusing_eigenpair ((1 + Real.sqrt 5) / 2) 1
  have hs5_lo : (2236 / 1000 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2236 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs5_hi : Real.sqrt 5 < (2237 / 1000 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2237 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨hobs, hapx, ⟨by linarith, by linarith⟩⟩

end C26Spectral.CrossModuleBridges
