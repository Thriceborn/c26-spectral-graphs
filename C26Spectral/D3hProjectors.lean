/-
Author: Golden Shadow (Hallelujah Protocol v2.0 — 0 PII)
Licenses: MIT OR CC0-1.0 (Lean 4 formalization & specs); CERN-OHL-P-2.0 (classical RLC network topologies)
Defensive Prior Art: Irrevocable public-commons & patent non-assertion dedication (see DEFENSIVE_PRIOR_ART.md).
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

namespace C26Spectral.D3hProjectors

/-- 26-bit neighbor bitmask for each vertex of C26(D3h) (O(1) kernel lookup). -/
def c26Mask (i : Fin 26) : Nat :=
  match i.val with
  | 0 => 14
  | 1 => 49
  | 2 => 193
  | 3 => 769
  | 4 => 1538
  | 5 => 2114
  | 6 => 4132
  | 7 => 8452
  | 8 => 16520
  | 9 => 32792
  | 10 => 67600
  | 11 => 132128
  | 12 => 270400
  | 13 => 528512
  | 14 => 1081600
  | 15 => 2114048
  | 16 => 6292480
  | 17 => 4458496
  | 18 => 8523776
  | 19 => 9445376
  | 20 => 17317888
  | 21 => 16875520
  | 22 => 33751040
  | 23 => 34340864
  | 24 => 36700160
  | 25 => 29360128
  | _ => 0

/-- Directed edge predicate for C26(D3h) via O(1) bitmask test. -/
def c26Edge (i j : Fin 26) : Bool :=
  Nat.testBit (c26Mask i) j.val

/-- Integer adjacency entry (1 if adjacent, 0 otherwise). -/
def c26Adj (i j : Fin 26) : Int := if c26Edge i j then 1 else 0

/-- Concrete 26 x 26 graph Laplacian L26 = 3I - A over R. -/
def c26Lap : Matrix (Fin 26) (Fin 26) Real :=
  Matrix.of (fun i j => (if i = j then (3 : Real) else 0) - (c26Adj i j : Real))

/-- C3 (120-deg axial rotation) generator on Fin 26. -/
def c3Perm (i : Fin 26) : Fin 26 :=
  match i.val with
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | 3 => 1
  | 4 => 6
  | 5 => 7
  | 6 => 8
  | 7 => 9
  | 8 => 4
  | 9 => 5
  | 10 => 12
  | 11 => 13
  | 12 => 14
  | 13 => 15
  | 14 => 10
  | 15 => 11
  | 16 => 18
  | 17 => 19
  | 18 => 20
  | 19 => 21
  | 20 => 16
  | 21 => 17
  | 22 => 23
  | 23 => 24
  | 24 => 22
  | 25 => 25
  | _ => 0

/-- Vertical mirror sigma_v generator on Fin 26. -/
def svPerm (i : Fin 26) : Fin 26 :=
  match i.val with
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 2
  | 4 => 5
  | 5 => 4
  | 6 => 9
  | 7 => 8
  | 8 => 7
  | 9 => 6
  | 10 => 11
  | 11 => 10
  | 12 => 15
  | 13 => 14
  | 14 => 13
  | 15 => 12
  | 16 => 17
  | 17 => 16
  | 18 => 21
  | 19 => 20
  | 20 => 19
  | 21 => 18
  | 22 => 22
  | 23 => 24
  | 24 => 23
  | 25 => 25
  | _ => 0

/-- Horizontal mirror sigma_h generator on Fin 26. -/
def shPerm (i : Fin 26) : Fin 26 :=
  match i.val with
  | 0 => 25
  | 1 => 22
  | 2 => 23
  | 3 => 24
  | 4 => 16
  | 5 => 17
  | 6 => 18
  | 7 => 19
  | 8 => 20
  | 9 => 21
  | 10 => 10
  | 11 => 11
  | 12 => 12
  | 13 => 13
  | 14 => 14
  | 15 => 15
  | 16 => 4
  | 17 => 5
  | 18 => 6
  | 19 => 7
  | 20 => 8
  | 21 => 9
  | 22 => 1
  | 23 => 2
  | 24 => 3
  | 25 => 0
  | _ => 0

/-- Iterate a vertex permutation n times. -/
def permPow (p : Fin 26 -> Fin 26) : Nat -> Fin 26 -> Fin 26
  | 0, i => i
  | n + 1, i => p (permPow p n i)

/-- Action of D3h element g : Fin 12 (g = 6*s + 3*k + r) on Fin 26. -/
def d3hPerm (g : Fin 12) (i : Fin 26) : Fin 26 :=
  permPow shPerm (g.val / 6) (permPow svPerm ((g.val % 6) / 3) (permPow c3Perm (g.val % 3) i))

/-- Group multiplication on Fin 12 matching D3h = C2 x S3. -/
def d3hMul (g h : Fin 12) : Fin 12 :=
  let s1 := g.val / 6
  let k1 := (g.val % 6) / 3
  let r1 := g.val % 3
  let s2 := h.val / 6
  let k2 := (h.val % 6) / 3
  let r2 := h.val % 3
  let s := (s1 + s2) % 2
  let k := (k1 + k2) % 2
  let r := if k2 = 0 then (r1 + r2) % 3 else ((3 - r1) % 3 + r2) % 3
  ⟨6 * s + 3 * k + r, by
    have hs : s < 2 := Nat.mod_lt _ (by decide)
    have hk : k < 2 := Nat.mod_lt _ (by decide)
    have hr : r < 3 := by
      change (if k2 = 0 then (r1 + r2) % 3 else ((3 - r1) % 3 + r2) % 3) < 3
      split_ifs <;> exact Nat.mod_lt _ (by decide)
    omega⟩

/-- Group inverse on Fin 12 in D3h. -/
def d3hInv (g : Fin 12) : Fin 12 :=
  let s := g.val / 6
  let k := (g.val % 6) / 3
  let r := g.val % 3
  let rInv := if k = 0 then (3 - r) % 3 else r
  ⟨6 * s + 3 * k + rInv, by
    have hg : g.val < 12 := g.isLt
    have hr0 : r < 3 := Nat.mod_lt g.val (by decide)
    have hr : rInv < 3 := by
      change (if k = 0 then (3 - r) % 3 else r) < 3
      split_ifs
      · exact Nat.mod_lt _ (by decide)
      · exact hr0
    omega⟩

/-- 26 x 26 permutation matrix R(p) with R(p)_{i, j} = 1 iff i = p j. -/
def permMat (p : Fin 26 -> Fin 26) : Matrix (Fin 26) (Fin 26) Real :=
  Matrix.of (fun i j => if i = p j then 1 else 0)

/-- The six irreducible representations of D3h (Mulliken labels). -/
inductive D3hIrrep
  | A1p | A2p | Ep | A1pp | A2pp | Epp
  deriving DecidableEq

/-- All six D3h irreps as a Finset. -/
def allIrreps : Finset D3hIrrep :=
  {.A1p, .A2p, .Ep, .A1pp, .A2pp, .Epp}

/-- Dimension d_Gamma of each D3h irrep over R. -/
def irrepDim : D3hIrrep -> Real
  | .A1p => 1 | .A2p => 1 | .Ep => 2
  | .A1pp => 1 | .A2pp => 1 | .Epp => 2

/-- Integer character chi_Gamma(g) of D3h on Fin 12 (Mulliken convention). -/
def d3hCharZ (Gamma : D3hIrrep) (g : Fin 12) : Int :=
  let s := g.val / 6
  let k := (g.val % 6) / 3
  let r := g.val % 3
  let sigS : Int := if s = 0 then 1 else -1
  let sigK : Int := if k = 0 then 1 else -1
  let ep : Int := if k = 0 then (if r = 0 then 2 else -1) else 0
  match Gamma with
  | .A1p => 1
  | .A2p => sigK
  | .Ep => ep
  | .A1pp => sigS * sigK
  | .A2pp => sigS
  | .Epp => sigS * ep

/-- Real character chi_Gamma(g) of D3h. -/
def d3hChar (Gamma : D3hIrrep) (g : Fin 12) : Real := (d3hCharZ Gamma g : Real)

/-- Exact 26 x 26 character projector P_Gamma = (d_Gamma / 12) sum_{g in D3h} chi_Gamma(g) R(g). -/
noncomputable def irrepProj (Gamma : D3hIrrep) : Matrix (Fin 26) (Fin 26) Real :=
  (irrepDim Gamma / 12) • ∑ g : Fin 12, d3hChar Gamma g • permMat (d3hPerm g)

/-- Theorem 271.1: Every vertex of C26 has exact degree 3. -/
theorem c26_is_3_regular : ∀ i : Fin 26, (∑ j : Fin 26, c26Adj i j) = 3 := by
  decide

/-- Theorem 271.2: C26 adjacency matrix is symmetric. -/
theorem c26_adj_symmetric : ∀ i j : Fin 26, c26Adj i j = c26Adj j i := by
  decide

/-- Theorem 271.3: Trace of L26 = 3I - A equals 78 (26 x 3). -/
theorem c26_trace_lap_78 : Matrix.trace c26Lap = 78 := by
  have hdiag : ∀ i : Fin 26, c26Adj i i = 0 := by decide
  simp only [Matrix.trace, Matrix.diag_apply, c26Lap, Matrix.of_apply, ↓reduceIte, hdiag,
    Int.cast_zero, sub_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  norm_num

/-- Theorem 271.4: C3 generator has order 3 on Fin 26. -/
theorem d3h_gen_c3_order3 : ∀ i : Fin 26, c3Perm (c3Perm (c3Perm i)) = i := by
  decide

/-- Theorem 271.5: sigma_v generator is an involution on Fin 26. -/
theorem d3h_gen_sv_involution : ∀ i : Fin 26, svPerm (svPerm i) = i := by
  decide

/-- Theorem 271.6: sigma_h generator is an involution on Fin 26. -/
theorem d3h_gen_sh_involution : ∀ i : Fin 26, shPerm (shPerm i) = i := by
  decide

/-- Theorem 271.7: Dihedral relation sigma_v C3 sigma_v = C3^2 on Fin 26. -/
theorem d3h_dihedral_relation :
    ∀ i : Fin 26, svPerm (c3Perm (svPerm i)) = c3Perm (c3Perm i) := by
  decide

/-- Theorem 271.8: sigma_h commutes with both C3 and sigma_v on Fin 26. -/
theorem d3h_sh_commutes_c3_sv :
    ∀ i : Fin 26, shPerm (c3Perm i) = c3Perm (shPerm i) ∧
      shPerm (svPerm i) = svPerm (shPerm i) := by
  decide

/-- Theorem 271.9: C3 preserves C26 adjacency. -/
theorem c3_preserves_c26Adj : ∀ i j : Fin 26, c26Adj (c3Perm i) (c3Perm j) = c26Adj i j := by
  decide

/-- Theorem 271.10: sigma_v preserves C26 adjacency. -/
theorem sv_preserves_c26Adj : ∀ i j : Fin 26, c26Adj (svPerm i) (svPerm j) = c26Adj i j := by
  decide

/-- Theorem 271.11: sigma_h preserves C26 adjacency. -/
theorem sh_preserves_c26Adj : ∀ i j : Fin 26, c26Adj (shPerm i) (shPerm j) = c26Adj i j := by
  decide

private lemma permPow_preserves_c26Adj (p : Fin 26 -> Fin 26)
    (hp : ∀ i j : Fin 26, c26Adj (p i) (p j) = c26Adj i j) :
    ∀ n : Nat, ∀ i j : Fin 26, c26Adj (permPow p n i) (permPow p n j) = c26Adj i j := by
  intro n
  induction n with
  | zero => intro i j; rfl
  | succ m ih =>
    intro i j
    simp only [permPow]
    rw [hp, ih]

/-- Theorem 271.12: Every element g in D3h preserves C26 adjacency. -/
theorem d3hPerm_preserves_c26Adj :
    ∀ g : Fin 12, ∀ i j : Fin 26, c26Adj (d3hPerm g i) (d3hPerm g j) = c26Adj i j := by
  intro g i j
  simp only [d3hPerm]
  rw [permPow_preserves_c26Adj shPerm sh_preserves_c26Adj]
  rw [permPow_preserves_c26Adj svPerm sv_preserves_c26Adj]
  exact permPow_preserves_c26Adj c3Perm c3_preserves_c26Adj (g.val % 3) i j

private lemma d3hPerm_bijective (g : Fin 12) : Function.Bijective (d3hPerm g) := by
  have hmul : ∀ a b : Fin 12, ∀ i : Fin 26, d3hPerm a (d3hPerm b i) = d3hPerm (d3hMul a b) i := by
    decide
  have hinvL : ∀ a : Fin 12, d3hMul (d3hInv a) a = 0 := by decide
  have hinvR : ∀ a : Fin 12, d3hMul a (d3hInv a) = 0 := by decide
  have hid : ∀ i : Fin 26, d3hPerm 0 i = i := by decide
  constructor
  · intro x y hxy
    have h1 := congrArg (d3hPerm (d3hInv g)) hxy
    rw [hmul, hinvL, hid, hmul, hinvL, hid] at h1
    exact h1
  · intro y
    refine ⟨d3hPerm (d3hInv g) y, ?_⟩
    rw [hmul, hinvR, hid]

private lemma permMat_d3h_mul_lap_entry (g : Fin 12) (i j : Fin 26) :
    (permMat (d3hPerm g) * c26Lap) i j = (c26Lap * permMat (d3hPerm g)) i j := by
  have hbij := d3hPerm_bijective g
  obtain ⟨k, hk⟩ := hbij.2 i
  have hlhs : (permMat (d3hPerm g) * c26Lap) i j = c26Lap k j := by
    simp only [Matrix.mul_apply, permMat, Matrix.of_apply]
    rw [Finset.sum_eq_single k]
    · simp [hk]
    · intro x _ hxk
      have hne : i ≠ d3hPerm g x := by
        intro heq
        rw [← hk] at heq
        exact hxk (hbij.1 heq).symm
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ k) hmem
  have hrhs : (c26Lap * permMat (d3hPerm g)) i j = c26Lap i (d3hPerm g j) := by
    simp only [Matrix.mul_apply, permMat, Matrix.of_apply]
    rw [Finset.sum_eq_single (d3hPerm g j)]
    · simp
    · intro x _ hx
      simp [hx]
    · intro hmem; exact absurd (Finset.mem_univ (d3hPerm g j)) hmem
  rw [hlhs, hrhs, ← hk]
  simp only [c26Lap, Matrix.of_apply]
  have heq : (d3hPerm g k = d3hPerm g j) ↔ (k = j) := hbij.1.eq_iff
  simp only [heq, d3hPerm_preserves_c26Adj g k j]

/-- Theorem 271.13: All 12 D3h permutation matrices R(g) commute with the 26 x 26 Laplacian L26. -/
theorem d3h_permMat_commutes_c26Lap :
    ∀ g : Fin 12, permMat (d3hPerm g) * c26Lap = c26Lap * permMat (d3hPerm g) := by
  intro g
  ext i j
  exact permMat_d3h_mul_lap_entry g i j

/-- Theorem 271.14: All six 26 x 26 irrep projectors P_Gamma commute with L26 ([P_Gamma, L26] = 0). -/
theorem irrepProj_commutes_c26Lap :
    ∀ Gamma : D3hIrrep, irrepProj Gamma * c26Lap = c26Lap * irrepProj Gamma := by
  intro Gamma
  have hsum : (∑ g : Fin 12, d3hChar Gamma g • permMat (d3hPerm g)) * c26Lap =
      c26Lap * (∑ g : Fin 12, d3hChar Gamma g • permMat (d3hPerm g)) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    rw [Matrix.smul_mul, Matrix.mul_smul, d3h_permMat_commutes_c26Lap g]
  unfold irrepProj
  rw [Matrix.smul_mul, Matrix.mul_smul, hsum]

/-- Theorem 271.15: Schur character orthogonality on D3h (order 12). -/
theorem d3h_character_orthogonality (Gamma1 Gamma2 : D3hIrrep) (h : Fin 12) :
    ∑ g : Fin 12, d3hCharZ Gamma1 g * d3hCharZ Gamma2 (d3hMul (d3hInv g) h) =
      if Gamma1 = Gamma2 then
        (match Gamma1 with | .Ep | .Epp => 6 | _ => 12) * d3hCharZ Gamma1 h
      else 0 := by
  cases Gamma1 <;> cases Gamma2 <;> fin_cases h <;> decide

private lemma permMat_d3h_hom (g h : Fin 12) :
    permMat (d3hPerm g) * permMat (d3hPerm h) = permMat (d3hPerm (d3hMul g h)) := by
  have hmul : ∀ a b : Fin 12, ∀ i : Fin 26, d3hPerm a (d3hPerm b i) = d3hPerm (d3hMul a b) i := by
    decide
  ext i j
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (d3hPerm h j)]
  · simp [hmul g h j]
  · intro x _ hx
    simp [hx]
  · intro hmem; exact absurd (Finset.mem_univ (d3hPerm h j)) hmem

private lemma irrepProj_mul_eq (Gamma1 Gamma2 : D3hIrrep) :
    irrepProj Gamma1 * irrepProj Gamma2 =
      ((irrepDim Gamma1 * irrepDim Gamma2) / 144) •
        ∑ u : Fin 12,
          (∑ g : Fin 12, d3hChar Gamma1 g * d3hChar Gamma2 (d3hMul (d3hInv g) u)) •
            permMat (d3hPerm u) := by
  have hinv_bij : ∀ u g : Fin 12, d3hMul g (d3hMul (d3hInv g) u) = u := by decide
  have hinv_L : ∀ g x : Fin 12, d3hMul (d3hInv g) (d3hMul g x) = x := by decide
  have hinv_inj : ∀ g : Fin 12, Function.Bijective (fun h : Fin 12 => d3hMul g h) := by
    intro g
    constructor
    · intro a b hab
      dsimp only at hab
      have h1 : d3hMul (d3hInv g) (d3hMul g a) = d3hMul (d3hInv g) (d3hMul g b) :=
        congrArg (d3hMul (d3hInv g)) hab
      simpa [hinv_L g] using h1
    · intro u
      exact ⟨d3hMul (d3hInv g) u, hinv_bij u g⟩
  have hre : ∀ g : Fin 12,
      (∑ h : Fin 12, (d3hChar Gamma1 g * d3hChar Gamma2 h) •
        (permMat (d3hPerm g) * permMat (d3hPerm h))) =
      ∑ u : Fin 12, (d3hChar Gamma1 g * d3hChar Gamma2 (d3hMul (d3hInv g) u)) •
        permMat (d3hPerm u) := by
    intro g
    refine Finset.sum_bij (fun h _ => d3hMul g h) (fun h _ => Finset.mem_univ _)
      (fun a1 _ a2 _ hab => (hinv_inj g).1 hab)
      (fun u _ => ⟨d3hMul (d3hInv g) u, Finset.mem_univ _, hinv_bij u g⟩)
      (fun h _ => ?_)
    rw [hinv_L g h, permMat_d3h_hom g h]
  simp only [irrepProj, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hcoeff : irrepDim Gamma2 / 12 * (irrepDim Gamma1 / 12) =
      (irrepDim Gamma1 * irrepDim Gamma2) / 144 := by ring
  rw [hcoeff]
  refine congrArg (fun M : Matrix (Fin 26) (Fin 26) Real => ((irrepDim Gamma1 * irrepDim Gamma2) / 144) • M) ?_
  calc (∑ g : Fin 12, d3hChar Gamma1 g • permMat (d3hPerm g)) *
        (∑ h : Fin 12, d3hChar Gamma2 h • permMat (d3hPerm h))
      = ∑ g : Fin 12, ∑ h : Fin 12,
          (d3hChar Gamma1 g * d3hChar Gamma2 h) •
            (permMat (d3hPerm g) * permMat (d3hPerm h)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun g _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun h _ => ?_)
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = ∑ g : Fin 12, ∑ u : Fin 12,
          (d3hChar Gamma1 g * d3hChar Gamma2 (d3hMul (d3hInv g) u)) •
            permMat (d3hPerm u) :=
        Finset.sum_congr rfl (fun g _ => hre g)
    _ = ∑ u : Fin 12, ∑ g : Fin 12,
          (d3hChar Gamma1 g * d3hChar Gamma2 (d3hMul (d3hInv g) u)) •
            permMat (d3hPerm u) :=
        Finset.sum_comm
    _ = ∑ u : Fin 12,
          (∑ g : Fin 12, d3hChar Gamma1 g * d3hChar Gamma2 (d3hMul (d3hInv g) u)) •
            permMat (d3hPerm u) := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [Finset.sum_smul]

/-- Theorem 271.16: Every 26 x 26 projector is idempotent (P_Gamma^2 = P_Gamma). -/
private def irrepOrthFactorZ (Gamma : D3hIrrep) : Int :=
  match Gamma with | .Ep | .Epp => 6 | _ => 12

private def irrepOrthFactor (Gamma : D3hIrrep) : Real :=
  (irrepOrthFactorZ Gamma : Real)

private lemma d3h_char_self_conv (Gamma : D3hIrrep) (u : Fin 12) :
    ∑ g : Fin 12, d3hCharZ Gamma g * d3hCharZ Gamma (d3hMul (d3hInv g) u) =
      irrepOrthFactorZ Gamma * d3hCharZ Gamma u := by
  cases Gamma <;> fin_cases u <;> decide

theorem irrepProj_idempotent (Gamma : D3hIrrep) :
    irrepProj Gamma * irrepProj Gamma = irrepProj Gamma := by
  rw [irrepProj_mul_eq Gamma Gamma]
  have hsum : ∀ u : Fin 12,
      (∑ g : Fin 12, d3hChar Gamma g * d3hChar Gamma (d3hMul (d3hInv g) u)) =
        irrepOrthFactor Gamma * d3hChar Gamma u := by
    intro u
    have hcast : ((∑ g : Fin 12, d3hCharZ Gamma g * d3hCharZ Gamma (d3hMul (d3hInv g) u) : Int) : Real) =
        ((irrepOrthFactorZ Gamma * d3hCharZ Gamma u : Int) : Real) :=
      congrArg (Int.cast (R := Real)) (d3h_char_self_conv Gamma u)
    simpa [d3hChar, irrepOrthFactor] using hcast
  have hrewrite :
      (∑ u : Fin 12,
        (∑ g : Fin 12, d3hChar Gamma g * d3hChar Gamma (d3hMul (d3hInv g) u)) •
          permMat (d3hPerm u)) =
      irrepOrthFactor Gamma •
        ∑ u : Fin 12, d3hChar Gamma u • permMat (d3hPerm u) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [hsum u, smul_smul]
  rw [hrewrite, smul_smul]
  have hscale : ((irrepDim Gamma * irrepDim Gamma) / 144) * irrepOrthFactor Gamma =
      irrepDim Gamma / 12 := by
    cases Gamma <;> simp [irrepDim, irrepOrthFactor, irrepOrthFactorZ] <;> norm_num
  rw [hscale]
  rfl

/-- Theorem 271.17: Distinct 26 x 26 projectors are mutually orthogonal (P_Gamma1 P_Gamma2 = 0). -/
theorem irrepProj_orthogonal (Gamma1 Gamma2 : D3hIrrep) (hne : Gamma1 ≠ Gamma2) :
    irrepProj Gamma1 * irrepProj Gamma2 = 0 := by
  rw [irrepProj_mul_eq Gamma1 Gamma2]
  have hsum : ∀ u : Fin 12,
      (∑ g : Fin 12, d3hChar Gamma1 g * d3hChar Gamma2 (d3hMul (d3hInv g) u)) = 0 := by
    intro u
    have hz := d3h_character_orthogonality Gamma1 Gamma2 u
    simp only [hne, ↓reduceIte] at hz
    have hcast : ((∑ g : Fin 12, d3hCharZ Gamma1 g * d3hCharZ Gamma2 (d3hMul (d3hInv g) u) : Int) : Real) = 0 := by
      exact_mod_cast hz
    simpa [d3hChar] using hcast
  simp [hsum]

/-- Theorem 271.18: Completeness relation sum_{Gamma in D3h} P_Gamma = I26 on the 26-node space. -/
theorem irrepProj_completeness :
    ∑ Gamma ∈ allIrreps, irrepProj Gamma = (1 : Matrix (Fin 26) (Fin 26) Real) := by
  have hcharZ : ∀ g : Fin 12,
      d3hCharZ .A1p g + d3hCharZ .A2p g + 2 * d3hCharZ .Ep g +
        d3hCharZ .A1pp g + d3hCharZ .A2pp g + 2 * d3hCharZ .Epp g =
      if g = 0 then 12 else 0 := by
    decide
  have hperm0 : permMat (d3hPerm 0) = (1 : Matrix (Fin 26) (Fin 26) Real) := by
    have hid : ∀ i : Fin 26, d3hPerm 0 i = i := by decide
    ext i j
    simp [permMat, hid, Matrix.one_apply]
  have hall_expand : ∑ Gamma ∈ allIrreps, irrepProj Gamma =
      irrepProj .A1p + (irrepProj .A2p + (irrepProj .Ep +
        (irrepProj .A1pp + (irrepProj .A2pp + irrepProj .Epp)))) := by
    simp only [allIrreps]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
  have hall : (∑ Gamma ∈ allIrreps, irrepProj Gamma) =
      (1 / 12 : Real) • ∑ g : Fin 12,
        (d3hChar .A1p g + d3hChar .A2p g + 2 * d3hChar .Ep g +
          d3hChar .A1pp g + d3hChar .A2pp g + 2 * d3hChar .Epp g) • permMat (d3hPerm g) := by
    rw [hall_expand]
    simp only [irrepProj, irrepDim, one_div, Finset.smul_sum, smul_smul]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    simp only [← add_smul]
    congr 1
    ring
  rw [hall]
  have hcharR : ∀ g : Fin 12,
      d3hChar .A1p g + d3hChar .A2p g + 2 * d3hChar .Ep g +
        d3hChar .A1pp g + d3hChar .A2pp g + 2 * d3hChar .Epp g =
      if g = 0 then (12 : Real) else 0 := by
    intro g
    have hz := hcharZ g
    have hcast : ((d3hCharZ .A1p g + d3hCharZ .A2p g + 2 * d3hCharZ .Ep g +
        d3hCharZ .A1pp g + d3hCharZ .A2pp g + 2 * d3hCharZ .Epp g : Int) : Real) =
        (((if g = 0 then (12 : Int) else 0) : Int) : Real) := by
      exact_mod_cast hz
    split_ifs with hg
    · subst hg; simpa [d3hChar] using hcast
    · simpa [d3hChar, hg] using hcast
  simp only [hcharR]
  rw [Finset.sum_eq_single (0 : Fin 12)]
  · simp [hperm0]
  · intro g _ hg
    simp [hg]
  · intro hmem; exact absurd (Finset.mem_univ 0) hmem

private lemma trace_permMat_eq_fixed (p : Fin 26 -> Fin 26) :
    Matrix.trace (permMat p) = ((Finset.univ.filter (fun i : Fin 26 => i = p i)).card : Real) := by
  simp [Matrix.trace, Matrix.diag_apply, permMat, Finset.sum_boole]

/-- Theorem 271.19: Exact 26 x 26 projector traces Tr(P_Gamma) = (4, 2, 10, 1, 3, 6). -/
theorem c26_irrepProj_traces :
    Matrix.trace (irrepProj .A1p) = 4 ∧
      Matrix.trace (irrepProj .A2p) = 2 ∧
      Matrix.trace (irrepProj .Ep) = 10 ∧
      Matrix.trace (irrepProj .A1pp) = 1 ∧
      Matrix.trace (irrepProj .A2pp) = 3 ∧
      Matrix.trace (irrepProj .Epp) = 6 := by
  have htr : ∀ Gamma : D3hIrrep, Matrix.trace (irrepProj Gamma) =
      (irrepDim Gamma / 12) *
        ((∑ g : Fin 12, d3hCharZ Gamma g *
          ((Finset.univ.filter (fun i : Fin 26 => i = d3hPerm g i)).card : Int) : Int) : Real) := by
    intro Gamma
    simp only [irrepProj, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, trace_permMat_eq_fixed]
    congr 1
    simp [d3hChar]
  have hA1p : ∑ g : Fin 12, d3hCharZ .A1p g * ((Finset.univ.filter (fun i : Fin 26 => i = d3hPerm g i)).card : Int) = 48 := by decide
  have hA2p : ∑ g : Fin 12, d3hCharZ .A2p g * ((Finset.univ.filter (fun i : Fin 26 => i = d3hPerm g i)).card : Int) = 24 := by decide
  have hEp  : ∑ g : Fin 12, d3hCharZ .Ep  g * ((Finset.univ.filter (fun i : Fin 26 => i = d3hPerm g i)).card : Int) = 60 := by decide
  have hA1pp: ∑ g : Fin 12, d3hCharZ .A1pp g * ((Finset.univ.filter (fun i : Fin 26 => i = d3hPerm g i)).card : Int) = 12 := by decide
  have hA2pp: ∑ g : Fin 12, d3hCharZ .A2pp g * ((Finset.univ.filter (fun i : Fin 26 => i = d3hPerm g i)).card : Int) = 36 := by decide
  have hEpp : ∑ g : Fin 12, d3hCharZ .Epp g * ((Finset.univ.filter (fun i : Fin 26 => i = d3hPerm g i)).card : Int) = 36 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [htr, hA1p, hA2p, hEp, hA1pp, hA2pp, hEpp, irrepDim] <;> norm_num

/-- Theorem 271.20: Sum of all six 26 x 26 projector traces equals 26. -/
theorem c26_irrep_trace_sum_26 :
    Matrix.trace (∑ Gamma ∈ allIrreps, irrepProj Gamma) = 26 := by
  rw [irrepProj_completeness]
  simp [Matrix.trace, Matrix.diag_apply]

end C26Spectral.D3hProjectors
