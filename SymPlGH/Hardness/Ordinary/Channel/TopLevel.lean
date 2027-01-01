module

public import SymPlGH.Hardness.Ordinary.Channel.TopBTwo
public import SymPlGH.Hardness.Ordinary.Channel.TopFields
public import SymPlGH.Hardness.Ordinary.Channel.UniversalClass
public import SymPlGH.Hardness.Ordinary.Chart.ChartNested
public import SymPlGH.Hardness.Ordinary.ClassAdjoinableReal
public import SymPlGH.Hardness.Ordinary.ClassLattice

@[expose] public section

attribute [local simp] Function.swap

/-!
# The top level of the triangle channel and the universal case at its factors

Section 33 with Section 33 and Lemma 35.5: at an ordinary lift `L` of a nonhard
presentation with unit diagonal core, the exact adjoinable class matrices form
a level of the triangle channel with `H = L.core` (`topLevel`), and the
universal case holds at every tensor factor of this level
(`exists_top_universalAt`).

The fields of the level:

* `B₂` is exact adjoinable (`exactAdjoinable_bTwoRe`);
* closure under the opposite diamond, the Schur and matrix products, positive
  rational multiples, supports and twin indicators (`ExactAdjoinable`);
* transitivity of supports and the kernel condition from the planar
  nonnegative theorem (`nonnegativeClass_of_realAdjoinable`, `TopFields`);
* the row unary (`Chart.rowUnary_exactAdjoinable`), the odd unary
  (`oddUnary_exactAdjoinable`), the lattice of adjoinable uniform
  equivalences (`latticeWidths_of_adjoinable`);
* the crossed tests at the access of the level
  (`Chart.CrossedTestsStatement`, `levelAccess_exactAdjoinable`).

The universal case at a factor is `Factor.universalAt_of_triangleClass` with
the class hypothesis `Factor.triangleClassAt_of_access` at the same access.
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Channel

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Hardness.Ordinary
open SymPlGH.Hardness.Sorted.Cycles
open scoped BigOperators Classical

variable {q : ℕ} {P : Presentation q}

/-- The core of an ordinary lift is symmetric. -/
theorem ordLift_core_symm (L : OrdLift P) (i j : Fin L.order) : L.core i j = L.core j i :=
  (congrFun (congrFun L.core_symmetric i) j).symm

/-- A real positive semidefinite matrix is symmetric. -/
theorem symm_of_posSemidef {ι : Type} [Fintype ι] {A : Matrix ι ι ℝ} (psd : A.PosSemidef)
    (a b : ι) : A a b = A b a := by
  have := congrFun (congrFun psd.isHermitian a) b
  simpa [Matrix.conjTranspose_apply] using this.symm

/-- **The twin indicator of an exact adjoinable matrix** with constant positive
diagonal, nonnegative and positive semidefinite. -/
theorem exactAdjoinable_twinInd {L : OrdLift P} {A : Matrix (Fin L.order) (Fin L.order) ℝ} {c : ℝ}
    (hA : ExactAdjoinable L A) (nn : ∀ a b, 0 ≤ A a b) (psd : A.PosSemidef) (hd : ∀ a, A a a = c)
    (c0 : 0 < c) : ExactAdjoinable L (twinInd A c) := by
  let a₀ : Fin L.order := ⟨0, L.order_pos⟩
  obtain ⟨γ, hγ⟩ := (exactAdjoinable_iff.mp hA).2 a₀ a₀
  rw [hd] at hγ
  have hB := hA.smul γ⁻¹ c⁻¹ (by rw [map_inv₀, hγ, Complex.ofReal_inv])
  have le1 : ∀ a b, c⁻¹ * A a b ≤ 1 := fun a b => by
    have h := psd_entry_sq_le psd a b
    rw [hd, hd] at h
    have : A a b ≤ c := abs_le_of_sq_le_sq' (by nlinarith) c0.le |>.2
    rw [inv_mul_le_iff₀ c0, mul_one]
    exact this
  have hT := hB.twin (fun a b => mul_nonneg (inv_nonneg.mpr c0.le) (nn a b)) le1
  have e : twinInd A c = fun a b => if c⁻¹ * A a b = 1 then (1 : ℝ) else 0 := by
    ext a b
    simp only [twinInd, Matrix.of_apply]
    have iff : c⁻¹ * A a b = 1 ↔ A a b = c := by
      rw [inv_mul_eq_one₀ c0.ne', eq_comm]
    by_cases h : A a b = c
    · rw [ite_eq_left h, ite_eq_left (iff.mpr h)]
    · rw [ite_eq_right h, ite_eq_right (mt iff.mp h)]
  rw [e]
  exact hT

/-- **The top level of the triangle channel** at an ordinary lift of a nonhard
presentation with unit diagonal core: `H = L.core` and the available binaries
are the exact adjoinable class matrices. -/
def topLevelAt (L : OrdLift P) (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    (crossed : Chart.CrossedTestsAt L) : ChannelLevel (Fin L.order) where
  H := L.core
  hadamard := SymPlGH.Hardness.Ordinary.core_isHadamard
  symm := ordLift_core_symm L
  diag := hdiag
  Av := ExactAdjoinable L
  bTwo_mem := exactAdjoinable_bTwoRe L hdiag
  diamond_mem := fun {A} hA hs => by
    rw [← SymPlGH.Hardness.Ordinary.realDiam_eq_realOppositeDiamond]
    exact hA.diam fun a b => hs.apply b a
  schur_mem := fun hA hB => hA.had hB
  mul_mem := fun hA hB => hA.mul hB
  smul_mem := fun {A} {c} hA _ => by
    have h := hA.smul (c : Qbar) (c : ℝ) (by simp)
    convert h using 1
  support_mem := fun {A} hA _ => by
    have e : supportInd A = fun a b => if A a b ≠ 0 then (1 : ℝ) else 0 := by
      ext a b
      simp only [supportInd, Matrix.of_apply]
      by_cases h : A a b = 0
      · rw [ite_eq_left h, ite_eq_right (not_not.mpr h)]
      · rw [ite_eq_right h, ite_eq_left h]
    rw [e]
    exact hA.supp
  twin_mem := fun hA nn psd hd c0 => exactAdjoinable_twinInd hA nn psd hd c0
  supportTrans := fun {A} {c} hA nn psd hd c0 =>
    supportTrans_of_nonnegativeClass c0 hd psd nn
      (nonnegativeClass_of_realAdjoinable nh hA.real_adjoinable (symm_of_posSemidef psd) nn)
  kernel := fun {A} {c} hA nn psd hd c0 =>
    kernel_of_nonnegativeClass c0 hd psd nn
      (nonnegativeClass_of_realAdjoinable nh hA.real_adjoinable (symm_of_posSemidef psd) nn)
  rowUnary := fun hA nn pos => Chart.rowUnary_exactAdjoinable nh hA nn pos
  oddUnary := oddUnary_exactAdjoinable fun hA nn pos => Chart.rowUnary_exactAdjoinable nh hA nn pos
  lattice := fun {X Y a b c} hX hY wa wb wc => by
    obtain ⟨c', d, wc', wd, h⟩ := latticeWidths_of_adjoinable_core nh X Y wa wb
      hX.real_adjoinable hY.real_adjoinable
    have e : c' = c := by
      rw [← wc' ⟨0, L.order_pos⟩, wc ⟨0, L.order_pos⟩]
    exact ⟨d, wd, e ▸ h⟩
  crossed := crossed

/-- **The top level of the triangle channel**, from the crossed tests at every level. -/
def topLevel (L : OrdLift P) (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    (crossed : Chart.CrossedTestsStatement) : ChannelLevel (Fin L.order) :=
  topLevelAt L hdiag nh (crossed.at nh L)

/-- **(Theorem 33.4) at the top level** (consumed by Theorem 33.4): at an ordinary lift
of a nonhard presentation with unit diagonal core there is a level of the
triangle channel with `H = L.core` at whose every tensor factor the universal
case holds. -/
theorem exists_top_universalAt_exact (crossed : Chart.CrossedTestsExact)
    (matchgate : MatchgateExtraction)
    (cut : ∀ {e m : ℕ} (group : Fin e → Fin m) (C : PlaneClass group), CutBinaries C)
    (P : Presentation q) (L : OrdLift P) (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P) :
    ∃ Top : ChannelLevel (Fin L.order), Top.H = L.core ∧
      ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] (F : Factor Top α), F.UniversalAt :=
  ⟨topLevelAt L hdiag nh (crossed P nh L), rfl, fun F =>
    F.universalAt_of_triangleClass (F.triangleClassAt_of_access P nh (levelAccess_exactAdjoinable L)
      (fun _ hA hs nn => nonnegativeClass_of_realAdjoinable nh hA.real_adjoinable hs nn)
      matchgate cut)⟩

/-- **(Theorem 33.4) at the top level**, from the crossed tests at every level. -/
theorem exists_top_universalAt (crossed : Chart.CrossedTestsStatement)
    (matchgate : MatchgateExtraction)
    (cut : ∀ {e m : ℕ} (group : Fin e → Fin m) (C : PlaneClass group), CutBinaries C)
    (P : Presentation q) (L : OrdLift P) (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P) :
    ∃ Top : ChannelLevel (Fin L.order), Top.H = L.core ∧
      ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] (F : Factor Top α), F.UniversalAt :=
  exists_top_universalAt_exact crossed.exact matchgate cut P L hdiag nh

end SymPlGH.Hardness.Ordinary.Channel
