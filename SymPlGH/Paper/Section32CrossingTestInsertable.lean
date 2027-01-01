module

public import SymPlGH.Paper.Section32CrossingTest
public import SymPlGH.Hardness.Ordinary.ResidualOCodeTest
public import SymPlGH.Hardness.Ordinary.Channel.Meet
public import SymPlGH.Hardness.Ordinary.Chart.ActualMoments
public import SymPlGH.Hardness.Ordinary.Chart.Saturation
public import SymPlGH.Problem.NonnegativeConstantDiagonalForm
public import SymPlGH.Paper.Section31InsertableLists

/-!
# The crossing test for insertable matrices (Lemma 32.5)

Lemma 32.5 of the paper as printed, for the problem of the matrix of an ordinary presentation `P`
with Hadamard factor `L.core`: the insertable matrices on indices are the exact adjoinable class
matrices (`ExactAdjoinable L`), which have access to the problem of `P`
(`levelAccess_exactAdjoinable`). The quotient wire of `ann(X)` has a crossing when `X` is a
saturated partition (parts of `a` indices, parts of `ann(X)` of `e` indices, `a e = m`) that refines
`ann(X)` and whose indicator is insertable.

* `exactAdjoinable_classAverage`: the class average of a partition of uniform width with an
  insertable indicator is insertable.
* `exactAdjoinable_annihilatorIndicator`: if the indicator of `X` is insertable, so is the
  indicator of `ann(X)` (Section 32.2): it is the indicator of the entries equal to `1` of the
  diamond of the average of `X` divided by its diagonal entry `m`.
* `crossingTest_insertable`: **Lemma 32.5**, both clauses, for the exact adjoinable matrices.
* `crossingTest_palette`: **Lemma 32.5**, both clauses, for the matrices insertable together with an
  arbitrary insertable list (a class palette carrying the edge, `PaletteInsertable`);
  here the indicator of `ann(X)` is a multiple of the diamond of the average of `X`
  (Lemma 32.4 with saturation).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.CrossingTestInsertable

open SymPlGH.Cable SymPlGH.Drawn SymPlGH.TwoSorted SymPlGH.Real SymPlGH.Core SymPlGH.Statement
open SymPlGH.GHStatement SymPlGH.Hardness.Ordinary SymPlGH.Problem.GraphMatrix
open SymPlGH.Hardness.Ordinary.Outer SymPlGH.Hardness.Ordinary.Channel
open SymPlGH.Hardness.Ordinary.NoPump SymPlGH.Paper.CrossingTestNonPSD
open scoped BigOperators Classical Matrix

variable {q : ℕ} {P : SymPlGH.GHStatement.Presentation q} {L : OrdLift P}

/-- The class average of a partition of uniform width whose indicator is insertable is
insertable. -/
theorem exactAdjoinable_classAverage (X : Setoid (Fin L.order)) (a : ℕ)
    (wX : ClassAverageWidth X a)
    (indX : ExactAdjoinable L (fun u v : Fin L.order => if X.r u v then (1 : ℝ) else 0)) :
    ExactAdjoinable L (matrixClassAverage X) := by
  have sm := indX.smul ((a : Qbar)⁻¹) ((a : ℝ)⁻¹) (qbar_natCast_inv a)
  rw [matrixClassAverage_eq X a wX]
  exact sm

/-- **The annihilator of an insertable partition** (Section 32.2): if the indicator of `X` is
insertable, so is the indicator of `ann(X)`. -/
theorem exactAdjoinable_annihilatorIndicator (X : Setoid (Fin L.order)) (a : ℕ)
    (wX : ClassAverageWidth X a)
    (indX : ExactAdjoinable L (fun u v : Fin L.order => if X.r u v then (1 : ℝ) else 0)) :
    ExactAdjoinable L
      (fun u v : Fin L.order =>
        if (hadamardColumnDual L.core (core_isHadamard (L := L)) X).r u v then (1 : ℝ) else 0) := by
  have hH := core_isHadamard (L := L)
  set E := hadamardColumnDual L.core hH X
  have avg := exactAdjoinable_classAverage X a wX indX
  have hsym : ∀ u v, matrixClassAverage X u v = matrixClassAverage X v u := by
    intro u v
    simp only [matrixClassAverage_eq X a wX]
    by_cases h : X.r u v
    · simp [h, X.symm h]
    · have h' : ¬ X.r v u := fun h' => h (X.symm h')
      simp [h, h']
  have dExact := avg.diam hsym
  rw [realDiam_eq_realOppositeDiamond] at dExact
  set D := realOppositeDiamond L.core (matrixClassAverage X)
  set c : ℝ := (Fintype.card (Fin L.order) : ℝ)
  have c0 : c ≠ 0 := by
    simp only [c, Fintype.card_fin]; exact_mod_cast L.order_pos.ne'
  have psdX := classAverage_posSemidef_of_width X a wX
  have Dpsd : D.PosSemidef := realOppositeDiamond_posSemidef _ _ psdX (classAverage_nonneg X)
  have Dnn : ∀ u v, 0 ≤ D u v := realOppositeDiamond_nonnegative _ _ psdX
  have twinEq := twinInd_diamond_classAverage wX L.core hH
  have diag : ∀ u, D u u = c := by
    intro u
    have h := congrFun (congrFun twinEq u) u
    simp only [twinInd, indicator, Matrix.of_apply] at h
    rw [ite_eq_left (E.refl u)] at h
    by_contra hne
    rw [ite_eq_right hne] at h
    exact zero_ne_one h
  have sm := dExact.smul ((Fintype.card (Fin L.order) : Qbar)⁻¹) c⁻¹
    (qbar_natCast_inv (Fintype.card (Fin L.order)))
  have cpos : 0 < c := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm c0)
  have tw := sm.twin (fun u v => mul_nonneg (inv_nonneg.mpr cpos.le) (Dnn u v))
    (fun u v => by
      rw [inv_mul_le_iff₀ cpos, mul_one]
      exact posSemidef_entry_le_constantDiagonal D Dpsd c cpos.le diag u v)
  refine (congrArg (ExactAdjoinable L) ?_).mp tw
  funext u v
  have h := congrFun (congrFun twinEq u) v
  simp only [twinInd, indicator, Matrix.of_apply] at h
  have key : c⁻¹ * D u v = 1 ↔ D u v = c := by
    constructor
    · intro h1
      field_simp at h1
      linarith
    · intro h1
      rw [h1, inv_mul_cancel₀ c0]
  by_cases hE : E.r u v
  · rw [ite_eq_left hE] at h ⊢
    have : D u v = c := by
      by_contra hne; rw [ite_eq_right hne] at h; exact zero_ne_one h
    rw [ite_eq_left (key.mpr this)]
  · rw [ite_eq_right hE] at h ⊢
    have : ¬ D u v = c := by
      intro he; rw [ite_eq_left he] at h; exact one_ne_zero h
    rw [ite_eq_right (fun h1 => this (key.mp h1))]

/-- **Lemma 32.5 (the crossing test).** Suppose that the problem of `P` is not #P-hard and that
the quotient wire of `ann(X)` has a crossing: `X` is a saturated partition of the indices (parts of
`a` indices, the parts of `ann(X)` of `e` indices, `a e = m`) that refines `ann(X)`, and the
indicator of `X` is insertable. Let `Y` be an insertable symmetric matrix on indices with
nonnegative entries, and let `A(k, l) = ∑_{a ∈ k} ∑_{a' ∈ l} Y(a, a')` on the parts of `ann(X)`.
Then every component of `A` whose support is not bipartite has rank at most one; and if `Y` is
positive semidefinite, every component of `A` has rank at most one, that is,
`A(k, l)² = A(k, k) A(l, l)` at every nonzero entry of `A`. -/
theorem crossingTest_insertable (P : SymPlGH.GHStatement.Presentation q) (nonhard : ¬ IsTuringHard P) (L : OrdLift P)
    (X : Setoid (Fin L.order)) (a e : ℕ) (wX : ClassAverageWidth X a)
    (wE : ClassAverageWidth (hadamardColumnDual L.core (core_isHadamard (L := L)) X) e)
    (sat : a * e = L.order) (incl : X ≤ hadamardColumnDual L.core (core_isHadamard (L := L)) X)
    (indX : ExactAdjoinable L (fun u v : Fin L.order => if X.r u v then (1 : ℝ) else 0))
    (Y : Matrix (Fin L.order) (Fin L.order) ℝ) (avY : ExactAdjoinable L Y) (symmY : Y.IsSymm)
    (nnY : ∀ u v, 0 ≤ Y u v) :
    (∀ root, ¬ IsBipartiteSymmetricSupportComponent
        (partSums (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y) root →
      (symmetricPrincipalSupportMatrix
        (partSums (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y) root).rank ≤ 1) ∧
    (Y.PosSemidef → ∀ z z',
      outerSumR (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y z z' ≠ 0 →
      outerSumR (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y z z' *
          outerSumR (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y z' z =
        outerSumR (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y z z *
          outerSumR (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y z' z') := by
  have hH := core_isHadamard (L := L)
  have u₀ : Fin L.order := ⟨0, L.order_pos⟩
  have ha : a ≠ 0 := width_ne_zero X a wX u₀
  have he : e ≠ 0 := width_ne_zero _ e wE u₀
  have indE := exactAdjoinable_annihilatorIndicator X a wX indX
  have avX := exactAdjoinable_classAverage X a wX indX
  have avE := exactAdjoinable_classAverage _ e wE indE
  have scaled : ∀ (S : Setoid (Fin L.order)) (w : ℕ), ClassAverageWidth S w → w ≠ 0 →
      (w : ℝ) • matrixClassAverage S = fun u v : Fin L.order => if S.r u v then (1 : ℝ) else 0 := by
    intro S w wS hw
    have hw' : (w : ℝ) ≠ 0 := by exact_mod_cast hw
    ext u v
    rw [Matrix.smul_apply, smul_eq_mul, congrFun (congrFun (matrixClassAverage_eq S w wS) u) v,
      ← mul_assoc, mul_inv_cancel₀ hw', one_mul]
  have avXa : ExactAdjoinable L ((a : ℝ) • matrixClassAverage X) := by
    rw [scaled X a wX ha]; exact indX
  have avEe : ExactAdjoinable L
      ((e : ℝ) • matrixClassAverage (hadamardColumnDual L.core hH X)) := by
    rw [scaled _ e wE he]; exact indE
  have sat' : a * e = Fintype.card (Fin L.order) := by rw [Fintype.card_fin]; exact sat
  exact CrossingTestNonPSD.crossingTest P nonhard L.core hH core_symm_apply (ExactAdjoinable L)
    (levelAccess_exactAdjoinable L) X a e Y avX avE avXa avEe wX wE sat' incl avY symmY nnY

/-- **Lemma 32.5 (the crossing test).** Let `Pal` be an insertable list for the problem of `P` (a
class palette carrying the physical edge). Suppose that the problem of `P` is not #P-hard and that
the quotient wire of `ann(X)` has a crossing: `X` is a saturated partition of the indices (parts of
`a` indices, the parts of `ann(X)` of `e` indices, `a e = m`) that refines `ann(X)`, and the
indicator of `X` is insertable. Let `Y` be an insertable symmetric matrix on indices with
nonnegative entries, and let `A(k, l) = ∑_{a ∈ k} ∑_{a' ∈ l} Y(a, a')` on the parts of `ann(X)`.
Then every component of `A` whose support is not bipartite has rank at most one; and if `Y` is
positive semidefinite, every component of `A` has rank at most one, that is,
`A(k, l)² = A(k, k) A(l, l)` at every nonzero entry of `A`. -/
theorem crossingTest_palette (P : SymPlGH.GHStatement.Presentation q) (nonhard : ¬ IsTuringHard P)
    (L : OrdLift P) (Pal : ClassPalette P) (hedge : Pal.Carries (edgeQbar P))
    (X : Setoid (Fin L.order)) (a e : ℕ) (wX : ClassAverageWidth X a)
    (wE : ClassAverageWidth (hadamardColumnDual L.core (core_isHadamard (L := L)) X) e)
    (sat : a * e = L.order) (incl : X ≤ hadamardColumnDual L.core (core_isHadamard (L := L)) X)
    (indX : PaletteInsertable L Pal (fun u v : Fin L.order => if X.r u v then (1 : ℝ) else 0))
    (Y : Matrix (Fin L.order) (Fin L.order) ℝ) (avY : PaletteInsertable L Pal Y) (symmY : Y.IsSymm)
    (nnY : ∀ u v, 0 ≤ Y u v) :
    (∀ root, ¬ IsBipartiteSymmetricSupportComponent
        (partSums (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y) root →
      (symmetricPrincipalSupportMatrix
        (partSums (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y) root).rank ≤ 1) ∧
    (Y.PosSemidef → ∀ z z',
      outerSumR (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y z z' ≠ 0 →
      outerSumR (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y z z' *
          outerSumR (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y z' z =
        outerSumR (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y z z *
          outerSumR (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y z' z') := by
  have hH := core_isHadamard (L := L)
  set E := hadamardColumnDual L.core hH X with hE
  have u₀ : Fin L.order := ⟨0, L.order_pos⟩
  have ha : a ≠ 0 := width_ne_zero X a wX u₀
  have he : e ≠ 0 := width_ne_zero _ e wE u₀
  have sat' : a * e = Fintype.card (Fin L.order) := by rw [Fintype.card_fin]; exact sat
  -- the average of `X`
  obtain ⟨Pal₁, ext₁, avX⟩ := indX.exists_smul ((a : Qbar)⁻¹) ((a : ℝ)⁻¹) (qbar_natCast_inv a)
  rw [← matrixClassAverage_eq X a wX] at avX
  -- its diamond, a multiple of the indicator of `ann(X)`
  have hsym : ∀ u v, matrixClassAverage X u v = matrixClassAverage X v u := by
    intro u v
    simp only [matrixClassAverage_eq X a wX]
    by_cases h : X.r u v
    · simp [h, X.symm h]
    · have h' : ¬ X.r v u := fun h' => h (X.symm h')
      simp [h, h']
  obtain ⟨Pal₂, ext₂, dX⟩ := avX.exists_diam (ext₁ _ hedge) hsym
  rw [realDiam_eq_realOppositeDiamond] at dX
  have hdiam := (dual_eq_of_available_uniform_widths L.core hH X E a e (Nat.pos_of_ne_zero ha)
    wX wE le_rfl sat').2
  set m : ℕ := Fintype.card (Fin L.order)
  have m0 : (m : ℝ) ≠ 0 := by
    simp only [m, Fintype.card_fin]; exact_mod_cast L.order_pos.ne'
  obtain ⟨Pal₃, ext₃, indE₀⟩ := dX.exists_smul ((m : Qbar)⁻¹) ((m : ℝ)⁻¹) (qbar_natCast_inv m)
  have indE : PaletteInsertable L Pal₃ (fun u v : Fin L.order => if E.r u v then (1 : ℝ) else 0) := by
    refine (congrArg (PaletteInsertable L Pal₃) ?_).mp indE₀
    funext u v
    rw [hdiam u v]
    split_ifs
    · exact inv_mul_cancel₀ m0
    · ring
  -- the average of `ann(X)`
  obtain ⟨Pal₄, ext₄, avE⟩ := indE.exists_smul ((e : Qbar)⁻¹) ((e : ℝ)⁻¹) (qbar_natCast_inv e)
  rw [← matrixClassAverage_eq E e wE] at avE
  have ext : Pal.Extends Pal₄ := ext₁.trans (ext₂.trans (ext₃.trans ext₄))
  have scaled : ∀ (S : Setoid (Fin L.order)) (w : ℕ), ClassAverageWidth S w → w ≠ 0 →
      (w : ℝ) • matrixClassAverage S = fun u v : Fin L.order => if S.r u v then (1 : ℝ) else 0 := by
    intro S w wS hw
    have hw' : (w : ℝ) ≠ 0 := by exact_mod_cast hw
    ext u v
    rw [Matrix.smul_apply, smul_eq_mul, congrFun (congrFun (matrixClassAverage_eq S w wS) u) v,
      ← mul_assoc, mul_inv_cancel₀ hw', one_mul]
  have avXa : PaletteInsertable L Pal₄ ((a : ℝ) • matrixClassAverage X) := by
    rw [scaled X a wX ha]; exact indX.mono ext
  have avEe : PaletteInsertable L Pal₄ ((e : ℝ) • matrixClassAverage E) := by
    rw [scaled E e wE he]; exact indE.mono ext₄
  exact CrossingTestNonPSD.crossingTest P nonhard L.core hH core_symm_apply (PaletteInsertable L Pal₄)
    (levelAccess_insertable L Pal₄ (ext _ hedge)) X a e Y ((avX.mono ext₂).mono (ext₃.trans ext₄))
    avE avXa avEe wX wE sat' incl (avY.mono ext) symmY nnY

end SymPlGH.Paper.CrossingTestInsertable
