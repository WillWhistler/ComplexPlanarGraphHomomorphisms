module

public import SymPlGH.Structure.Sheet.Presentation
public import SymPlGH.Structure.Lift.Tests

@[expose] public section

attribute [local simp] Function.swap

/-!
# A presentation passes the rank test

Section 47: the table of a passing presentation has the
rank of its class quotient `H ⊗ W(κ_1) ⊗ ⋯ ⊗ W(κ_e)`, which is invertible
since `H H* = m` and `det W(κ) = 1 - κ² ≠ 0` for `κ ≠ ±1`.

* `rankTest_of_factor`: a table `A(x, y) = α_x β_y Q(L x, C y)` with nonzero
  `α, β`, onto labels `L, C` and an invertible `Q` has its proportional
  classes on each shore exactly the fibres of the labels, so both class counts
  are the number of labels, and its rank is that number too.
* `GridPresentation.rank_test`: the table of any presentation passes the rank
  test (`SymPlGH.Structure.RankTest`), with `|Core| · 2^e` classes on each
  shore (`GridPresentation.rowClassCount_eq`,
  `GridPresentation.columnClassCount_eq`).
-/

noncomputable section

namespace SymPlGH.Paper.Choices

open SymPlGH.Structure
open scoped BigOperators Matrix

variable {l r : ℕ}

section Factor

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- In a table `α_x β_y Q(L x, C y)` with onto column labels and `Q` with a
right inverse, two rows are proportional exactly when they have the same label. -/
theorem rowsProportional_iff_label (A : Fin l → Fin r → ℂ) (α : Fin l → ℂ) (β : Fin r → ℂ)
    (L : Fin l → N) (C : Fin r → N) (Q Q' : Matrix N N ℂ) (hα : ∀ x, α x ≠ 0)
    (hβ : ∀ y, β y ≠ 0) (hC : Function.Surjective C) (hQ : Q * Q' = 1)
    (hA : ∀ x y, A x y = α x * β y * Q (L x) (C y)) (x x' : Fin l) :
    RowsProportional A x x' ↔ L x = L x' := by
  constructor
  · rintro ⟨c, -, hc⟩
    set k := c * α x' / α x
    have hrow : ∀ n, Q (L x) n = k * Q (L x') n := by
      intro n
      obtain ⟨y, rfl⟩ := hC n
      have e := hc y
      rw [hA, hA] at e
      have e' : α x * Q (L x) (C y) = c * α x' * Q (L x') (C y) :=
        mul_right_cancel₀ (hβ y) (by linear_combination e)
      simp only [k]
      rw [div_mul_eq_mul_div, eq_div_iff (hα x)]
      linear_combination e'
    by_contra hne
    have e1 := congrFun (congrFun hQ (L x)) (L x)
    have e2 := congrFun (congrFun hQ (L x')) (L x)
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at e1
    rw [Matrix.mul_apply, Matrix.one_apply_ne (Ne.symm hne)] at e2
    simp_rw [hrow, mul_assoc] at e1
    rw [← Finset.mul_sum, e2, mul_zero] at e1
    exact zero_ne_one e1
  · intro h
    refine ⟨α x / α x', div_ne_zero (hα x) (hα x'), fun y => ?_⟩
    rw [hA, hA, h]
    field_simp [hα x']

/-- The number of row classes of `α_x β_y Q(L x, C y)` is the number of labels. -/
theorem rowClassCount_eq_of_factor (A : Fin l → Fin r → ℂ) (α : Fin l → ℂ) (β : Fin r → ℂ)
    (L : Fin l → N) (C : Fin r → N) (Q Q' : Matrix N N ℂ) (hα : ∀ x, α x ≠ 0)
    (hβ : ∀ y, β y ≠ 0) (hL : Function.Surjective L) (hC : Function.Surjective C)
    (hQ : Q * Q' = 1) (hA : ∀ x y, A x y = α x * β y * Q (L x) (C y)) :
    rowClassCount A = Fintype.card N := by
  classical
  have prop := rowsProportional_iff_label A α β L C Q Q' hα hβ hC hQ hA
  have image : Finset.univ.image (rowRep A) =
      Finset.univ.image fun n => rowRep A (Function.surjInv hL n) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨L x, rowRep_eq_of_proportional ?_⟩
      rw [prop, Function.surjInv_eq hL]
    · rintro ⟨n, rfl⟩
      exact ⟨_, rfl⟩
  have injective : Function.Injective fun n => rowRep A (Function.surjInv hL n) := by
    intro n n' h
    have := (prop _ _).mp ((rowsProportional_iff_rowRep_eq A _ _).mpr h)
    rwa [Function.surjInv_eq hL, Function.surjInv_eq hL] at this
  unfold rowClassCount
  rw [image, Finset.card_image_of_injective _ injective, Finset.card_univ]

/-- The rank of `α_x β_y Q(L x, C y)` is the number of labels: the table is
`X Q Y` and `Q` is `X' A Y'` for matrices `X, X', Y, Y'`. -/
theorem rank_eq_of_factor (A : Fin l → Fin r → ℂ) (α : Fin l → ℂ) (β : Fin r → ℂ)
    (L : Fin l → N) (C : Fin r → N) (Q Q' : Matrix N N ℂ) (hα : ∀ x, α x ≠ 0)
    (hβ : ∀ y, β y ≠ 0) (hL : Function.Surjective L) (hC : Function.Surjective C)
    (hQ : Q * Q' = 1) (hA : ∀ x y, A x y = α x * β y * Q (L x) (C y)) :
    (Matrix.of A).rank = Fintype.card N := by
  classical
  let X : Matrix (Fin l) N ℂ := Matrix.of fun x n => if L x = n then α x else 0
  let Y : Matrix N (Fin r) ℂ := Matrix.of fun n y => if C y = n then β y else 0
  let X' : Matrix N (Fin l) ℂ :=
    Matrix.of fun n x => if x = Function.surjInv hL n then (α x)⁻¹ else 0
  let Y' : Matrix (Fin r) N ℂ :=
    Matrix.of fun y n => if y = Function.surjInv hC n then (β y)⁻¹ else 0
  have hAXY : Matrix.of A = X * Q * Y := by
    ext x y
    simp only [Matrix.of_apply, Matrix.mul_apply, X, Y, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hA]
    ring
  have hQXY : Q = X' * Matrix.of A * Y' := by
    ext n n'
    simp only [Matrix.of_apply, Matrix.mul_apply, X', Y', ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hA, Function.surjInv_eq hL, Function.surjInv_eq hC]
    field_simp [hα (Function.surjInv hL n), hβ (Function.surjInv hC n')]
  have unit : IsUnit Q := ⟨⟨Q, Q', hQ, mul_eq_one_comm.mp hQ⟩, rfl⟩
  apply le_antisymm
  · rw [hAXY, ← Matrix.rank_of_isUnit Q unit]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · rw [← Matrix.rank_of_isUnit Q unit]
    conv_lhs => rw [hQXY]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- A table `α_x β_y Q(L x, C y)` with nonzero `α, β`, onto labels and an
invertible `Q` passes the rank test, with one class per label on each shore. -/
theorem rankTest_of_factor (A : Fin l → Fin r → ℂ) (α : Fin l → ℂ) (β : Fin r → ℂ)
    (L : Fin l → N) (C : Fin r → N) (Q Q' : Matrix N N ℂ) (hα : ∀ x, α x ≠ 0)
    (hβ : ∀ y, β y ≠ 0) (hL : Function.Surjective L) (hC : Function.Surjective C)
    (hQ : Q * Q' = 1) (hA : ∀ x y, A x y = α x * β y * Q (L x) (C y)) :
    RankTest A ∧ rowClassCount A = Fintype.card N ∧
      rowClassCount (transposeTable A) = Fintype.card N := by
  have rows := rowClassCount_eq_of_factor A α β L C Q Q' hα hβ hL hC hQ hA
  have hQ' : Qᵀ * Q'ᵀ = 1 := by
    rw [← Matrix.transpose_mul, mul_eq_one_comm.mp hQ, Matrix.transpose_one]
  have cols := rowClassCount_eq_of_factor (transposeTable A) β α C L Qᵀ Q'ᵀ hβ hα hC hL hQ'
    (fun y x => by rw [transposeTable, hA, Matrix.transpose_apply]; ring)
  exact ⟨⟨rows.trans cols.symm, (rank_eq_of_factor A α β L C Q Q' hα hβ hL hC hQ hA).trans
    rows.symm⟩, rows, cols⟩

end Factor

section Word

variable {E : Type} [Fintype E] [DecidableEq E]

/-- The inverse of `W(κ)`, `(1 - κ²)⁻¹ [[1, -κ], [-κ, 1]]`, at one axis. -/
def axisInverse (κ : ℂ) (b b' : Bool) : ℂ :=
  if b = b' then (1 - κ ^ 2)⁻¹ else -κ * (1 - κ ^ 2)⁻¹

/-- The inverse of the word factor `W(κ_1) ⊗ ⋯ ⊗ W(κ_e)`. -/
def wordInverse (κ : E → ℂ) (u t : E → Bool) : ℂ :=
  ∏ j, axisInverse (κ j) (u j) (t j)

theorem sum_axis_mul_axisInverse {κ : ℂ} (h : 1 - κ ^ 2 ≠ 0) (b b' : Bool) :
    ∑ c : Bool, (if b = c then 1 else κ) * axisInverse κ c b' = if b = b' then 1 else 0 := by
  cases b <;> cases b' <;>
    simp [axisInverse] <;> field_simp <;> ring

/-- `W(κ) ⊗ ⋯` times its inverse is the identity on words. -/
theorem sum_wordFactor_mul_wordInverse (κ : E → ℂ) (hκ : ∀ j, 1 - κ j ^ 2 ≠ 0)
    (s t : E → Bool) :
    ∑ u, wordFactor κ s u * wordInverse κ u t = if s = t then 1 else 0 := by
  have e : ∀ u : E → Bool, wordFactor κ s u * wordInverse κ u t =
      ∏ j, (if s j = u j then 1 else κ j) * axisInverse (κ j) (u j) (t j) := by
    intro u
    rw [wordFactor, wordInverse, ← Finset.prod_mul_distrib]
  simp_rw [e]
  have swap := Finset.prod_univ_sum (fun _ : E => (Finset.univ : Finset Bool))
    (fun j c => (if s j = c then 1 else κ j) * axisInverse (κ j) c (t j))
  rw [Fintype.piFinset_univ] at swap
  rw [← swap]
  simp_rw [sum_axis_mul_axisInverse (hκ _)]
  by_cases hst : s = t
  · subst hst
    simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hst
    simp only [hst, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

end Word

section Presentation

variable {A : Fin l → Fin r → ℂ}

namespace PresentationQuotient

variable (G : GridPresentation A)

/-- The class quotient `H ⊗ W(κ_1) ⊗ ⋯ ⊗ W(κ_e)` of a presentation, indexed
by core label and word. -/
def quotient : Matrix (G.Core × (G.Axis → Bool)) (G.Core × (G.Axis → Bool)) ℂ :=
  fun p p' => G.core p.1 p'.1 * wordFactor G.axis p.2 p'.2

/-- Its inverse `m⁻¹ H* ⊗ W(κ_1)⁻¹ ⊗ ⋯`. -/
def quotientInverse :
    Matrix (G.Core × (G.Axis → Bool)) (G.Core × (G.Axis → Bool)) ℂ :=
  fun p p' => star (G.core p'.1 p.1) / (Fintype.card G.Core : ℂ) *
    wordInverse G.axis p.2 p'.2

theorem one_sub_sq_ne_zero (j : G.Axis) : 1 - G.axis j ^ 2 ≠ 0 := by
  have e : 1 - G.axis j ^ 2 = (1 - G.axis j) * (1 + G.axis j) := by ring
  rw [e]
  refine mul_ne_zero (sub_ne_zero.mpr (G.axis_ne_one j).symm) ?_
  intro h
  exact G.axis_ne_neg_one j (by linear_combination h)

theorem sum_core_mul_star (a a' : G.Core) :
    ∑ b, G.core a b * (star (G.core a' b) / (Fintype.card G.Core : ℂ)) =
      if a = a' then 1 else 0 := by
  have hm : (Fintype.card G.Core : ℂ) ≠ 0 := by
    have : 0 < Fintype.card G.Core := Fintype.card_pos_iff.mpr ⟨a⟩
    exact_mod_cast this.ne'
  have h := congrFun (congrFun G.hadamard a) a'
  rw [Matrix.mul_apply] at h
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul] at h
  simp_rw [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, h]
  split_ifs <;> field_simp

/-- `H ⊗ W(κ)` is invertible. -/
theorem quotient_mul_inverse : quotient G * quotientInverse G = 1 := by
  ext ⟨a, s⟩ ⟨a', s'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [quotient, quotientInverse]
  have e : ∀ b u, G.core a b * wordFactor G.axis s u *
      (star (G.core a' b) / (Fintype.card G.Core : ℂ) * wordInverse G.axis u s') =
      (G.core a b * (star (G.core a' b) / (Fintype.card G.Core : ℂ))) *
        (wordFactor G.axis s u * wordInverse G.axis u s') := fun _ _ => by ring
  simp_rw [e, ← Finset.mul_sum, ← Finset.sum_mul,
    sum_wordFactor_mul_wordInverse G.axis (one_sub_sq_ne_zero G), sum_core_mul_star G,
    Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

end PresentationQuotient

open PresentationQuotient in
/-- A matrix with a grid presentation passes the rank test, and its rows and its columns both fall
into `|core| · 2^|axis|` classes. -/
theorem _root_.SymPlGH.Structure.GridPresentation.rankTest_and_counts (G : GridPresentation A) :
    RankTest A ∧ rowClassCount A = Fintype.card G.Core * 2 ^ Fintype.card G.Axis ∧
      rowClassCount (transposeTable A) = Fintype.card G.Core * 2 ^ Fintype.card G.Axis := by
  have card : Fintype.card (G.Core × (G.Axis → Bool)) =
      Fintype.card G.Core * 2 ^ Fintype.card G.Axis := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool]
  rw [← card]
  refine rankTest_of_factor A (fun x => G.scale * G.leftPhase x) G.rightPhase
    (fun x => (G.leftCore x, G.leftWord x)) (fun y => (G.rightCore y, G.rightWord y))
    (quotient G) (quotientInverse G)
    (fun x => mul_ne_zero G.scale_ne_zero ((G.leftPhase_torsion x).isUnit.ne_zero))
    (fun y => (G.rightPhase_torsion y).isUnit.ne_zero)
    (fun p => ?_) (fun p => ?_) (quotient_mul_inverse G) (fun x y => ?_)
  · obtain ⟨x, hx, hs⟩ := G.left_onto p.1 p.2
    exact ⟨x, Prod.ext hx hs⟩
  · obtain ⟨y, hy, hu⟩ := G.right_onto p.1 p.2
    exact ⟨y, Prod.ext hy hu⟩
  · rw [G.entry x y, quotient]
    ring

/-- The table of any presentation passes the rank test of Theorem 20.2: its
class quotient `H ⊗ W(κ_1) ⊗ ⋯ ⊗ W(κ_e)` is invertible. -/
theorem _root_.SymPlGH.Structure.GridPresentation.rank_test (G : GridPresentation A) : RankTest A :=
  G.rankTest_and_counts.1

/-- A presented table has `|Core| · 2^e` proportional row classes. -/
theorem _root_.SymPlGH.Structure.GridPresentation.rowClassCount_eq (G : GridPresentation A) :
    rowClassCount A = Fintype.card G.Core * 2 ^ Fintype.card G.Axis :=
  G.rankTest_and_counts.2.1

/-- A presented table has `|Core| · 2^e` proportional column classes. -/
theorem _root_.SymPlGH.Structure.GridPresentation.columnClassCount_eq (G : GridPresentation A) :
    rowClassCount (transposeTable A) = Fintype.card G.Core * 2 ^ Fintype.card G.Axis :=
  G.rankTest_and_counts.2.2

end Presentation

end SymPlGH.Paper.Choices
