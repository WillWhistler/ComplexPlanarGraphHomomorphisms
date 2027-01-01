module

public import SymPlGH.Paper.Section15StepsLiftsSecondWayPass
public import SymPlGH.Paper.Section15StepsLiftsCarryScaled

/-!
# Section 15.11, Lemma 15.48 ((10d)): the projection onto `Z` and the second way as a partial isometry

On `M ⊗ Y^♮ ⊗ H`, `Π_Z = (l(p_c) ⊗ 1 ⊗ 1)(r_M ⊗_𝒩 l_Y ⊗ 1)(1 ⊗ r_Y ⊗_𝒩 l_H)(1 ⊗ 1 ⊗ r(p_c))` (`zOp`) is an orthogonal
projection, a product of four commuting projections; the raw second way satisfies `(c^Z)^* c^Z = 1 ⊗ Π_Z` and
`c^Z (c^Z)^* = Π_Z ⊗ 1`, and is fixed by `Π_Z` on both sides.

* `zOp`, `zOp_idem`, `secondPassRaw_gram_kron`, `zOp_herm`, `secondPassRaw_fix_right`, `secondPassRaw_fix_left`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 512

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Reassoc

variable {A A' B B' C C' : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype B]
  [DecidableEq B] [Fintype B'] [DecidableEq B'] [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C']

/-- Maps of the first two and of the last two of three wires commute when they commute on the middle wire. -/
theorem kron_left_right_comm (X : Matrix A A ℂ) (Bl Br : Matrix B B ℂ) (Z : Matrix C C ℂ) (h : Bl * Br = Br * Bl) :
    ((X ⊗ₖ Bl) ⊗ₖ (1 : Matrix C C ℂ)) *
        (((1 : Matrix A A ℂ) ⊗ₖ (Br ⊗ₖ Z)).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) =
      (((1 : Matrix A A ℂ) ⊗ₖ (Br ⊗ₖ Z)).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) *
        ((X ⊗ₖ Bl) ⊗ₖ (1 : Matrix C C ℂ)) := by
  rw [kron_one_kron_assoc, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one, Matrix.one_mul, h]

end Reassoc

section Bal

variable {F : CodeFamily Bool} {N : ℕ} {sort : Fin N → Bool}
  {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

/-- **Two products over `𝒩` on adjacent pairs commute** when the two actions on the middle wire commute. -/
theorem balanceWith_kron_comm (rA : (F.Tup sort → ℂ) → Matrix A A ℂ) (lB rB : (F.Tup sort → ℂ) → Matrix B B ℂ)
    (lC : (F.Tup sort → ℂ) → Matrix C C ℂ) (h : ∀ η η', lB η * rB η' = rB η' * lB η) :
    (balanceWith sort rA lB ⊗ₖ (1 : Matrix C C ℂ)) *
        (((1 : Matrix A A ℂ) ⊗ₖ balanceWith sort rB lC).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) =
      (((1 : Matrix A A ℂ) ⊗ₖ balanceWith sort rB lC).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) *
        (balanceWith sort rA lB ⊗ₖ (1 : Matrix C C ℂ)) := by
  unfold balanceWith
  rw [sum_smul_kronecker_left, sum_smul_kronecker_right, submatrix_sum_smul, Finset.sum_mul_sum,
    Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, kron_left_right_comm _ _ _ _ (h _ _),
    smul_comm]

end Bal

section Algebra

variable {A : Type} [Fintype A] [DecidableEq A]

theorem idem_mul_of_comm {a b : Matrix A A ℂ} (ha : a * a = a) (hb : b * b = b) (hab : a * b = b * a) :
    (a * b) * (a * b) = a * b := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc b a b, ← hab, Matrix.mul_assoc a b b, hb, ← Matrix.mul_assoc, ha]

theorem fixed_of_kron_eq {A' X : Type} [Fintype A'] [DecidableEq A'] [Fintype X] [DecidableEq X] [Nonempty X]
    {a b : Matrix A A' ℂ} (h : a ⊗ₖ (1 : Matrix X X ℂ) = b ⊗ₖ (1 : Matrix X X ℂ)) : a = b := by
  obtain ⟨x⟩ := ‹Nonempty X›
  ext i j
  have := congrFun (congrFun h (i, x)) (j, x)
  simpa [Matrix.kroneckerMap_apply] using this

end Algebra

section Shore

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin N → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo Ut : Type} [Fintype Xo] [DecidableEq Xo]
  [Fintype Ut] [DecidableEq Ut]

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

variable (M sort pc) in
/-- **The projection `Π_Z`** onto `M ⊗_𝒩 Y^♮ ⊗_𝒩 H` in `M ⊗ Y^♮ ⊗ H`, cut by the legs at the place. -/
def zOp (BY : BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) Ut) :
    Matrix ((Gm × Ut) × Gh) ((Gm × Ut) × Gh) ℂ :=
  ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
    (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) BY.l ⊗ₖ
      (1 : Matrix Gh Gh ℂ)) *
    (((1 : Matrix Gm Gm ℂ) ⊗ₖ balanceWith sort BY.r (adjLeft (Y := strType q [false]) (shoreFamily M) sort)).submatrix
      (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) *
    (((1 : Matrix Gm Gm ℂ) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ legHs (shoreKindCharts M) sort pc)

/-- **The legs commute with the two products over `𝒩` in `Π_Z`**, and are idempotent. -/
theorem zOp_legs_facts (hpc : IsPlace M sort pc)
    (BY : BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) Ut) :
    ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) = ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) ∧ (((1 : Matrix Gm Gm ℂ) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ legHs (shoreKindCharts M) sort pc) * (((1 : Matrix Gm Gm ℂ) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ legHs (shoreKindCharts M) sort pc) = (((1 : Matrix Gm Gm ℂ) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ legHs (shoreKindCharts M) sort pc) ∧ ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) BY.l ⊗ₖ (1 : Matrix Gh Gh ℂ)) = (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) BY.l ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) ∧ (((1 : Matrix Gm Gm ℂ) ⊗ₖ balanceWith sort BY.r (adjLeft (Y := strType q [false]) (shoreFamily M) sort)).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) * (((1 : Matrix Gm Gm ℂ) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ legHs (shoreKindCharts M) sort pc) = (((1 : Matrix Gm Gm ℂ) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ legHs (shoreKindCharts M) sort pc) * (((1 : Matrix Gm Gm ℂ) ⊗ₖ balanceWith sort BY.r (adjLeft (Y := strType q [false]) (shoreFamily M) sort)).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) ∧ ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (((1 : Matrix Gm Gm ℂ) ⊗ₖ balanceWith sort BY.r (adjLeft (Y := strType q [false]) (shoreFamily M) sort)).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) = (((1 : Matrix Gm Gm ℂ) ⊗ₖ balanceWith sort BY.r (adjLeft (Y := strType q [false]) (shoreFamily M) sort)).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) * ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) ∧ ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (((1 : Matrix Gm Gm ℂ) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ legHs (shoreKindCharts M) sort pc) = (((1 : Matrix Gm Gm ℂ) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ legHs (shoreKindCharts M) sort pc) * ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) ∧
      (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) BY.l ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (((1 : Matrix Gm Gm ℂ) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ legHs (shoreKindCharts M) sort pc) = (((1 : Matrix Gm Gm ℂ) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ legHs (shoreKindCharts M) sort pc) * (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) BY.l ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
  obtain ⟨hl, hr, -⟩ := isPlace_facts hpc
  have iL1 : ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) = ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, (hl _).1, Matrix.one_mul, Matrix.one_mul]
  have iL2 : (((1 : Matrix Gm Gm ℂ) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ legHs (shoreKindCharts M) sort pc) * (((1 : Matrix Gm Gm ℂ) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ legHs (shoreKindCharts M) sort pc) = (((1 : Matrix Gm Gm ℂ) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ legHs (shoreKindCharts M) sort pc) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, (hr _ _).1, Matrix.one_mul, Matrix.one_mul]
  have iB1 : (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) BY.l ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) BY.l ⊗ₖ (1 : Matrix Gh Gh ℂ)) = (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) BY.l ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, balanceWith_idem (isRightActionOf_adjRight _) BY.isLeftActionOf,
      Matrix.one_mul]
  have iS2 : (((1 : Matrix Gm Gm ℂ) ⊗ₖ balanceWith sort BY.r (adjLeft (Y := strType q [false]) (shoreFamily M) sort)).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) * (((1 : Matrix Gm Gm ℂ) ⊗ₖ balanceWith sort BY.r (adjLeft (Y := strType q [false]) (shoreFamily M) sort)).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) = (((1 : Matrix Gm Gm ℂ) ⊗ₖ balanceWith sort BY.r (adjLeft (Y := strType q [false]) (shoreFamily M) sort)).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) := by
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      balanceWith_idem BY.isRightActionOf (isLeftActionOf_adjLeft (sort := sort))]
  have c12 : ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) BY.l ⊗ₖ (1 : Matrix Gh Gh ℂ)) = (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) BY.l ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      balanceWith_commute_left (sort := sort) (lX' := BY.l)
        (fun η => adjLeft_adjRight_comm (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) pc η)]
  have c34 : (((1 : Matrix Gm Gm ℂ) ⊗ₖ balanceWith sort BY.r (adjLeft (Y := strType q [false]) (shoreFamily M) sort)).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) * (((1 : Matrix Gm Gm ℂ) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ legHs (shoreKindCharts M) sort pc) = (((1 : Matrix Gm Gm ℂ) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ legHs (shoreKindCharts M) sort pc) * (((1 : Matrix Gm Gm ℂ) ⊗ₖ balanceWith sort BY.r (adjLeft (Y := strType q [false]) (shoreFamily M) sort)).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) := by
    rw [← one_kron_kron_assoc, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      balanceWith_commute_right (sort := sort) (rX := BY.r)
        (fun η => (adjLeft_adjRight_comm (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false]) η pc).symm)]
  have c13 : ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (((1 : Matrix Gm Gm ℂ) ⊗ₖ balanceWith sort BY.r (adjLeft (Y := strType q [false]) (shoreFamily M) sort)).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) = (((1 : Matrix Gm Gm ℂ) ⊗ₖ balanceWith sort BY.r (adjLeft (Y := strType q [false]) (shoreFamily M) sort)).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) * ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
    have e : ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) = ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix (Ut × Gh) (Ut × Gh) ℂ))).submatrix
        (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
      rw [kron_one_kron_assoc, Matrix.one_kronecker_one]
    rw [e, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  have c14 : ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (((1 : Matrix Gm Gm ℂ) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ legHs (shoreKindCharts M) sort pc) = (((1 : Matrix Gm Gm ℂ) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ legHs (shoreKindCharts M) sort pc) * ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
    simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have c24 : (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) BY.l ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (((1 : Matrix Gm Gm ℂ) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ legHs (shoreKindCharts M) sort pc) = (((1 : Matrix Gm Gm ℂ) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ legHs (shoreKindCharts M) sort pc) * (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) BY.l ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_kronecker_one, Matrix.mul_one,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  exact ⟨iL1, iL2, c12, c34, c13, c14, c24⟩

/-- **`Π_Z` is idempotent**: a product of four commuting projections. -/
theorem zOp_idem (hpc : IsPlace M sort pc)
    (BY : BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) Ut) :
    zOp M sort pc BY * zOp M sort pc BY = zOp M sort pc BY := by
  obtain ⟨hl, hr, -⟩ := isPlace_facts hpc
  set L1 := (legMs (q := q) sort pc ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ) with hL1
  set B1 := balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) BY.l ⊗ₖ
      (1 : Matrix Gh Gh ℂ) with hB1
  set S2 := ((1 : Matrix Gm Gm ℂ) ⊗ₖ balanceWith sort BY.r (adjLeft (Y := strType q [false]) (shoreFamily M) sort)).submatrix
      (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) with hS2
  set L2 := ((1 : Matrix Gm Gm ℂ) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ legHs (shoreKindCharts M) sort pc with hL2
  have iL1 : L1 * L1 = L1 := by
    rw [hL1, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, (hl _).1, Matrix.one_mul, Matrix.one_mul]
  have iL2 : L2 * L2 = L2 := by
    rw [hL2, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, (hr _ _).1, Matrix.one_mul, Matrix.one_mul]
  have iB1 : B1 * B1 = B1 := by
    rw [hB1, ← Matrix.mul_kronecker_mul, balanceWith_idem (isRightActionOf_adjRight _) BY.isLeftActionOf,
      Matrix.one_mul]
  have iS2 : S2 * S2 = S2 := by
    rw [hS2, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      balanceWith_idem BY.isRightActionOf (isLeftActionOf_adjLeft (sort := sort))]
  have c12 : L1 * B1 = B1 * L1 := by
    rw [hL1, hB1, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      balanceWith_commute_left (sort := sort) (lX' := BY.l)
        (fun η => adjLeft_adjRight_comm (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) pc η)]
  have c34 : S2 * L2 = L2 * S2 := by
    rw [hS2, hL2, ← one_kron_kron_assoc, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      balanceWith_commute_right (sort := sort) (rX := BY.r)
        (fun η => (adjLeft_adjRight_comm (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false]) η pc).symm)]
  have c13 : L1 * S2 = S2 * L1 := by
    have e : L1 = ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix (Ut × Gh) (Ut × Gh) ℂ))).submatrix
        (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
      rw [hL1, kron_one_kron_assoc, Matrix.one_kronecker_one]
    rw [e, hS2, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  have c14 : L1 * L2 = L2 * L1 := by
    rw [hL1, hL2]; simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have c24 : B1 * L2 = L2 * B1 := by
    rw [hB1, hL2, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_kronecker_one, Matrix.mul_one,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  have c23 : B1 * S2 = S2 * B1 :=
    balanceWith_kron_comm _ BY.l BY.r _ (fun η η' => BY.comm η η')
  have iA : (L1 * B1) * (L1 * B1) = L1 * B1 := idem_mul_of_comm iL1 iB1 c12
  have iB : (S2 * L2) * (S2 * L2) = S2 * L2 := idem_mul_of_comm iS2 iL2 c34
  have cAB : (L1 * B1) * (S2 * L2) = (S2 * L2) * (L1 * B1) := by
    calc L1 * B1 * (S2 * L2) = L1 * (B1 * S2) * L2 := by simp only [Matrix.mul_assoc]
      _ = L1 * S2 * (B1 * L2) := by rw [c23]; simp only [Matrix.mul_assoc]
      _ = S2 * (L1 * L2) * B1 := by rw [c13, c24]; simp only [Matrix.mul_assoc]
      _ = S2 * L2 * (L1 * B1) := by rw [c14]; simp only [Matrix.mul_assoc]
  have e : zOp M sort pc BY = (L1 * B1) * (S2 * L2) := by
    simp only [zOp, hL1, hB1, hS2, hL2, Matrix.mul_assoc]
  rw [e]
  exact idem_mul_of_comm iA iB cAB

variable {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

/-- **The Gram matrix of the raw second way is `1 ⊗ Π_Z`.** -/
theorem secondPassRaw_gram_kron (Λ : LiftAt (shoreKindCharts M) sort pc Xo cX)
    (BY : BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) Ut)
    (u : Matrix (Λ.L × Ut) (Ut × Λ.L) ℂ) (hu2 : u * uᴴ = balanceWith sort Λ.bim.r BY.l)
    (hur : ∀ η, u * ((1 : Matrix Ut Ut ℂ) ⊗ₖ Λ.bim.r η) = ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ BY.r η) * u) :
    (secondPassRaw Λ u)ᴴ * secondPassRaw Λ u = (1 : Matrix Xo Xo ℂ) ⊗ₖ zOp M sort pc BY := by
  rw [secondPassRaw_gram Λ BY u hu2 hur, inXM_eq, inMU_eq, inUH_eq, inUH_eq, one_kron_kron_assoc]
  simp only [zOp, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- **`Π_Z` is self-adjoint**, as the co-Gram matrix of the raw second way. -/
theorem zOp_herm [Nonempty Xo] (Λ : LiftAt (shoreKindCharts M) sort pc Xo cX)
    (BY : BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) Ut)
    (u : Matrix (Λ.L × Ut) (Ut × Λ.L) ℂ) (hu1 : uᴴ * u = balanceWith sort BY.r Λ.bim.l)
    (hul : ∀ η, u * (BY.l η ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) = (Λ.bim.l η ⊗ₖ (1 : Matrix Ut Ut ℂ)) * u) :
    (zOp M sort pc BY)ᴴ = zOp M sort pc BY := by
  have h := secondPassRaw_cogram Λ BY u hu1 hul
  have k : (secondPassRaw Λ u * (secondPassRaw Λ u)ᴴ)ᴴ = secondPassRaw Λ u * (secondPassRaw Λ u)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
  rw [h, conjTranspose_kronecker, conjTranspose_one] at k
  exact fixed_of_kron_eq k

/-- **The raw second way is fixed by `Π_Z` on its source.** -/
theorem secondPassRaw_fix_right (hpc : IsPlace M sort pc) (Λ : LiftAt (shoreKindCharts M) sort pc Xo cX)
    (BY : BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) Ut)
    (u : Matrix (Λ.L × Ut) (Ut × Λ.L) ℂ) (hu2 : u * uᴴ = balanceWith sort Λ.bim.r BY.l)
    (hur : ∀ η, u * ((1 : Matrix Ut Ut ℂ) ⊗ₖ Λ.bim.r η) = ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ BY.r η) * u) :
    secondPassRaw Λ u * ((1 : Matrix Xo Xo ℂ) ⊗ₖ zOp M sort pc BY) = secondPassRaw Λ u := by
  have hi : ((1 : Matrix Xo Xo ℂ) ⊗ₖ zOp M sort pc BY) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ zOp M sort pc BY) =
      (1 : Matrix Xo Xo ℂ) ⊗ₖ zOp M sort pc BY := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, zOp_idem hpc]
  exact mul_balance_of_gram _ _ (secondPassRaw_gram_kron Λ BY u hu2 hur) hi

/-- **The raw second way is fixed by `Π_Z` on its target.** -/
theorem secondPassRaw_fix_left [Nonempty Xo] (hpc : IsPlace M sort pc) (Λ : LiftAt (shoreKindCharts M) sort pc Xo cX)
    (BY : BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) Ut)
    (u : Matrix (Λ.L × Ut) (Ut × Λ.L) ℂ) (hu1 : uᴴ * u = balanceWith sort BY.r Λ.bim.l)
    (hul : ∀ η, u * (BY.l η ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) = (Λ.bim.l η ⊗ₖ (1 : Matrix Ut Ut ℂ)) * u) :
    (zOp M sort pc BY ⊗ₖ (1 : Matrix Xo Xo ℂ)) * secondPassRaw Λ u = secondPassRaw Λ u := by
  have h := mul_balance_of_gram (secondPassRaw Λ u)ᴴ (zOp M sort pc BY ⊗ₖ (1 : Matrix Xo Xo ℂ))
    (by rw [conjTranspose_conjTranspose, secondPassRaw_cogram Λ BY u hu1 hul]; rfl)
    (by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, zOp_idem hpc])
  have k := congrArg conjTranspose h
  rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
    zOp_herm Λ BY u hu1 hul] at k
  exact k

end Shore

end SymPlGH.Paper.Section15Steps
