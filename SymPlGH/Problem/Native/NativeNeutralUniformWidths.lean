module

public import SymPlGH.Problem.Native.NativeNeutralRowMoments
public import SymPlGH.Problem.ReturnMomentCounts

/-!
# Uniform support and twin widths of native neutral returns

An actual positive diagonal cap gives a single diagonal entry.
The parallel powers and their series caps give the row moments.
In a positive semidefinite matrix, an entry at the common
diagonal height identifies exactly the equal rows.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix
open scoped Classical Matrix BigOperators

/-- At a common diagonal height, the difference of the two
coordinate vectors is in the kernel exactly when the rows agree. -/
theorem posSemidef_entry_eq_diagonal_iff_row {I : Type*} [Fintype I]
    (A : Matrix I I ℝ) (positive : A.PosSemidef) (c : ℝ)
    (diag : ∀ i, A i i = c) (i j : I) : A i j = c ↔ A i = A j := by
  have symm (u v : I) : A v u = A u v := positive.isHermitian.isSymm.apply u v
  constructor
  · intro atDiagonal
    let x : I → ℝ := Pi.single i 1 - Pi.single j 1
    have read (u : I) : (A *ᵥ x) u = A u i - A u j := by
      simp only [x, Matrix.mulVec_sub, Matrix.mulVec_single_one, Pi.sub_apply, Matrix.col_apply]
    have quadratic : star x ⬝ᵥ A *ᵥ x = 0 := by
      rw [star_trivial]
      change (Pi.single i (1 : ℝ) - Pi.single j 1) ⬝ᵥ A *ᵥ x = 0
      rw [sub_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul,
        read, read, diag, diag, symm i j, atDiagonal, sub_self]
    have inKernel := positive.dotProduct_mulVec_zero_iff.mp quadratic
    funext u
    have equal := congrFun inKernel u
    rw [read, symm i u, symm j u, Pi.zero_apply] at equal
    exact sub_eq_zero.mp equal
  · intro same
    rw [congrFun same j, diag]

namespace NativeNeutralReturn

variable {q r : ℕ} {P : Presentation r q} {R : ResiduePalette P} {side : Bool}

local instance : Fintype (Colours q r side) := by
  cases side <;> infer_instance

/-- The actual positive unary law makes the support and twin widths
of a full-diagonal nonnegative semidefinite return uniform. -/
theorem uniformWidths_of_positiveUnaries
    (g : NativeNeutralReturn P R side) (uniform : NativeNeutralUnary.PositiveValuesConstant P R side)
    (A : Matrix (Colours q r side) (Colours q r side) ℝ)
    (read : ∀ i j, P.field.complexEmbedding (g.table i j) = (A i j : ℂ))
    (psd : A.PosSemidef) (nonnegative : ∀ i j, 0 ≤ A i j)
    (positiveDiag : ∀ i, 0 < A i i) (anchor : Colours q r side) :
    (∀ i, A i i = A anchor anchor) ∧
      (∀ i, Nat.card {j // A i j ≠ 0} = Nat.card {j // A anchor j ≠ 0}) ∧
      (∀ i, Nat.card {j // A i = A j} = Nat.card {j // A anchor = A j}) := by
  have diag : ∀ i, A i i = A anchor anchor := by
    exact fun i => uniform g.diagonalClosure (fun i => A i i)
      (fun j => (congrArg P.field.complexEmbedding (g.diagonalClosure_table j)).trans (read j j))
      positiveDiag i anchor
  have moments (i j : Colours q r side) :=
    g.evenRowMoments_eq_of_positiveUnaries uniform A read
      (fun u v => psd.isHermitian.isSymm.apply u v) nonnegative positiveDiag i j
  refine ⟨diag, fun i => rowSupportCard_eq_of_evenMoments _ _ (nonnegative i) (nonnegative anchor)
    (moments i anchor), fun i => ?_⟩
  let c := A anchor anchor
  have level (i : Colours q r side) : {j // A i = A j} ≃ {j // A i j = c} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun j => (posSemidef_entry_eq_diagonal_iff_row A psd c diag i j).symm)
  rw [Nat.card_congr (level i), Nat.card_congr (level anchor)]
  exact rowValueCard_eq_of_evenMoments _ _ (nonnegative i) (nonnegative anchor)
    (moments i anchor) c (positiveDiag anchor).le

end NativeNeutralReturn

end SymPlGH.TwoSorted
