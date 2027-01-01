module

public import SymPlGH.Problem.ClassDiamondFactorization
public import SymPlGH.Problem.NormalizedProportionalQuotient
public import SymPlGH.Problem.TwoSorted.TwoSortedQuotientHadamard
/-!
# Removing physical phases and repetitions from a local chart

Surjective colour expansion with nonzero gauges preserves the rank
and the number of proportional row classes. Uniform row repetitions
multiply the size of every proportional class by the same factor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical Matrix

private theorem diagonal_live {T : Type*} [Fintype T] [DecidableEq T]
    (g : T → ℂ) (nz : ∀ x, g x ≠ 0) : (Matrix.diagonal g).det ≠ 0 := by
  rw [Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr (fun x _ => nz x)

/-- The first coordinate in the numbering is the column class
specified by the powered blowup. -/
theorem HadamardBlowup.exists_columnFibreIndex {q : ℕ} {N : Fin q → Fin q → ℂ}
    (B : HadamardBlowup N) :
    ∃ e : Fin q ≃ Fin B.order × Fin B.columnMultiplicity,
      ∀ y, (e y).1 = B.columnClass y := by
  classical
  let number (a : Fin B.order) : {y // B.columnClass y = a} ≃ Fin B.columnMultiplicity :=
    Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card]; exact B.columnCard a)
  exact ⟨((Equiv.sigmaFiberEquiv B.columnClass).symm.trans (Equiv.sigmaCongrRight number)).trans
    (Equiv.sigmaEquivProd _ _), fun _ => rfl⟩

/-- Columns in one supplied class differ by a unitary phase. -/
theorem HadamardBlowup.columnProportional_of_sameClass {q : ℕ} {N : Fin q → Fin q → ℂ}
    (B : HadamardBlowup N) (y z : Fin q) (same : B.columnClass y = B.columnClass z) :
    ∃ u : ℂ, u ∈ unitary ℂ ∧ ∀ i, N i y = u * N i z := by
  refine ⟨B.right y * star (B.right z),
    mul_mem (B.rightUnit y) (Unitary.star_mem (B.rightUnit z)), fun i => ?_⟩
  rw [B.table i y, B.table i z, same]
  calc
    _ = (B.left i * B.core (B.rowClass i) (B.columnClass z) * B.right y) *
        (B.right z * star (B.right z)) := by
      rw [Unitary.mul_star_self_of_mem (B.rightUnit z), mul_one]
    _ = _ := by ring

end SymPlGH.TwoSorted
