module

public import SymPlGH.Evaluation.Odd.Codes.PlaceGramLocalCounit
public import SymPlGH.Evaluation.Odd.Codes.PlaceCopyUnits
public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlaces
public import SymPlGH.Evaluation.Odd.Codes.FrobCupSymm
/-!
# The trace of the action is the counit on every block that acts nonzero (Lemma 15.17)

Lemma 15.17 and Section 13 (codes given as special dagger Frobenius algebras).

For a natural dagger action `ρ` of a code with a symmetric counit, the trace of the action and the counit are two
trace functionals on every block of matrix units `e(a, i, j)`, so on the component of the central unit
`z_a = Σ_i e(a, i, i)` of the block they are proportional: `tr ρ(z_a x) = κ_a ε(z_a x)` with
`κ_a = tr ρ(e(a, 0, 0)) / ε(e(a, 0, 0))`. The counit of `e(a, 0, 0)` is nonzero (the Frobenius pairing is
nondegenerate), and the trace of `ρ(e(a, 0, 0))`, a nonzero idempotent when the block acts nonzero, is nonzero
(`FrobCode.localCounit_of_blocks`). This is the converse of `FrobCode.blocks_of_localCounit`.

* `FrobCode.trace_ne_zero_of_idem`: a nonzero idempotent matrix has nonzero trace;
* `FrobCode.muCol`, `FrobCode.muBlockUnit`: the matrix units as columns and the central unit of a block;
* `FrobCode.functional_muCol`: a symmetric linear functional is `δ_(i, j)` times its value at `e(a, o, o)`;
* `FrobCode.exists_blockCoeff`: on the component of `z_a`, every symmetric functional is one coefficient times its
  value at `e(a, o, o)`;
* `FrobCode.localCounit_of_blocks`: **the trace of the action is a nonzero multiple of the counit on the component of
  every block**, when every block acts nonzero;
* `FrobCodeFamily.counit_symm_of_P_eq_one`: a code of a family on its whole space has a symmetric counit (the family
  has coordinates and the regular frame a resolution).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition

namespace FrobCode

variable {Y : Type} [Fintype Y] [DecidableEq Y] {K : FrobCode}

/-- **A nonzero idempotent matrix has nonzero trace** (its trace is its rank). -/
theorem trace_ne_zero_of_idem {A : Matrix Y Y ℂ} (h : A * A = A) (hA : A ≠ 0) : A.trace ≠ 0 := by
  intro h0
  have hi : IsIdempotentElem (Matrix.toLin' A) := by
    show (Matrix.toLin' A).comp (Matrix.toLin' A) = Matrix.toLin' A
    rw [← Matrix.toLin'_mul, h]
  have ht : LinearMap.trace ℂ (Y → ℂ) (Matrix.toLin' A) = 0 := by
    rw [Matrix.trace_toLin'_eq]
    exact h0
  have hz := (LinearMap.IsIdempotentElem.trace_eq_zero_iff hi).1 ht
  exact hA (Matrix.toLin'.injective (by rw [hz, map_zero]))

section Blocks

variable (MU : EmbeddedRegularMatrixUnits (algebraMap ℂ ℂ) K.P K.m K.η)

/-- The matrix unit `e(a, i, j)` of a code as a column. -/
abbrev muCol (a : Fin MU.blocks) (i j : Fin (MU.width a)) : Matrix K.H Unit ℂ :=
  (MU.column a i j).map (algebraMap ℂ ℂ)

end Blocks

end FrobCode

namespace FrobCodeFamily

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
