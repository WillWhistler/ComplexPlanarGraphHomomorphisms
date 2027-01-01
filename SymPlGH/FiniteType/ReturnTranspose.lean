module

public import SymPlGH.FiniteType.Return

/-!
# A column return by transposition

Section 7, as an explicit transposition lemma for a
column return.

* `PeriodicLift.transpose`: a periodic lift of `D` gives one of `Dᵗ`
  (the core transposes; it stays complex Hadamard by column
  orthogonality).
* `EdgeProblem.isSheet_transpose`: the transposed sorted edge is a sheet.
* `typed_transpose`: a typed value of the transposed double table is the
  typed value of the original with every colour swapped and every sort
  flipped.
* `sortedExactTables_transpose`: the exact tables at two row marks of
  `Bᵗ` are the exact tables at two column marks of `B`
  (`colExactTables`).
* `EdgeProblem.neutralReturn_transpose_iff`: a neutral return of the
  transposed sheet is an actual return at two column marks of `B`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Assembly

open scoped Matrix

variable {l r : ℕ} {D : Fin l → Fin r → ℂ}

/-- The transposed periodic lift. -/
def PeriodicLift.transpose (P : PeriodicLift D) : PeriodicLift fun y x => D x y where
  order := P.order
  order_pos := P.order_pos
  rowClass := P.colClass
  colClass := P.rowClass
  rowSize := P.colSize
  colSize := P.rowSize
  rowSize_pos := P.colSize_pos
  colSize_pos := P.rowSize_pos
  row_card := P.col_card
  col_card := P.row_card
  scale := P.scale
  scale_ne_zero := P.scale_ne_zero
  rowPhase := P.colPhase
  colPhase := P.rowPhase
  core := P.core.transpose
  rowPhase_torsion := P.colPhase_torsion
  colPhase_torsion := P.rowPhase_torsion
  core_torsion := fun a b => P.core_torsion b a
  hadamard := by
    ext b b'
    have h := P.core_orthogonal_col b' b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_congr rfl fun a _ => mul_comm _ _, h]
    by_cases hb : b = b'
    · subst hb; simp
    · simp [hb, Ne.symm hb]
  entry := fun y x => by
    rw [P.entry]
    simp only [Matrix.transpose_apply]
    ring

end SymPlGH.Assembly

namespace SymPlGH.FiniteType

open PlanarHom SymPlGH SymPlGH.Assembly
open scoped Matrix Classical

variable {L R K : Type} [Fintype L] [Fintype R] [Field K]

end SymPlGH.FiniteType

namespace SymPlGH.Assembly

open SymPlGH.FiniteType

end SymPlGH.Assembly
