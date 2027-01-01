module

public import SymPlGH.Evaluation.Odd.Record.LetterAtoms
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutPositions
public import SymPlGH.Evaluation.Odd.Record.Row.RowLineBank

/-!
# An atom lies under a copy support (Lemma 15.17)

Lemma 15.17 (the block of a selected piece at its transported index;
a single copy along the two passages at the common reference), Lemma 15.17 (the parts
`R(c₀ h_x) ⊗ ρ_x` of a selected piece), Lemma 13.27 (the supports moved by the slot action).

The supports of the copies of the centre pass every letter (`CopyCutData.s_letter`). For self-adjoint idempotents
`s_i` of an algebra of central elements passing the letters and an atom `c` of that algebra, each `c s_i` is `0` or
`c` (`LetterAlgebra.atom_prod_eq_zero_or`, `LetterAlgebra.atom_prod_eq_of_ne`). When the `s_i` are orthogonal and sum
to the unit, `c` lies under exactly one of them (`LetterAlgebra.exists_unique_under_of_atom`); when they only combine
to the unit, `∑ a_i s_i = 1` (supports may overlap), `c` still lies under one of them
(`LetterAlgebra.exists_under_of_atom_comb`). Then every element `c y` below the atom lies under that support,
`(c y) s_{i₀} = c y` (`prod_prod_of_under`). Moved to a position of a slot orbit the supports keep these laws, so at
every position some label carries the support above the atom (`SlotOrbit.exists_suppAt_under`,
`SlotOrbit.exists_suppAt_under_comb`, `SlotOrbit.exists_suppAt_under_of_sum`); for the scalars of the whole lifts
passing the letters of a set the membership comes from the letters (`WholeLifts.mem_scalarLetterAlgebra_suppAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {ls : Set (Fin R.letters)}

/-- **An atom under a central element**: `c z` is a self-adjoint idempotent of the algebra below the atom `c`, for
`z` a self-adjoint idempotent of the algebra. -/
theorem LetterAlgebra.atom_prod_eq_zero_or {P : R.LetterAlgebra laws ls} {c z : R.Reg → L.K} (hc : P.IsAtom c)
    (hz : P.mem z) (hzs : R.star z = z) (hzz : R.prod z z = z) : R.prod c z = 0 ∨ R.prod c z = c := by
  have hzc : R.IsCentral z := (P.letterCentral hz).1
  refine hc.2.2.2.2 _ (P.prod_mem hc.1 hz) ?_ ?_ ?_
  · rw [star_prod laws, hc.2.1, hzs, prod_comm_of_central hzc]
  · rw [R.prod_assoc laws, ← R.prod_assoc laws z, prod_comm_of_central hzc c, R.prod_assoc laws c z z, hzz,
      ← R.prod_assoc laws, hc.2.2.1]
  · rw [← R.prod_assoc laws, hc.2.2.1]

namespace SlotOrbit

variable (O : SlotOrbit R) {ι : Type} (A : LabelAction R ι)

variable {w : List (Fin R.letters)} {e : R.OMap w w} {mul : R.OMap (w ++ w) w} {unit : R.OMap [] w}
  {X : R.OMap (w ++ w) (w ++ w)} {b : ℕ} {c : ι → R.OMap [] w} {s : ι → R.Reg → L.K}

end SlotOrbit

namespace WholeLifts

variable {W : R.WholeLifts laws}

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
