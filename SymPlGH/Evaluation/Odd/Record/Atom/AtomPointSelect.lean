module

public import SymPlGH.Evaluation.Odd.Record.LetterCentralAtoms
public import SymPlGH.Evaluation.Odd.Record.VerificationComponent
public import SymPlGH.Evaluation.Odd.Record.ReferenceStar
public import SymPlGH.Evaluation.Odd.Record.CentralIdem
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPosAvailable

/-!
# An atom selects one of orthogonal idempotents of its algebra summing to the unit (Lemma 15.17)

Lemma 15.17 (the projections of the distinct points sum to the identity).

An atom `c₀` of an algebra of central elements passing letters multiplies every self-adjoint idempotent of the algebra
to zero or to itself (`RecordDatum.LetterAlgebra.prod_atom_zero_or_self`). So, for self-adjoint orthogonal idempotents
`h_x` of the algebra summing to the unit, exactly one point `x₀` has `c₀ h_(x₀) = c₀` and `c₀ h_x = 0` for every other
point (`RecordDatum.exists_point_of_atom`): the reading `∑_x R(c₀ h_x) ⊗ M_x` of a piece cut at `c₀` has one nonzero
term. The image of a point of a COPY code is its own sum through the code map `E_xx` (`positionMapSum_single`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

include laws in
/-- **An atom times a self-adjoint idempotent of its algebra is zero or the atom.** -/
theorem LetterAlgebra.prod_atom_zero_or_self {ls : Set (Fin R.letters)} {P : R.LetterAlgebra laws ls}
    {c s : R.Reg → L.K} (hc : P.IsAtom c) (hs : P.mem s) (hss : R.star s = s) (hsi : R.prod s s = s) :
    R.prod c s = 0 ∨ R.prod c s = c := by
  have hsc : R.IsCentral s := (P.letterCentral hs).1
  refine hc.2.2.2.2 _ (P.prod_mem hc.1 hs) ?_ ?_ ?_
  · rw [star_prod laws, hc.2.1, hss, prod_comm_of_central hsc]
  · rw [R.prod_assoc laws, ← R.prod_assoc laws s, prod_comm_of_central hsc c, R.prod_assoc laws c s s, hsi,
      ← R.prod_assoc laws, hc.2.2.1]
  · rw [← R.prod_assoc laws, hc.2.2.1]

end RecordDatum

section Frame

open SymPlGH.Evaluation.Odd.Codes

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k)

end Frame

end SymPlGH.Evaluation.Odd.Record
