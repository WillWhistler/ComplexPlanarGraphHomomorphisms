module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedActMirrorOf
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceLetterMirror
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedFusedWhole
public import SymPlGH.Evaluation.Odd.Record.HostSideMirrorOf

/-!
# The whole right reader law from the left one by the adjoint of the mate (Section 15)

See Section 15.

For self-pairings of a pair word `P` and a host `H`, if the adjoint of the mate takes the projection `Pc` to `Pc'` and a
left action `ML` to a right action `MR`, then `(H ◁ Pc) ≫ ML = ML ≫ Pc` gives `(Pc' ▷ H) ≫ MR = MR ≫ Pc'`
(`wholeReaderRight_of_mirror`): the adjoint of the mate of `H ◁ Pc` is `Pc' ▷ H` (`mateAdjoint_tensorHom`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

section Generic

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)
variable {P H : C} (pP : ExactPairing P P) (pH : ExactPairing H H)

/-- **The right reader law from the left one by the adjoint of the mate, uncut** (Section 15): if the
adjoint of the mate takes `Pc` to `Pc'` and the left action `ML` to the right action `MR`, then
`(H ◁ Pc) ≫ ML = ML ≫ Pc` gives `(Pc' ▷ H) ≫ MR = MR ≫ Pc'`. -/
theorem wholeReaderRight_of_mirror (Pc Pc' : P ⟶ P) (MR : P ⊗ H ⟶ P) (ML : H ⊗ P ⟶ P)
    (hPc : mateAdjoint d pP pP Pc = Pc') (hM : mateAdjoint d (@ExactPairing.tensor C _ _ H P H P pH pP) pP ML = MR)
    (h : (H ◁ Pc) ≫ ML = ML ≫ Pc) : (Pc' ▷ H) ≫ MR = MR ≫ Pc' := by
  have hW : mateAdjoint d (@ExactPairing.tensor C _ _ H P H P pH pP) (@ExactPairing.tensor C _ _ H P H P pH pP)
      (H ◁ Pc) = Pc' ▷ H := by
    rw [← MonoidalCategory.id_tensorHom, mateAdjoint_tensorHom, mateAdjoint_id, hPc, MonoidalCategory.tensorHom_id]
  have e := congrArg (mateAdjoint d (@ExactPairing.tensor C _ _ H P H P pH pP) pP) h
  rw [mateAdjoint_comp d _ (@ExactPairing.tensor C _ _ H P H P pH pP) pP,
    mateAdjoint_comp d _ pP pP, hW, hPc, hM] at e
  exact e

end Generic

end SymPlGH.Evaluation.Odd.Record
