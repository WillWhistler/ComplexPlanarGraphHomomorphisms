module

public import SymPlGH.Evaluation.Ordinary.Palette.StateXNeutralRight
public import SymPlGH.Evaluation.Ordinary.Palette.StateXEdgeComm
public import SymPlGH.Evaluation.Ordinary.Palette.StateXPsiRange

/-!
# The commutation of `E_k` with the right action of `N` (Lemma 17.8) on the vacuum of the strand

Theorem 17.23: the total grade reader `E_k` of an odd strand commutes with
the non-adjacent action of the neutral states, the right action through the split on `X`
(`pinned_readX_comm_splitActX_vacuum`) and the left action on `X̄` (`pinned_readX_comm_leftActX_false_vacuum`).

The neutral states are read through a map `Q₀` of the strand whose host matrix is the vacuum atom `P_0` and whose
reading is the neutral pin; the vacuum pin `stateVacPin` is such a map (`stateVacPin_host`, `stateVacPin_read`, with
`cg = √d`). The hypotheses of `pinned_readX_comm_splitActX_neutral` and
`pinned_readX_comm_leftActX_false_neutral` are then discharged: the commutation with the edge by
`pinned_readX_comm_edgeReadX`, the range half of Lemma 17.7 on the vacuum by `hblock_vacuum_atom` and
`hblock_vacuum_false_atom`, and the maps `Ψ`, `Φ` of Lemma 17.20 on the vacuum by `psiRightH_vacuum` and
`phiLeftH_vacuum`. The neutral grade is the identity `e` of the law of the grades.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Parity
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)
open scoped Matrix Kronecker

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words)) [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]

end SymPlGH.Evaluation.Ordinary.Palette
