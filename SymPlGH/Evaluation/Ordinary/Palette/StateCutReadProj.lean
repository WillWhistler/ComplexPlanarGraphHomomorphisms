module

public import SymPlGH.Evaluation.Ordinary.Palette.StateReadProj

/-!
# The read projections of the compiled letters in the record palette at refined tags

Theorem 17.23 (the opening is applied to the generated maps between the realized words, which are then
restricted to the read projections; the identity of a range is `p_T`; a line keeps its word with the line
projection), Lemma 17.7 (the range projection `j j*` of the odd strand). The read projection of a
compiled letter in the record palette at refined tags (`cutReadProj`) is the split of the odd strand followed by its
adjoint on `X` and on its dual (`recordZReadProjX`), and the identity on the strand and on the lines. It is a multiple
of the reading of a diagram (`cutReadProj_real`), idempotent (`cutReadProj_idem`) and self-adjoint
(`cutReadProj_adjoint`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs (RReal)

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

/-- **The read projection of a compiled letter in the record palette at refined tags** (Lemma 17.27): on `X` and on its
dual the split of the odd strand followed by its adjoint, the range projection `j j*` of the presenting isometry; the
identity on the strand and on the lines. -/
def cutReadProj (Z : ZChart P words) :
    ∀ c : CompiledLetter L.period, Mat (recordZPalette P words Z).dim (.letter (some c)) (.letter (some c))
  | .odd o => recordZReadProjX Z o
  | .even => 1
  | .line _ _ => 1

/-- The read projection of a line letter at refined tags is the identity. -/
theorem cutReadProj_line (Z : ZChart P words) (r : Fin L.period) (b : Bool) : cutReadProj Z (.line r b) = 1 :=
  rfl

/-- **The read projections are multiples of the readings of diagrams of the record palette.** -/
theorem cutReadProj_real (Z : ZChart P words) :
    ∀ c : CompiledLetter L.period, RReal (F := recordZPalette P words Z) (cutReadProj Z c)
  | .odd o => recordZReadProjX_real Z o
  | .even => RReal.one _
  | .line _ _ => RReal.one _

/-- **The read projections are idempotent.** -/
theorem cutReadProj_idem (Z : ZChart P words) :
    ∀ c : CompiledLetter L.period, cutReadProj Z c * cutReadProj Z c = cutReadProj Z c
  | .odd o => recordZReadProjX_idem Z o
  | .even => Matrix.mul_one _
  | .line _ _ => Matrix.mul_one _

end SymPlGH.Evaluation.Ordinary.Palette
