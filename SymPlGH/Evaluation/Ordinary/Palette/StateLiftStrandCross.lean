module

public import SymPlGH.Evaluation.Ordinary.Palette.StateAExchange

/-!
# The passage of the lifted family past the word of a letter is the cabled crossing

See Section 17. The passage of the lifted typed family is the
cabled crossing of the code alphabet on all words (`atomPassage_c`); in particular the passage of the strand past the
word of every letter of the palette is the cabled crossing of the strand past that word
(`liftTypedFamily_strandCross`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)

/-- **The passage of the strand past the word of every letter is the cabled crossing** for the lifted typed family. -/
theorem liftTypedFamily_strandCross (y : PLetter L.period) :
    (liftTypedFamily L P.hdiag P.scale P.frt).passage.c (letterWordL P (some CompiledLetter.even))
        (letterWordL P y) =
      crossing (liftAlph L P.hdiag P.frt) (codeCross P.tri (codePK P.atoms))
        (letterWordL P (some CompiledLetter.even)) (letterWordL P y) :=
  rfl

end SymPlGH.Evaluation.Ordinary.Palette
