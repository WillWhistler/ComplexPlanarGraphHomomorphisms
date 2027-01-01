module

public import SymPlGH.Evaluation.Ordinary.Palette.LineVecData
public import SymPlGH.Evaluation.Ordinary.ClassOddExtras
public import SymPlGH.Evaluation.Symmetric.CodeRealizationExtensionAdjoint
/-!
# The grade-one passage of the extras of the palette

Lemma 17.16 (hZ), and Lemma 17.16, for
the extension of a realized first opening of an ordinary sheet by the extras of the palette
(`LineExtra`). The extras with their matrices form code extras once the code passes each of them
(`lineCodeExtras`, from the code passages of Lemma 17.19). On the component with these extras, the
total-grade-one block of every strand word passes every extra as soon as every extra has the data
of its vector (`lineZeroGradePasses`, from `zeroGradePasses_of_vecShift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData
open PlanarHom SymPlGH SymPlGH.Assembly SymPlGH.FiniteType
open SymPlGH.Evaluation.Ordinary.TypedRecord (LineLetter)
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

/-- **The code passes the extras of the palette**: each extra commutes with the passage of the code
range Lemmas 17.19 and 17.7. -/
def LineCodePasses : Prop :=
  ∀ {X Y : Word Unit} (g : LineExtra P words X Y),
    codePass (liftTypedFamily L P.hdiag P.scale P.frt) (liftCodeOpeningInput L P.hdiag P.scale P.frt) Y *
        ((1 : Matrix (Word.Index (liftAlph L P.hdiag P.frt).dim Structural.pair)
          (Word.Index (liftAlph L P.hdiag P.frt).dim Structural.pair) ℂ) ⊗ₖ lineExtraMat P words g) =
      (lineExtraMat P words g ⊗ₖ (1 : Matrix (Word.Index (liftAlph L P.hdiag P.frt).dim Structural.pair)
          (Word.Index (liftAlph L P.hdiag P.frt).dim Structural.pair) ℂ)) *
        codePass (liftTypedFamily L P.hdiag P.scale P.frt) (liftCodeOpeningInput L P.hdiag P.scale P.frt) X

/-- **The code extras of the palette.** -/
def lineCodeExtras (hc : LineCodePasses P words) :
    CodeExtras (liftTypedFamily L P.hdiag P.scale P.frt) (liftCodeOpeningInput L P.hdiag P.scale P.frt) where
  E := LineExtra P words
  t g := lineExtraMat P words g
  code_passes g := hc g

end SymPlGH.Evaluation.Ordinary.Palette
