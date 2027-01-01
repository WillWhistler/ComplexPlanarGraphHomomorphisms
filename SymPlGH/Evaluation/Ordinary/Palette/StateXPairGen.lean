module

public import SymPlGH.Evaluation.Ordinary.Palette.StatePalette
public import SymPlGH.Evaluation.Ordinary.Palette.LiftReps

/-!
# The read projections of the odd strands and the left action on the dual as generators

Lemma 17.7 (the odd strand presented on the even word `A A`), Theorem 17.23 (the left and right even-centre
readers on `X` are the two balanced actions of the centre code; the total grade reader `E_k` and the two centre
readers).

The read projection of an odd strand into its pair and back (`pairOpenG`, `pairCloseG`: the range projection of the
chart of the odd strand on the common realized word) and the left action of the strand on the dual odd strand
(`leftActDualG`: the generated left action of the odd extras) are generators of the palette with field lines on
states. Their matrices are represented in the class library (`pairProj_rep`, `leftActDual_rep`): the range projection
of the chart of `X` is the Gram matrix of its split, that of the dual the co-Gram matrix of its left action.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

/-- **The read projection of an odd strand into its pair**, a map of the palette from the strand to two strands: the
range projection of the physical chart, on the common realized word. -/
def pairOpenG (o : Bool) :
    (statePalette P words).Gen (.letter (some (CompiledLetter.odd o)))
      (.tensor (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even))) :=
  ⟨iota P (some (CompiledLetter.odd o)) * (iota P (some (CompiledLetter.odd o)))ᴴ,
    iotaProj_mem P words (some (CompiledLetter.odd o))⟩

/-- **The read projection of an odd strand back from its pair.** -/
def pairCloseG (o : Bool) :
    (statePalette P words).Gen (.tensor (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
      (.letter (some (CompiledLetter.odd o))) :=
  ⟨iota P (some (CompiledLetter.odd o)) * (iota P (some (CompiledLetter.odd o)))ᴴ,
    iotaProj_mem P words (some (CompiledLetter.odd o))⟩

/-- **The left action on the dual odd strand** as a generator: the generated left action of the odd extras. -/
def leftActDualG :
    (statePalette P words).Gen
      (.tensor (.letter (some CompiledLetter.even)) (.letter (some (CompiledLetter.odd false))))
      (.letter (some (CompiledLetter.odd false))) :=
  ⟨oddExtraMat L P.hdiag P.frt P.r₀ P.c₀ OddExtra.leftAct, oddExtra_mem_ext P words OddExtra.leftAct⟩

/-- **The range projection of the chart of an odd strand is represented in the class library**: on `X` the Gram matrix
of the split, on the dual the co-Gram matrix of the left action. -/
theorem pairProj_rep : ∀ o : Bool,
    LibRep (classLibrary L) (X := .tensor (.letter ()) (.letter ())) (Y := .tensor (.letter ()) (.letter ()))
      (iota P (some (CompiledLetter.odd o)) * (iota P (some (CompiledLetter.odd o)))ᴴ)
  | true => by
    change LibRep (classLibrary L) (X := .tensor (.letter ()) (.letter ())) (Y := .tensor (.letter ()) (.letter ()))
      (oddIso P.tri P.φ₀ * (oddIso P.tri P.φ₀)ᴴ)
    rw [← splitTilde_gram P.tri P.φ₀_norm]
    exact P.splitTilde_rep.comp P.splitTilde_rep.adj
  | false => by
    change LibRep (classLibrary L) (X := .tensor (.letter ()) (.letter ())) (Y := .tensor (.letter ()) (.letter ()))
      (oddDualIso P.tri P.φ₀ * (oddDualIso P.tri P.φ₀)ᴴ)
    rw [← leftActDualTilde_cogram P.tri P.φ₀_norm]
    exact P.leftActDualTilde_rep.adj.comp P.leftActDualTilde_rep

/-- **The left action on the dual odd strand is represented in the class library.** -/
theorem leftActDual_rep :
    LibRep (classLibrary L) (X := .tensor (.letter ()) (.tensor (.letter ()) (.letter ())))
      (Y := .tensor (.letter ()) (.letter ())) (oddExtraMat L P.hdiag P.frt P.r₀ P.c₀ OddExtra.leftAct) :=
  P.leftActDualTilde_rep

end SymPlGH.Evaluation.Ordinary.Palette
