module

public import SymPlGH.Evaluation.Ordinary.Palette.StatePalette
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LetterBends

/-!
# The letter bends, the neutral actions and the code passage of the palette with field lines on states

Lemma 17.27 (the cups of a reversed wire; the neutral actions), Lemma 17.9 (the line cups),
Lemma 17.6 (the code passage), Lemmas 17.7, 17.8, 17.16 and 17.20. Every generator of the physical
palette is a map of the palette with every field line on the range of
its state (`statePaletteGen`), by the expansion of its host map. The cup of a letter (`stateLetterCupDiagram`): the
root and the copy on `A`, the root and the odd cup of the opposite orientation on `X`, the line cup of the
dual line on a field line; these are the letter bends (`stateLetterBends`). The neutral letter is the code
letter: its left action on `A` is the adjoint of the grade reader (`stateLeftAct`), its right action passes
the code to the left first (`stateRightAct`), its product is the code product (`stateNeutralMul`), and its
passage past a word is built letter by letter (`statePassage`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural
open PlanarHom SymPlGH SymPlGH.Assembly SymPlGH.FiniteType
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter CompiledRoles
  TypedRecordTables)
open SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs (LetterBends RReal)

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

/-- **A generator of the physical palette as a map of the palette with the field lines on their states.** -/
def statePaletteGen {X Y : Word (PLetter L.period)} (g : PalGen L.period words X Y) : (statePalette P words).Gen X Y :=
  ⟨expandGen P words g, paletteHostsGenerated P words g⟩

variable [NeZero L.period]

/-- The right-nested word of the line cup of the dual line `(-r, !d)` is the word `(-r, !d) ⊗ (r, d)`. -/
theorem stateLineCup_word (r : Fin L.period) (d : Bool) :
    (Word.tensor (.letter (some (CompiledLetter.line (-r) (!d))))
        (.tensor (.letter (some (CompiledLetter.line (-(-r)) (!!d)))) .empty) : Word (PLetter L.period)) =
      roleWord [CompiledLetter.dualL (.line r d), .line r d] := by
  simp [roleWord, CompiledLetter.dualL]

variable {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T L.period W) (σ' : Fin T.letters → CompiledLetter L.period)
  (hσ : ∀ x, σ' (ρ.letter x) = x)

include hσ in
/-- The word of the letters `x*, x` read through `σ'` is the right-nested word `x* ⊗ x`. -/
theorem stateLetterCupWord_eq (x : CompiledLetter L.period) :
    roleWord [CompiledLetter.dualL x, x] =
      TypedRecord.ofList (TypedRecord.CodeLegs.someL σ') [ρ.letter (CompiledLetter.dualL x), ρ.letter x] := by
  simp only [roleWord, TypedRecord.ofList, TypedRecord.CodeLegs.someL, hσ]

local notation "κ" => (Word.letter (none : PLetter L.period))
local notation "Aₗ" => (Word.letter (some (CompiledLetter.even : CompiledLetter L.period)))

/-- The diagram of the passage of the code past a word. -/
def statePassageDiagram :
    ∀ X : Word (PLetter L.period), Diagram (statePalette P words).Gen (.tensor κ X) (.tensor X κ)
  | .empty => .comp (.unitR κ) (.adjoint (.unitL κ))
  | .letter none => .gen (statePaletteGen P words .crossKK)
  | .letter (some a) => .gen (statePaletteGen P words (.crossKY a))
  | .tensor X Y =>
      .comp (.adjoint (.assoc κ X Y))
        (.comp (.tensor (statePassageDiagram X) (.id Y))
          (.comp (.assoc X κ Y)
            (.comp (.tensor (.id X) (statePassageDiagram Y)) (.adjoint (.assoc X Y κ)))))

/-- **The passage of the neutral letter past a word** (Section 17). -/
def statePassage (X : Word (PLetter L.period)) : (statePalette P words).homSpan (.tensor κ X) (.tensor X κ) :=
  ⟨(statePalette P words).read' (statePassageDiagram P words X), (statePalette P words).read_mem _⟩

end SymPlGH.Evaluation.Ordinary.Palette
