module

public import SymPlGH.Paper.Section17ClosuresAsTraces
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreCups

/-!
# Section 17.6, Lemma 17.21, for the rows of the letters at the cut

The wires of Section 17 are the letters of the palette at the cut (`CompiledLetter`): the colour strand `A`
(`even`), the odd wire and its reverse (`odd b`), and the lines (`line r b`). The coordinate spaces of a word between
face labels are those of the regular fibre at the cut (`cutFibre`), over the labels of its pointed category. Every
letter has its cup at the cut, `∅ → x̄ ⊗ x` (`cutCup`), standard where the COPY cup of the strand is
(`cutCup_standard`); the COPY cup of the strand is standard at every opening datum (`cutFermionCupStandardAt`).

* `rowCupL x xs`: the nested cup of the row `x, xs` (each letter closed by its cup, the cups nested), closing the row
  `rowL x xs` on the left; `rowCupL_standard`: it is standard;
* `rowCupR x xs`: the same for closing the row `rowR x xs = x ⊗ (…)` on the right, from the cups of the dual letters
  (`rowCupR_standard`);
* `cut_closeLeft_row`, `cut_closeRight_row`: **for a row of colour wires, odd wires, their reverses and lines, the
  coordinates of a map from `W ⊗ U` to `W ⊗ U'` (from `U ⊗ W` to `U' ⊗ W`) with the row `W` closed on the left (on the
  right) by its cup and the adjoint of the cup are the partial trace of the coordinates of the map over the coordinate
  space of `W`, summed over the face labels of the enclosed face.**
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix OrderedCoordinateMatrix

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

/-- A standard cup carried along an equality of its first leg is standard. -/
theorem CupStandard.cast_left {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab]
    {R : RegularFibre F Lab} {X X' Y : Word L} (e : X = X') {ω : F.homSpan .empty (.tensor X Y)}
    (h : CupStandard R ω) :
    CupStandard R (e ▸ ω : F.homSpan .empty (.tensor X' Y)) := by
  subst e
  exact h

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)

/-- The word of one letter at the cut. -/
abbrev cutL (x : CompiledLetter Lf.period) : Word (Palette.PLetter Lf.period) :=
  .letter (cutLt (compiledLetterIdx Lf.period x))

/-- **The cup of a letter at the cut**, `∅ → x̄ ⊗ (x ⊗ ∅)`. -/
abbrev cutCup (x : CompiledLetter Lf.period) :
    (cutPalB pd).homSpan .empty
      (ofList cutLt [compiledLetterIdx Lf.period (CompiledLetter.dualL x), compiledLetterIdx Lf.period x]) :=
  ⟨(cutPalB pd).read' (.gen ⟨.cup x, rfl, rfl⟩), (cutPalB pd).read_mem _⟩

/-- The row closed on the left: the last letters innermost. -/
def rowL (x : CompiledLetter Lf.period) : List (CompiledLetter Lf.period) → Word (Palette.PLetter Lf.period)
  | [] => ofList cutLt [compiledLetterIdx Lf.period x]
  | y :: ys => .tensor (rowL y ys) (ofList cutLt [compiledLetterIdx Lf.period x])

/-- The dual row of a row closed on the left. -/
def dualRowL (x : CompiledLetter Lf.period) : List (CompiledLetter Lf.period) → Word (Palette.PLetter Lf.period)
  | [] => cutL (CompiledLetter.dualL x)
  | y :: ys => .tensor (cutL (CompiledLetter.dualL x)) (dualRowL y ys)

/-- **The nested cup of a row closed on the left.** -/
def rowCupL (x : CompiledLetter Lf.period) :
    ∀ xs : List (CompiledLetter Lf.period), (cutPalB pd).homSpan .empty (.tensor (dualRowL x xs) (rowL x xs))
  | [] => cutCup pd x
  | y :: ys => cupNest (cutCup pd x) (rowCupL y ys)

/-- **The cup of a letter for closing it on the right**, `∅ → x ⊗ (x̄ ⊗ ∅)`: the cup of the dual letter. -/
def cutCupR (x : CompiledLetter Lf.period) :
    (cutPalB pd).homSpan .empty
      (.tensor (cutL x) (ofList cutLt [compiledLetterIdx Lf.period (CompiledLetter.dualL x)])) :=
  (congrArg cutL (CompiledLetter.dualL_dualL x)) ▸ cutCup pd (CompiledLetter.dualL x)

/-- The row closed on the right: `x ⊗ (y ⊗ …)`. -/
def rowR (x : CompiledLetter Lf.period) : List (CompiledLetter Lf.period) → Word (Palette.PLetter Lf.period)
  | [] => cutL x
  | y :: ys => .tensor (cutL x) (rowR y ys)

/-- The dual row of a row closed on the right. -/
def dualRowR (x : CompiledLetter Lf.period) : List (CompiledLetter Lf.period) → Word (Palette.PLetter Lf.period)
  | [] => ofList cutLt [compiledLetterIdx Lf.period (CompiledLetter.dualL x)]
  | y :: ys => .tensor (dualRowR y ys) (ofList cutLt [compiledLetterIdx Lf.period (CompiledLetter.dualL x)])

/-- **The nested cup of a row closed on the right.** -/
def rowCupR (x : CompiledLetter Lf.period) :
    ∀ xs : List (CompiledLetter Lf.period), (cutPalB pd).homSpan .empty (.tensor (rowR x xs) (dualRowR x xs))
  | [] => cutCupR pd x
  | y :: ys => cupNest (cutCupR pd x) (rowCupR y ys)

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (Palette.statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)
  (hA : CupStandard (R.regularFibre Pl) (Palette.stateCupA (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))

include hA

/-- **The nested cup of a row closed on the left is standard in the fibre at the cut.** -/
theorem rowCupL_standard (x : CompiledLetter Lf.period) (xs : List (CompiledLetter Lf.period)) :
    CupStandard (cutFibre pd R Pl) (rowCupL pd x xs) := by
  induction xs generalizing x with
  | nil => exact cutCup_standard pd R Pl hA x
  | cons y ys ih => exact (cutCup_standard pd R Pl hA x).cupNest (ih y)

/-- **The nested cup of a row closed on the right is standard in the fibre at the cut.** -/
theorem rowCupR_standard (x : CompiledLetter Lf.period) (xs : List (CompiledLetter Lf.period)) :
    CupStandard (cutFibre pd R Pl) (rowCupR pd x xs) := by
  have h1 : ∀ z : CompiledLetter Lf.period, CupStandard (cutFibre pd R Pl) (cutCupR pd z) := fun z =>
    CupStandard.cast_left _ (cutCup_standard pd R Pl hA (CompiledLetter.dualL z))
  induction xs generalizing x with
  | nil => exact h1 x
  | cons y ys ih => exact (h1 x).cupNest (ih y)

/-- **Closing a row of letters on the left is the partial trace** (Section 17.6,
Lemma 17.21): for a row of colour wires, odd wires, their reverses and lines, the coordinates between the face labels
`a` and `c` of a map from `W ⊗ U` to `W ⊗ U'` with the row `W` closed on the left by its cup and the adjoint of the cup
are the partial trace of the coordinates of the map over the coordinate space of `W` between the face label `b` of the
enclosed face and `a`, summed over `b`. -/
theorem cut_closeLeft_row (x : CompiledLetter Lf.period) (xs : List (CompiledLetter Lf.period))
    {U U' : Word (Palette.PLetter Lf.period)}
    (T : (cutPalB pd).homSpan (.tensor (rowL x xs) U) (.tensor (rowL x xs) U')) (a c : Lab)
    (i' : (cutFibre pd R Pl).Idx U' a c) (i : (cutFibre pd R Pl).Idx U a c) :
    (cutFibre pd R Pl).map (closeLeft (rowCupL pd x xs) T) a c i' i =
      ∑ b, ∑ j : (cutFibre pd R Pl).Idx (rowL x xs) b a,
        (((cutFibre pd R Pl).J (rowL x xs) U' b c)ᴴ * (cutFibre pd R Pl).map T b c *
          (cutFibre pd R Pl).J (rowL x xs) U b c) ⟨a, (j, i')⟩ ⟨a, (j, i)⟩ :=
  SymPlGH.Paper.Section17.CupStandard.map_closeLeft (cutFibre pd R Pl) (rowCupL_standard pd R Pl hA x xs) T a c i' i

/-- **Closing a row of letters on the right is the partial trace** (Section 17.6,
Lemma 17.21): for a row of colour wires, odd wires, their reverses and lines, the coordinates between the face labels
`a` and `c` of a map from `U ⊗ W` to `U' ⊗ W` with the row `W` closed on the right by its cup and the adjoint of the
cup are the partial trace of the coordinates of the map over the coordinate space of `W` between `c` and the face label
`b` of the enclosed face, summed over `b`. -/
theorem cut_closeRight_row (x : CompiledLetter Lf.period) (xs : List (CompiledLetter Lf.period))
    {U U' : Word (Palette.PLetter Lf.period)}
    (T : (cutPalB pd).homSpan (.tensor U (rowR x xs)) (.tensor U' (rowR x xs))) (a c : Lab)
    (i' : (cutFibre pd R Pl).Idx U' a c) (i : (cutFibre pd R Pl).Idx U a c) :
    (cutFibre pd R Pl).map (closeRight (rowCupR pd x xs) T) a c i' i =
      ∑ b, ∑ k : (cutFibre pd R Pl).Idx (rowR x xs) c b,
        (((cutFibre pd R Pl).J U' (rowR x xs) a b)ᴴ * (cutFibre pd R Pl).map T a b *
          (cutFibre pd R Pl).J U (rowR x xs) a b) ⟨c, (i', k)⟩ ⟨c, (i, k)⟩ :=
  SymPlGH.Paper.Section17.CupStandard.map_closeRight (cutFibre pd R Pl) (rowCupR_standard pd R Pl hA x xs) T a c i' i

omit hA in
/-- **Closures of rows as partial traces in the fibre at the cut**, on both sides, for every row of letters. -/
def RowClosures : Prop :=
  (∀ (x : CompiledLetter Lf.period) (xs : List (CompiledLetter Lf.period)) {U U' : Word (Palette.PLetter Lf.period)}
      (T : (cutPalB pd).homSpan (.tensor (rowL x xs) U) (.tensor (rowL x xs) U')) (a c : Lab)
      (i' : (cutFibre pd R Pl).Idx U' a c) (i : (cutFibre pd R Pl).Idx U a c),
      (cutFibre pd R Pl).map (closeLeft (rowCupL pd x xs) T) a c i' i =
        ∑ b, ∑ j : (cutFibre pd R Pl).Idx (rowL x xs) b a,
          (((cutFibre pd R Pl).J (rowL x xs) U' b c)ᴴ * (cutFibre pd R Pl).map T b c *
            (cutFibre pd R Pl).J (rowL x xs) U b c) ⟨a, (j, i')⟩ ⟨a, (j, i)⟩) ∧
  ∀ (x : CompiledLetter Lf.period) (xs : List (CompiledLetter Lf.period)) {U U' : Word (Palette.PLetter Lf.period)}
    (T : (cutPalB pd).homSpan (.tensor U (rowR x xs)) (.tensor U' (rowR x xs))) (a c : Lab)
    (i' : (cutFibre pd R Pl).Idx U' a c) (i : (cutFibre pd R Pl).Idx U a c),
    (cutFibre pd R Pl).map (closeRight (rowCupR pd x xs) T) a c i' i =
      ∑ b, ∑ k : (cutFibre pd R Pl).Idx (rowR x xs) c b,
        (((cutFibre pd R Pl).J U' (rowR x xs) a b)ᴴ * (cutFibre pd R Pl).map T a b *
          (cutFibre pd R Pl).J U (rowR x xs) a b) ⟨c, (i', k)⟩ ⟨c, (i, k)⟩

/-- **The closures of rows are partial traces** where the COPY cup of the strand is standard. -/
theorem rowClosures : RowClosures pd R Pl :=
  ⟨fun x xs _ _ T a c i' i => cut_closeLeft_row pd R Pl hA x xs T a c i' i,
    fun x xs _ _ T a c i' i => cut_closeRight_row pd R Pl hA x xs T a c i' i⟩

end SymPlGH.Paper.Section17
