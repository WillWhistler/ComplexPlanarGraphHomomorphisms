module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutRecordInputs
public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZUnits

/-!
# The matrix units of the neutral algebra on the regular fibre of the assembly at the cut

See Lemma 17.27.

Read the palette with field lines on states in a self-adjoint projection completion with finite-dimensional morphism
spaces; the palette of the assembly at the cut is read through the record palette at refined tags (`cutReadingB`), and
its regular fibre over pointed labels is the fibre the records assembly reads. For states `f` of the strand that are
matrix units of the blocks of the neutral algebra (`StateMatrixUnits`), let the left and the right units on the fibres
of a letter (`cutUnitL`, `cutUnitR`) be the fibres of the multiplications of the strand by `f` on `A`, of the left
action and the right action through the split on the typed `X` and its dual, and zero on the other letters.

* On `A` they are matrix units resolving the identity (`cutMatrixUnits_A`): the field `hmActA` of the inputs of the
  records assembly at the cut.
* On `X` and its dual, when the read projections of the letters are those of the record palette (`cutReadProj`), they
  are matrix units resolving the fibre of the read projection (`cutMatrixUnits_X`): the field `hmActX`.

The letter of a compiled letter `x` in the tables is `some` of `x` read through the numbering of the letters
(`cutL x`), so both are derived for every letter `some c` with `c = x`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter ZChart recordZPalette recordZReading recordZReadProjX
  recordZReadProjX_real cutReadProj cutReadProj_real statePalette StateMatrixUnits lmulA rmulA leftActX splitActX
  pairOpenR pairCloseR stateZRealization stateZRealization_expands recordZ_rangeOut_incl recordZReading_G_readProjX)
open PlanarCounting.Statement SymPlGH.GHStatement

namespace Ribbon

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}

/-- **The reading of the palette of the assembly at the cut** through the record palette at refined tags. -/
abbrev cutReadingB : GeneratedReading (DaggerKaroubi.monoidalDagger d) (cutPalB pd) :=
  (recordZReading pd.Z R).toSub (CutGen pd) (cutGen pd)

/-- The inclusion of the range of a compiled letter of the record into its reading. -/
abbrev cutIncl (c : CompiledLetter Lf.period) :
    (cutReadingB pd R).w (.letter (some c)) ⟶ R.w (.letter (some c)) :=
  R.rangeIncl (stateZRealization (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) pd.Z) (stateZRealization_expands pd.Z) (.letter (some c))

/-- The projection of the reading of a compiled letter onto the range of the letter of the record. -/
abbrev cutOut (c : CompiledLetter Lf.period) :
    R.w (.letter (some c)) ⟶ (cutReadingB pd R).w (.letter (some c)) :=
  R.rangeOut (stateZRealization (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) pd.Z) (stateZRealization_expands pd.Z) (.letter (some c))

/-- **The left units on a letter of the assembly at the cut**: the left multiplications of the strand by the states
`f` on `A`, their left actions on the typed `X` and its dual, through the range of the letter; zero on the other
letters. -/
def cutLetterUnitL (f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))) :
    ∀ y : PLetter Lf.period, Blk → Fin B → Fin B → ((cutReadingB pd R).w (.letter y) ⟶ (cutReadingB pd R).w (.letter y))
  | some .even => fun i p q => cutIncl pd R .even ≫ lmulA _ _ R (f i p q) ≫ cutOut pd R .even
  | some (.odd o) => fun i p q => cutIncl pd R (.odd o) ≫ leftActX _ _ R o (f i p q) ≫ cutOut pd R (.odd o)
  | some (.line _ _) => fun _ _ _ => 0
  | none => fun _ _ _ => 0

/-- **The right units on a letter of the assembly at the cut**: the right multiplications of the strand by the states
`f` on `A`, their right actions through the split on the typed `X` and its dual, through the range of the letter;
zero on the other letters. -/
def cutLetterUnitR (f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))) :
    ∀ y : PLetter Lf.period, Blk → Fin B → Fin B → ((cutReadingB pd R).w (.letter y) ⟶ (cutReadingB pd R).w (.letter y))
  | some .even => fun i p q => cutIncl pd R .even ≫ rmulA _ _ R (f i p q) ≫ cutOut pd R .even
  | some (.odd o) => fun i p q => cutIncl pd R (.odd o) ≫ splitActX _ _ R o (f i p q) ≫ cutOut pd R (.odd o)
  | some (.line _ _) => fun _ _ _ => 0
  | none => fun _ _ _ => 0

section Fibre

variable [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)

/-- **The left matrix units of the neutral algebra on the fibres of the letters at the cut** (Lemma 17.19). -/
def cutUnitL (f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))) :
    ∀ y : PLetter Lf.period, Blk → Fin B → Fin B → ∀ a b : Lab,
      Matrix (((cutReadingB pd R).regularFibre Pl).Idx (.letter y) a b)
        (((cutReadingB pd R).regularFibre Pl).Idx (.letter y) a b) ℂ :=
  fun y i p q a b => (cutReadingB pd R).fibreMor Pl (cutLetterUnitL pd R f y i p q) a b

/-- **The right matrix units of the neutral algebra on the fibres of the letters at the cut** (Lemma 17.19). -/
def cutUnitR (f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))) :
    ∀ y : PLetter Lf.period, Blk → Fin B → Fin B → ∀ a b : Lab,
      Matrix (((cutReadingB pd R).regularFibre Pl).Idx (.letter y) a b)
        (((cutReadingB pd R).regularFibre Pl).Idx (.letter y) a b) ℂ :=
  fun y i p q a b => (cutReadingB pd R).fibreMor Pl (cutLetterUnitR pd R f y i p q) a b

end Fibre

variable {pd R}

/-- **The units on `A` at the cut are matrix units resolving the identity**, at every letter `some c` with `c = A`. -/
theorem endUnits_cutLetter_even {f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}
    (hf : StateMatrixUnits _ _ R f) (c : CompiledLetter Lf.period) (hc : c = .even) :
    EndUnits (DaggerKaroubi.monoidalDagger d) (cutLetterUnitL pd R f (some c)) (cutLetterUnitR pd R f (some c))
      (𝟙 _) := by
  subst hc
  exact (hf.end_units_a.record_z pd.Z R).of_eq_π
    ((congrArg (cutIncl pd R .even ≫ ·) (Category.id_comp (cutOut pd R .even))).trans
      (GeneratedReading.rangeIncl_out (stateZRealization _ _ pd.Z) (stateZRealization_expands pd.Z) R _))

/-- **The units on a typed `X` or its dual at the cut are matrix units resolving the read projection of the record**,
at every letter `some c` with `c` the odd letter. -/
theorem endUnits_cutLetter_odd {f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}
    (hf : StateMatrixUnits _ _ R f) (o : Bool) (c : CompiledLetter Lf.period) (hc : c = .odd o) :
    EndUnits (DaggerKaroubi.monoidalDagger d) (cutLetterUnitL pd R f (some c)) (cutLetterUnitR pd R f (some c))
      ((recordZReading pd.Z R).G ⟨cutReadProj pd.Z c, (cutReadProj_real pd.Z c).mem⟩) := by
  subst hc
  exact ((hf.end_units_x o).record_z pd.Z R).of_eq_π (recordZReading_G_readProjX pd.Z R o).symm

section Fibre

variable [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)

include Pl in
/-- **The left and right units of the neutral algebra on `A` at the cut are matrix units resolving the identity**
(Lemma 17.19): the field `hmActA` of the inputs of the records assembly at the cut. -/
theorem cutMatrixUnits_A {f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}
    (hf : StateMatrixUnits _ _ R f) :
    MatrixUnitActs (cutUnitL pd R Pl f) (cutUnitR pd R Pl f) (cutL .even) :=
  (endUnits_cutLetter_even hf _ ((compiledLetterIdx Lf.period).symm_apply_apply _)).matrix_unit_acts Pl
    (cutReadingB pd R) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)

include Pl in
/-- **The left and right units of the neutral algebra on a typed `X` or its dual at the cut are matrix units resolving
the fibre of the read projection** (Lemma 17.27), when the read projections of the letters are those of the record
palette: the field `hmActX` of the inputs of the records assembly at the cut. -/
theorem cutMatrixUnits_X {f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}
    (hf : StateMatrixUnits _ _ R f)
    (hRP : ∀ x, pd.RP x = cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x)) (o : Bool) :
    MatrixUnitActsP (cutUnitL pd R Pl f) (cutUnitR pd R Pl f) (cutL (.odd o))
      (fun l m => ((cutReadingB pd R).regularFibre Pl).map
        ⟨pd.RP (compiledLetterIdx Lf.period (.odd o)), pd.RP_memB _⟩ l m) := by
  have h := endUnits_cutLetter_odd (pd := pd) hf o _ ((compiledLetterIdx Lf.period).symm_apply_apply _)
  refine h.matrixUnitActsP Pl (cutReadingB pd R) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) fun l m => ?_
  change (cutReadingB pd R).fibreMor Pl ((cutReadingB pd R).G ⟨pd.RP (compiledLetterIdx Lf.period (.odd o)),
    pd.RP_memB _⟩) l m = _
  congr 1
  exact (recordZReading pd.Z R).G_congr (hRP _)

end Fibre

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
