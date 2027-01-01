module

public import SymPlGH.Paper.Section17AnyPeriodPalette
public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreRays
public import SymPlGH.Evaluation.Ordinary.Palette.StateSuperCentreRays
public import SymPlGH.Evaluation.Ordinary.Palette.StateSuperPointsTyped
public import SymPlGH.Evaluation.Ordinary.Palette.StateOpeningExtras
public import SymPlGH.Paper.Section17ClosuresShared
public import SymPlGH.Paper.Section17SlotsInvertibleAt

/-!
# Section 17 at any period: block sizes, slots and the hidden structure

At a period `ℓ` of the choice the palette is read from the data `P : PaletteDataAt L ℓ` and words of line letters at
`ℓ`: its letters carry the states of the reduced letters at the full period, and its reference residue `r₀ < ℓ` the
moments of `r₀ mod gcd(ℓ, h)` (`PaletteDataAt.toPaletteData`, `PaletteDataAt.reduceWords`). Every statement below holds
for every reading of that palette.

* Lemma 17.19 (block sizes) at the period `ℓ`: the blocks of the coordinate algebra have one nonzero dimension
  (`exists_blockDim_pos_at`); the graded blocks of the super coordinate algebra have one dimension
  (`exists_superBlockDim_at`) and one type, matrix or queer (`SuperPoints.exists_typedDiagonalUnits_at`).
* Section 17.6, Lemma 17.21, at the period `ℓ`: closures of rows are partial traces in the
  fibre at the cut (`rowClosures_at`, `rowClosures_of_shared_at`); a colour wire has no multiplicity slot
  (`colourWire_exists_perm_at`).
* Theorem 17.5 and Lemma 17.16 (the hidden structure) at the period `ℓ`: the completed opening with its
  selected orbit (`openingSelection_elim_at`) and the opening datum at the central functor with the extras
  (`stateOpening_elim_extras_at`), for words whose blocks have trivial total probe charge.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17AnyPeriod

open SymPlGH.Assembly SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Parity
open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.Palette
open scoped BigOperators

section Palette

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : OrdinaryLift fun x y => ι (M x y)} {ℓ : ℕ} (P : PaletteDataAt L ℓ) {W : Type}
  (words : W → List (LineLetter ℓ))

/-- **Lemma 17.19 at the period `ℓ`: the blocks of the coordinate algebra have one nonzero dimension**, at every
reading of the palette of words at the period `ℓ`, when the identity of the unit is nonzero. -/
theorem exists_blockDim_pos_at :
    type_of% (@exists_blockDim_pos q K _ ι M L P.toPaletteData W (P.reduceWords words)) :=
  @exists_blockDim_pos q K _ ι M L P.toPaletteData W (P.reduceWords words)

/-- **Lemma 17.19 at the period `ℓ`: the graded blocks of the super coordinate algebra have one dimension**, at every
reading of the palette of words at the period `ℓ`. -/
theorem exists_superBlockDim_at :
    type_of% (@exists_superBlockDim q K _ ι M L P.toPaletteData W (P.reduceWords words)) :=
  @exists_superBlockDim q K _ ι M L P.toPaletteData W (P.reduceWords words)

/-- **Lemma 17.19 at the period `ℓ`: the graded blocks of the coordinate superalgebra of super points have one
dimension and one type**, matrix (`μ = 1`) or queer (`μ = 2`), at every reading of the palette of words at the
period `ℓ`. -/
theorem SuperPoints.exists_typedDiagonalUnits_at :
    type_of% (@Palette.SuperPoints.exists_typedDiagonalUnits q K _ ι M L P.toPaletteData W (P.reduceWords words)) :=
  @Palette.SuperPoints.exists_typedDiagonalUnits q K _ ι M L P.toPaletteData W (P.reduceWords words)

/-- **Section 17.6 at the period `ℓ`: a colour wire has no multiplicity slot**, at every reading of the palette of
words at the period `ℓ`. -/
theorem colourWire_exists_perm_at :
    type_of% (@SymPlGH.Paper.Section17.colourWire_exists_perm q K _ ι M L P.toPaletteData W (P.reduceWords words)) :=
  @SymPlGH.Paper.Section17.colourWire_exists_perm q K _ ι M L P.toPaletteData W (P.reduceWords words)

/-- **Lemma 17.16 at the period `ℓ`: the completed opening of the palette with the extras, with its selected
orbit**, for the palette of words at the period `ℓ`. -/
theorem openingSelection_elim_at :
    type_of% (@openingSelection_elim q K _ ι M L P.toPaletteData W (P.reduceWords words)) :=
  @openingSelection_elim q K _ ι M L P.toPaletteData W (P.reduceWords words)

/-- **Theorem 17.5 and Lemma 17.16 at the period `ℓ`: the opening datum of the palette with field lines on
states at the central functor with the extras**, for words of line letters at the period `ℓ` whose blocks have trivial
total probe charge. -/
theorem stateOpening_elim_extras_at (hneutral : ∀ w, ((words w).map P.charge).prod = 1) :
    type_of% (@stateOpening_elim_extras q K _ ι M L P.toPaletteData W (P.reduceWords words)
      (fun w => (P.neutral_reduceWords_iff words w).mp (hneutral w))) :=
  @stateOpening_elim_extras q K _ ι M L P.toPaletteData W (P.reduceWords words)
    (fun w => (P.neutral_reduceWords_iff words w).mp (hneutral w))

end Palette

section Cut

open PlanarCounting.Statement SymPlGH.GHStatement

variable {q : ℕ} {P : Presentation q}
  {Lf : OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)} {ℓ : ℕ}
  (hℓ : Lf.toPeriodicLift.IsPeriod ℓ) {r₀ : ℕ} (hr₀ : Odd r₀)
  (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

/-- **Section 17.6 at the period `ℓ`: closures of rows are partial traces in the fibre at the cut**, for a period `ℓ`
of the choice and a reference odd residue `r₀ < ℓ` with a nonzero moment, read through its moments
(`r₀ mod gcd(ℓ, h)`), where the COPY cup of the strand is standard. -/
theorem rowClosures_at :
    type_of% (@SymPlGH.Paper.Section17.rowClosures q P Lf hdiag scale frt _ (odd_mod_gcdPeriod hℓ hr₀)
      (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀) (NeZero.of_pos Lf.toPeriodicLift.period_pos)) :=
  @SymPlGH.Paper.Section17.rowClosures q P Lf hdiag scale frt _ (odd_mod_gcdPeriod hℓ hr₀)
    (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀) (NeZero.of_pos Lf.toPeriodicLift.period_pos)

/-- **Section 17.6 at the period `ℓ`: closures of rows are partial traces on the shared data of the records assembly
at the cut**, for a period `ℓ` of the choice and a reference odd residue `r₀ < ℓ` with a nonzero moment. -/
theorem rowClosures_of_shared_at :
    type_of% (@SymPlGH.Paper.Section17.rowClosures_of_shared q P Lf hdiag scale frt _ (odd_mod_gcdPeriod hℓ hr₀)
      (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀) (NeZero.of_pos Lf.toPeriodicLift.period_pos)) :=
  @SymPlGH.Paper.Section17.rowClosures_of_shared q P Lf hdiag scale frt _ (odd_mod_gcdPeriod hℓ hr₀)
    (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀) (NeZero.of_pos Lf.toPeriodicLift.period_pos)

end Cut

end SymPlGH.Paper.Section17AnyPeriod
