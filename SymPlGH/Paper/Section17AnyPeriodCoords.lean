module

public import SymPlGH.Paper.Section17AnyPeriodBlocks
public import SymPlGH.Paper.Section17AdjointAtCut
public import SymPlGH.Paper.Section17CoordsJuxtapositionOddCut
public import SymPlGH.Paper.EdgeMirrorAt
public import SymPlGH.Paper.EdgeMirrorCut
public import SymPlGH.Paper.OddMomentTranslations
public import SymPlGH.Paper.Section17CoordsLemma
public import SymPlGH.Paper.OddMomentClosedDiagramsLift

/-!
# Section 17 at any period: translations, coordinates, the edge and the adjoint

At a period `ℓ` of the choice and a reference odd residue `r₀ < ℓ` with a nonzero moment, the reference enters
through its moments, which are those of `r₀ mod gcd(ℓ, h)` (`odd_mod_gcdPeriod`, `mod_gcdPeriod_lt`,
`live_mod_gcdPeriod`); a palette at `ℓ` is read through `PaletteDataAt.toPaletteData`.

* Lemma 17.8 at the period `ℓ`: the passage of a group of colour wires maps onto and commutes with the translations
  (`groupPassage_maps_onto_and_commutes_translations_at`).
* Lemma 17.14 at the period `ℓ`: the closed diagrams have the characters of the face labels
  (`problemCalculus_closedDiagramCharacters_of_lift_at`).
* Lemma 17.17 (coordinates) at the period `ℓ`: (CR1)–(CR5) (`lemma_17_17_at`), with (CR2) at the cut
  (`cut_coords_juxtaposition_at`).
* Lemma 17.18 (the adjoint) at the period `ℓ` (`adjoint_of_zero_algebra_atPeriod`).
* Lemma 17.20 (the edge and its mirror) at the period `ℓ` (`edge_mirror_atPeriod`, `edge_mirror_exists_at`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17AnyPeriod

open SymPlGH.Assembly SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Parity
open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.Palette

section Lines

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT M) {N ℓ : ℕ} (hℓ : L.toPeriodicLift.IsPeriod ℓ) {r₀ : ℕ} (hr₀ : Odd r₀)
  (hrh₀ : r₀ < ℓ) (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0)

/-- **Lemma 17.8 at the period `ℓ`: the passage of a group of colour wires maps onto and commutes with the
translations**, for a period `ℓ` of the choice and a reference odd residue `r₀ < ℓ` with a nonzero moment, read
through its moments. -/
theorem groupPassage_maps_onto_and_commutes_translations_at (ks : List SymPlGH.Paper.OddMoment.WireKind) :
    type_of% (@SymPlGH.Paper.OddMoment.groupPassage_maps_onto_and_commutes_translations q K _ ι M L hdiag scale frt
      N _ (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀) ks) :=
  SymPlGH.Paper.OddMoment.groupPassage_maps_onto_and_commutes_translations L hdiag scale frt
    (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀) ks

end Lines

section Palette

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : OrdinaryLift fun x y => ι (M x y)} {ℓ : ℕ} (P : PaletteDataAt L ℓ)

/-- **Lemma 17.22 at the period `ℓ`: the closed diagrams of the problem calculus have the characters of the face
labels**, for the palette at the period `ℓ`. -/
theorem problemCalculus_closedDiagramCharacters_of_lift_at :
    type_of% (@SymPlGH.Paper.OddMoment.problemCalculus_closedDiagramCharacters_of_lift q K _ ι M L P.toPaletteData) :=
  SymPlGH.Paper.OddMoment.problemCalculus_closedDiagramCharacters_of_lift P.toPaletteData

end Palette

section Cut

open PlanarCounting.Statement SymPlGH.GHStatement

variable {q : ℕ} {P : Presentation q}
  (Lf : OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)) {ℓ : ℕ}
  (hℓ : Lf.toPeriodicLift.IsPeriod ℓ) {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < ℓ)
  (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

/-- **Lemma 17.18 at the period `ℓ`: the adjoint of the zero algebra at the cut**, for a period `ℓ` of the choice and
a reference odd residue `r₀ < ℓ` with a nonzero moment, read through its moments. -/
theorem adjoint_of_zero_algebra_atPeriod :
    type_of% (@SymPlGH.Paper.Section17AdjointCut.AtCut.adjoint_of_zero_algebra_at_core q P Lf hdiag scale frt _
      (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀)
      (NeZero.of_pos Lf.toPeriodicLift.period_pos)) :=
  @SymPlGH.Paper.Section17AdjointCut.AtCut.adjoint_of_zero_algebra_at_core q P Lf hdiag scale frt _
    (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀)
    (NeZero.of_pos Lf.toPeriodicLift.period_pos)

/-- **Lemma 17.20 at the period `ℓ`: the edge and its mirror at the cut**, for a period `ℓ` of the choice and a
reference odd residue `r₀ < ℓ` with a nonzero moment, read through its moments. -/
theorem edge_mirror_atPeriod :
    type_of% (@SymPlGH.Paper.EdgeMirrorCut.edge_mirror_at q P Lf hdiag scale frt _
      (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀)
      (NeZero.of_pos Lf.toPeriodicLift.period_pos)) :=
  @SymPlGH.Paper.EdgeMirrorCut.edge_mirror_at q P Lf hdiag scale frt _
    (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀)
    (NeZero.of_pos Lf.toPeriodicLift.period_pos)

/-- **Lemma 17.20 at the period `ℓ`: the mirror of the edge exists in every regular fibre at the cut**, for a period
`ℓ` of the choice and a reference odd residue `r₀ < ℓ` with a nonzero moment, read through its moments. -/
theorem edge_mirror_exists_at :
    type_of% (@SymPlGH.Paper.EdgeMirrorCut.edge_mirror_exists q P Lf hdiag scale frt _
      (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀)
      (NeZero.of_pos Lf.toPeriodicLift.period_pos)) :=
  @SymPlGH.Paper.EdgeMirrorCut.edge_mirror_exists q P Lf hdiag scale frt _
    (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀)
    (NeZero.of_pos Lf.toPeriodicLift.period_pos)

/-- **Lemma 17.17 (CR2) at the period `ℓ`: the juxtaposition of coordinates at the cut**, for a period `ℓ` of the
choice and a reference odd residue `r₀ < ℓ` with a nonzero moment, read through its moments. -/
theorem cut_coords_juxtaposition_at :
    type_of% (@SymPlGH.Paper.Section17.cut_coords_juxtaposition q P Lf hdiag scale frt _
      (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀)
      (NeZero.of_pos Lf.toPeriodicLift.period_pos)) :=
  @SymPlGH.Paper.Section17.cut_coords_juxtaposition q P Lf hdiag scale frt _
    (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀)
    (NeZero.of_pos Lf.toPeriodicLift.period_pos)

end Cut

section Coords

open PlanarCounting.Statement SymPlGH.GHStatement

universe u v

/-- **Lemma 17.17 (coordinates) at every period `ℓ`**: (CR1) at the cut and (CR2) at the cut and in every regular
fibre with the move of the fermion, for every period `ℓ` of the choice and every reference odd residue `r₀ < ℓ` with a
nonzero moment, read through its moments; (CR3) for the closed diagrams of the completion; and (CR5) for every wire of
grade zero. -/
theorem lemma_17_17_at :
    (∀ {q : ℕ} {P : Presentation q}
      (Lf : OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
      (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
      (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)) {ℓ : ℕ}
      (hℓ : Lf.toPeriodicLift.IsPeriod ℓ) {r₀ : ℕ} (hr₀ : Odd r₀) (_hrh₀ : r₀ < ℓ)
      (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0),
      type_of% (@SymPlGH.Paper.Section17.coordsCutClause q P Lf hdiag scale frt _
        (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀)
        (NeZero.of_pos Lf.toPeriodicLift.period_pos))) ∧
    (∀ {q : ℕ} {P : Presentation q}
      {Lf : OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
      {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
      {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)} {ℓ : ℕ}
      (hℓ : Lf.toPeriodicLift.IsPeriod ℓ) {r₀ : ℕ} (hr₀ : Odd r₀) (_hrh₀ : r₀ < ℓ)
      (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0),
      type_of% (@SymPlGH.Paper.Section17.coordsJuxtapositionCutClause q P Lf hdiag scale frt _
        (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀)
        (NeZero.of_pos Lf.toPeriodicLift.period_pos))) ∧
    SymPlGH.Paper.Section17.CoordsClosedClause.{u, v} ∧ SymPlGH.Paper.Section17.CoordsGradeZeroClause.{u, v} :=
  ⟨fun Lf hdiag scale frt _ hℓ _ hr₀ _ hW₀ =>
      @SymPlGH.Paper.Section17.coordsCutClause _ _ Lf hdiag scale frt _
        (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ _) (live_mod_gcdPeriod hℓ hW₀)
        (NeZero.of_pos Lf.toPeriodicLift.period_pos),
    fun hℓ _ hr₀ _ hW₀ =>
      @SymPlGH.Paper.Section17.coordsJuxtapositionCutClause _ _ _ _ _ _ _
        (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ _) (live_mod_gcdPeriod hℓ hW₀)
        (NeZero.of_pos (OrdinaryLift.toPeriodicLift _).period_pos),
    SymPlGH.Paper.Section17.coordsClosedClause, SymPlGH.Paper.Section17.coordsGradeZeroClause⟩

end Coords

end SymPlGH.Paper.Section17AnyPeriod
