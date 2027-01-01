module

public import SymPlGH.Paper.Section17CoordsRealizedAt
public import SymPlGH.Paper.Section17CutLemmasFull

/-! # Lemma 17.17 with a common chart at actual opening data -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17AnyPeriod

open SymPlGH.Assembly SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Parity
open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open PlanarCounting.Statement SymPlGH.GHStatement

/-- The full period of a lift is not zero. -/
local instance periodNeZeroCR {l r : ℕ} {D : Fin l → Fin r → ℂ} (L : PeriodicLift D) : NeZero L.period :=
  NeZero.of_pos L.period_pos

section Cut

variable {q : ℕ} {P : Presentation q}
  (Lf : OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)) {ℓ : ℕ}
  (hℓ : Lf.toPeriodicLift.IsPeriod ℓ) {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < ℓ)
  (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

set_option hygiene false in
/-- The palette of the problem, at the reference residue read through its moments. -/
local notation "Pd" => physPaletteData Lf hdiag scale frt (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀)
  (live_mod_gcdPeriod hℓ hW₀)

set_option hygiene false in
/-- The words of the palette of the problem. -/
local notation "Wd" => physWords Lf hdiag scale frt (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀)
  (live_mod_gcdPeriod hℓ hW₀)

include hrh₀

set_option maxHeartbeats 4000000

/-- **(CR1)–(CR5) with the odd generator at the cut, at opening data of the problem** (Lemma 17.17 at the period
`ℓ`): opening data of the palette of the problem exist with all their hypotheses, and at every fermionic cut over
them the shared data of the records exist with a chart realizing the coordinate and juxtaposition clauses (`CoordsAtChart`). -/
theorem coordsCut_chart :
    CutFermionSharedGEx (Φ := liftTypedFamily Lf (Pd).hdiag (Pd).scale (Pd).frt)
      (Kin := SymPlGH.Evaluation.Ordinary.Palette.liftFamilyInput Pd) Pd Wd
      (@CoordsAtChart q P Lf hdiag scale frt _ (odd_mod_gcdPeriod hℓ hr₀)
        (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀) _) :=
  CutFermionSharedG.exists_opening _ _ _ (fun w => physWords_neutral w)
    (coordsAtChart_at Lf hdiag scale frt (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀)
      (live_mod_gcdPeriod hℓ hW₀))

end Cut

universe u v

set_option maxHeartbeats 4000000 in
/-- **Lemma 17.17 (the coordinates are matrices) in full, at every period `ℓ` of the choice**: at every presentation
with a nonzero moment at an odd residue `r₀ < ℓ`, opening data of the palette of the problem exist with all their
hypotheses, and at every fermionic cut over them the shared data of the records exist with, in the coordinates of the
fibre over the pairs, finite dimension, the grades of the colour wire, (CR1)–(CR4), the zero space of `A₀` between
different face labels, (CR5′) and the odd generator with its passage (`CoordsAtChart`); (CR2) with the odd generator in
full on the same chart for all scales at the cut, (CR3) for the closed diagrams of the completion; and (CR5) for every wire of grade zero resolved by
even and odd points (the clauses of `lemma_17_17_at`). -/
theorem lemma_17_17_full_chart :
    (∀ {q : ℕ} {P : Presentation q}
      (Lf : OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
      (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
      (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)) {ℓ : ℕ}
      (hℓ : Lf.toPeriodicLift.IsPeriod ℓ) {r₀ : ℕ} (hr₀ : Odd r₀) (_hrh₀ : r₀ < ℓ)
      (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0),
      CutFermionSharedGEx (Φ := liftTypedFamily Lf
          (physPaletteData Lf hdiag scale frt (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀)
            (live_mod_gcdPeriod hℓ hW₀)).hdiag
          (physPaletteData Lf hdiag scale frt (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀)
            (live_mod_gcdPeriod hℓ hW₀)).scale
          (physPaletteData Lf hdiag scale frt (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀)
            (live_mod_gcdPeriod hℓ hW₀)).frt)
        (Kin := SymPlGH.Evaluation.Ordinary.Palette.liftFamilyInput
          (physPaletteData Lf hdiag scale frt (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀)
            (live_mod_gcdPeriod hℓ hW₀)))
        (physPaletteData Lf hdiag scale frt (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀)
          (live_mod_gcdPeriod hℓ hW₀))
        (physWords Lf hdiag scale frt (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀)
          (live_mod_gcdPeriod hℓ hW₀))
        (@CoordsAtChart q P Lf hdiag scale frt _ (odd_mod_gcdPeriod hℓ hr₀)
          (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀) _)) ∧
    type_of% (SymPlGH.Paper.Section17AnyPeriod.lemma_17_17_at.{u, v}).2 :=
  ⟨fun Lf hdiag scale frt _ hℓ _ hr₀ hrh₀ hW₀ => coordsCut_chart Lf hdiag scale frt hℓ hr₀ hrh₀ hW₀,
    SymPlGH.Paper.Section17AnyPeriod.lemma_17_17_at.{u, v}.2⟩

end SymPlGH.Paper.Section17AnyPeriod
