module

public import SymPlGH.Paper.Section17CutOpeningExists
public import SymPlGH.Paper.Section17AnyPeriod
public import SymPlGH.Paper.Section17AnyPeriodCoords
public import SymPlGH.Paper.Section17CoordsLemma
public import SymPlGH.Paper.Section17AdjointAtCut
public import SymPlGH.Paper.Section17BlockSizeAtCut
public import SymPlGH.Paper.Section17EdgeFull
public import SymPlGH.Paper.Section17SlotsAtCut
public import SymPlGH.Evaluation.Ordinary.Record.PhysOpeningDatum

/-!
# Lemmas 17.17 to 17.21 in full, at every period of the choice, at opening data of the problem

The standing hypotheses of Section 17 fix a period `ℓ` of the choice and an odd `r₀ < ℓ` at which some moment is not
zero; the reference residue enters through its moments, those of `r₀ mod gcd(ℓ, h)` (`odd_mod_gcdPeriod`,
`mod_gcdPeriod_lt`, `live_mod_gcdPeriod`). For each of Lemmas 17.17 to 17.21 the opening data of the palette of the
problem (an opening datum with its extras and unit character, opened grades onto the labels, symmetry inputs with a
faithful fibre reading adjoints as conjugate transposes, with unitary tensorators and the standard unit, a dagger
fibre with unitary passages, a tensor-contractive C⋆ norm and a selected orbit) exist with all their hypotheses, and
at them the clauses of the lemma hold at every fermionic cut (`CutFermionSharedGEx`, `CutFermionSharedGUEx`); the data
are those of Theorem 17.5 and Lemmas 17.11, 17.15 and 17.16 (`stateOpening_elim_extras`).

* `lemma_17_17_full`: Lemma 17.17, (CR1)–(CR5) with the odd generator at the cut, at opening data of the problem; (CR2)
  at the cut, (CR3) for the closed diagrams of the completion and (CR5) for wires of grade zero.
* `lemma_17_18_full`: Lemma 17.18 (the adjoint).
* `lemma_17_19_full`: Lemma 17.19 (one summand size).
* `lemma_17_20_full`: Lemma 17.20 (the edge), in the plain case and, at opening data of the problem, in the fermionic
  case.
* `lemma_17_21_full`: Lemma 17.21 (slots, and closed values as traces).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17AnyPeriod

open SymPlGH.Assembly SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Parity
open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open PlanarCounting.Statement SymPlGH.GHStatement

/-- The full period of a lift is not zero. -/
local instance periodNeZeroFull {l r : ℕ} {D : Fin l → Fin r → ℂ} (L : PeriodicLift D) : NeZero L.period :=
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
them the shared data of the records exist with the coordinate clauses (`CoordsFull`). -/
theorem coordsCut_full :
    CutFermionSharedGEx (Φ := liftTypedFamily Lf (Pd).hdiag (Pd).scale (Pd).frt)
      (Kin := SymPlGH.Evaluation.Ordinary.Palette.liftFamilyInput Pd) Pd Wd
      (@SymPlGH.Paper.EdgeCut.CoordsFull q P Lf hdiag scale frt _ (odd_mod_gcdPeriod hℓ hr₀)
        (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀) _) :=
  CutFermionSharedG.exists_opening _ _ _ (fun w => physWords_neutral w)
    (SymPlGH.Paper.Section17.coordsCutClause Lf hdiag scale frt (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀)
      (live_mod_gcdPeriod hℓ hW₀))

/-- **Lemma 17.18 (the adjoint) in full, at the period `ℓ`**: opening data of the palette of the problem exist with
all their hypotheses, and at every braided cut fermion over a neutral fermion label of them and every set of super
points of the neutral sector at the cut, the shared data of the records exist with the clauses (i)–(iv) of the lemma
(`AdjointShared`). -/
theorem lemma_17_18_full :
    CutFermionSharedGEx (Φ := liftTypedFamily Lf (Pd).hdiag (Pd).scale (Pd).frt)
      (Kin := SymPlGH.Evaluation.Ordinary.Palette.liftFamilyInput Pd) Pd Wd
      (@SymPlGH.Paper.Section17AdjointCut.AtCut.AdjointShared q P Lf hdiag scale frt _ (odd_mod_gcdPeriod hℓ hr₀)
        (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀) _) :=
  CutFermionSharedG.exists_opening _ _ _ (fun w => physWords_neutral w)
    (@SymPlGH.Paper.Section17AdjointCut.AtCut.adjoint_of_zero_algebra_at_core q P Lf hdiag scale frt _
      (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀) _)

/-- **Lemma 17.19 (one summand size) in full, at the period `ℓ`**: opening data of the palette of the problem exist
with all their hypotheses, and at every braided cut fermion over a neutral fermion label of them, every set of super
points of the neutral sector at the cut and all graded blocks of their coordinate superalgebra, the graded blocks have
one dimension, and at it the shared data of the records exist with the clauses of the lemma (`BlockSizeShared`). -/
theorem lemma_17_19_full :
    CutFermionSharedGUEx (Φ := liftTypedFamily Lf (Pd).hdiag (Pd).scale (Pd).frt)
      (Kin := SymPlGH.Evaluation.Ordinary.Palette.liftFamilyInput Pd) Pd Wd
      (@SymPlGH.Paper.Section17BlockSizeCut.BlockSizeShared q P Lf hdiag scale frt _ (odd_mod_gcdPeriod hℓ hr₀)
        (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀) _) :=
  CutFermionSharedGU.exists_opening _ _ _ (fun w => physWords_neutral w)
    (@SymPlGH.Paper.Section17BlockSizeCut.block_size_uniform_at_core q P Lf hdiag scale frt _
      (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀) _)

/-- **Lemma 17.21 (slots, and closed values as traces) in full, at the period `ℓ`**: opening data of the palette of
the problem exist with all their hypotheses, and at every fermionic cut over them the shared data of the records exist
with the clauses (i)–(iv) of the lemma (`SlotsAll`). -/
theorem lemma_17_21_full :
    CutFermionSharedGEx (Φ := liftTypedFamily Lf (Pd).hdiag (Pd).scale (Pd).frt)
      (Kin := SymPlGH.Evaluation.Ordinary.Palette.liftFamilyInput Pd) Pd Wd
      (@SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.SlotsAll q P Lf hdiag scale frt _ (odd_mod_gcdPeriod hℓ hr₀)
        (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀) _) :=
  CutFermionSharedG.exists_opening _ _ _ (fun w => physWords_neutral w)
    (@SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.slots_at_cut_core q P Lf hdiag scale frt _
      (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀) _)

/-- **Lemma 17.20 (the edge) in full, at the period `ℓ`**: in the plain case the coordinates of the plain case exist at
the cut of every plain opening datum, and in these coordinates the clauses of the edge hold (`EdgePlainAt`); in the
fermionic case opening data of the palette of the problem exist with all their hypotheses, and at every braided cut
fermion over a neutral fermion label of them, every set of super points of the neutral sector at the cut and all
graded blocks of their coordinate superalgebra, the shared data of the records exist with the clauses of the edge and
the clause on the summands at their fibres (`EdgeSummandsShared`). -/
theorem lemma_17_20_full :
    type_of% (SymPlGH.Paper.PlainCut.sourceRight_offDiag_full Lf hdiag scale frt (odd_mod_gcdPeriod hℓ hr₀)
      (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀)).1 ∧
    type_of% @(SymPlGH.Paper.PlainCut.sourceRight_offDiag_full Lf hdiag scale frt (odd_mod_gcdPeriod hℓ hr₀)
      (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀)).2.1 ∧
    CutFermionSharedGUEx (Φ := liftTypedFamily Lf (Pd).hdiag (Pd).scale (Pd).frt)
      (Kin := SymPlGH.Evaluation.Ordinary.Palette.liftFamilyInput Pd) Pd Wd
      (@SymPlGH.Paper.EdgeCut.EdgeSummandsShared q P Lf hdiag scale frt _ (odd_mod_gcdPeriod hℓ hr₀)
        (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀) _) :=
  ⟨(SymPlGH.Paper.PlainCut.sourceRight_offDiag_full Lf hdiag scale frt (odd_mod_gcdPeriod hℓ hr₀)
      (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀)).1,
    (SymPlGH.Paper.PlainCut.sourceRight_offDiag_full Lf hdiag scale frt (odd_mod_gcdPeriod hℓ hr₀)
      (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀)).2.1,
    CutFermionSharedGU.exists_opening _ _ _ (fun w => physWords_neutral w)
      (SymPlGH.Paper.PlainCut.sourceRight_offDiag_full Lf hdiag scale frt (odd_mod_gcdPeriod hℓ hr₀)
        (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀)).2.2⟩

end Cut

universe u v

set_option maxHeartbeats 4000000 in
/-- **Lemma 17.17 (the coordinates are matrices) in full, at every period `ℓ` of the choice**: at every presentation
with a nonzero moment at an odd residue `r₀ < ℓ`, opening data of the palette of the problem exist with all their
hypotheses, and at every fermionic cut over them the shared data of the records exist with, in the coordinates of the
fibre over the pairs, finite dimension, the grades of the colour wire, (CR1)–(CR4), the zero space of `A₀` between
different face labels, (CR5′) and the odd generator with its passage (`CoordsFull`); (CR2) with the odd generator in
full at the cut; (CR3) for the closed diagrams of the completion; and (CR5) for every wire of grade zero resolved by
even and odd points (the clauses of `lemma_17_17_at`). -/
theorem lemma_17_17_full :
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
        (@SymPlGH.Paper.EdgeCut.CoordsFull q P Lf hdiag scale frt _ (odd_mod_gcdPeriod hℓ hr₀)
          (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀) _)) ∧
    type_of% (SymPlGH.Paper.Section17AnyPeriod.lemma_17_17_at.{u, v}).2 :=
  ⟨fun Lf hdiag scale frt _ hℓ _ hr₀ hrh₀ hW₀ => coordsCut_full Lf hdiag scale frt hℓ hr₀ hrh₀ hW₀,
    SymPlGH.Paper.Section17AnyPeriod.lemma_17_17_at.{u, v}.2⟩

end SymPlGH.Paper.Section17AnyPeriod
