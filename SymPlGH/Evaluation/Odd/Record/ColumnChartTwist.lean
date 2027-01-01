module

public import SymPlGH.Evaluation.Odd.Record.TwoBlockChartWord
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotTwistCorners
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreStab

/-!
# The column chart law at every position from the law at the base (Section 15)

Lemma 15.17 (reading the diagonal at the common reference: the insertions agree by balance
over `R`), Section 15 (the data at a position are the slot twists of the data at the base).

* `RecordDatum.otwist_pairMidO`: the product of the middle pair is fixed by the slot twists;
* `RecordDatum.otwist_twoBlockChartO`: the slot twist of the opened chart `pairMidO ∘ (F₂ ⊗ F₁) ∘ c` of two blocks is
  the opened chart of the twisted blocks through the twisted cross;
* `RecordDatum.columnChart_otwist`: **the column chart law is carried by the slot twists**: if
  `Φ ∘ C = cup ∘ r(Γ)` with `cup` fixed by the twist, then `α_g Φ ∘ α_g C = cup ∘ r(α_g Γ)`, along a cast of the
  source word of `Φ`;
* `RecordDatum.columnChart_twoBlock_otwist`: the same for the opened chart of two blocks, in the form of the premise
  `hcol` of the charted copy at a position.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The product of the middle pair is fixed by the slot twists.** -/
theorem otwist_pairMidO (g : R.Perms) (d : Fin R.letters) (hdd : R.dual (R.dual d) = d) :
    otwist laws g (pairMidO laws d hdd) = pairMidO laws d hdd := by
  have hc : otwist laws g (capDual laws d hdd) = capDual laws d hdd := by
    unfold capDual ocap
    rw [otwist_ocast, otwist_ocomplete]
  unfold pairMidO
  rw [otwist_otensor, otwist_oid, otwist_otensor, hc, otwist_oid]

/-- **The slot twist of the opened chart of two blocks** is the opened chart of the twisted blocks through the
twisted cross. -/
theorem otwist_twoBlockChartO (g : R.Perms) (d : Fin R.letters) (hdd : R.dual (R.dual d) = d)
    {B₁ B₂ : List (Fin R.letters)} (c : R.OMap (B₁ ++ B₂) (B₂ ++ B₁)) (F₁ : R.OMap B₁ [R.dual d, d])
    (F₂ : R.OMap B₂ [R.dual d, d]) :
    otwist laws g (ocomp laws (pairMidO laws d hdd) (ocomp laws (otensor laws F₂ F₁) c)) =
      ocomp laws (pairMidO laws d hdd)
        (ocomp laws (otensor laws (otwist laws g F₂) (otwist laws g F₁)) (otwist laws g c)) := by
  rw [otwist_ocomp laws g (obimod_pairMidO (laws := laws) d hdd).1, otwist_pairMidO,
    otwist_ocomp laws g (leftLinear_otensor laws F₂ F₁), otwist_otensor]

/-- **The column chart law is carried by the slot twists**: if `Φ ∘ C = cup ∘ r(Γ)` for a left-linear `Φ` and a
cup fixed by the twist, then `α_g Φ ∘ α_g C = cup ∘ r(α_g Γ)`, along a cast of the source word of `Φ`. -/
theorem columnChart_otwist (g : R.Perms) {u u' v : List (Fin R.letters)} (hu : u = u') {Φ : R.OMap u v}
    (hΦ : R.LeftLinear Φ) (C : R.OMap [] u') {cup : R.OMap [] v} (hcup : R.LeftLinear cup)
    (hcupT : otwist laws g cup = cup) (Γ : R.Reg → L.K)
    (h0 : ocomp laws (ocast R hu rfl Φ) C = ocomp laws cup (rmulO laws Γ)) :
    ocomp laws (ocast R hu rfl (otwist laws g Φ)) (otwist laws g C) =
      ocomp laws cup (rmulO laws (R.slotAction g *ᵥ Γ)) := by
  subst hu
  change ocomp laws Φ C = _ at h0
  show ocomp laws (otwist laws g Φ) (otwist laws g C) = _
  have e := congrArg (otwist laws g) h0
  rw [otwist_ocomp laws g hΦ, otwist_ocomp laws g hcup, hcupT, otwist_rmulO] at e
  exact e

/-- **The column chart law of the opened chart of two blocks at a position** from the law at the base: the twisted
blocks and cross, and the twisted column, chart to the cup after the moved right multiplication. -/
theorem columnChart_twoBlock_otwist (g : R.Perms) (d : Fin R.letters) (hdd : R.dual (R.dual d) = d)
    {B₁ B₂ u' : List (Fin R.letters)} (hu : B₁ ++ B₂ = u') (c : R.OMap (B₁ ++ B₂) (B₂ ++ B₁))
    (F₁ : R.OMap B₁ [R.dual d, d]) (F₂ : R.OMap B₂ [R.dual d, d]) (C : R.OMap [] u')
    {cup : R.OMap [] [R.dual d, d]} (hcup : R.LeftLinear cup) (hcupT : otwist laws g cup = cup) (Γ : R.Reg → L.K)
    (h0 : ocomp laws (ocast R hu rfl (ocomp laws (pairMidO laws d hdd) (ocomp laws (otensor laws F₂ F₁) c))) C =
      ocomp laws cup (rmulO laws Γ)) :
    ocomp laws (ocast R hu rfl (ocomp laws (pairMidO laws d hdd)
        (ocomp laws (otensor laws (otwist laws g F₂) (otwist laws g F₁)) (otwist laws g c)))) (otwist laws g C) =
      ocomp laws cup (rmulO laws (R.slotAction g *ᵥ Γ)) := by
  rw [← otwist_twoBlockChartO]
  exact columnChart_otwist g hu (leftLinear_ocomp_of_left laws (obimod_pairMidO (laws := laws) d hdd).1 _) C hcup
    hcupT Γ h0

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
