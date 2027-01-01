module

public import SymPlGH.Evaluation.Odd.Record.PhysWholeVacua
public import SymPlGH.Evaluation.Odd.Record.PhysCharts
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorActions
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsGens

/-!
# The whole lifts with the charts of two exterior actions realized physically

Lemma 15.17 (the action of the whole letter of a piece, `λ_a = √b ℓ (1 ⊗ r̄)` with
`r̄ = r r_{T_j,Y}`, and its chart `P_a = (λ_a ⊗ 1)(1 ⊗ cup)`), Section 15 (the passages of the
vacuum blocks through the letters), Lemma 17.24.

For realized vacua realized physically (`RecordVacua.PhysVacua`) with nonzero block dimensions, and two exterior
actions on the readers of the pieces (`RecordVacua.ExteriorActions`) whose left and right actions are realized
physically with their adjoints:

* the turned right action `r̄` and the action `λ_a` of the whole letter are realized with their adjoints
  (`ExteriorActions.ophys_tact`, `ExteriorActions.ophys_act`): they are composites, tensor products with identities,
  nonzero multiples and cuts by the incidences of the actions and the passages of the blocks;
* when the cups of the base letters are realized with their adjoints and the readers with no free legs, the whole lifts
  with the charts of the actions are realized physically (`ExteriorActions.physicalWhole_charts`), and so are their
  generators together with the vacuum leg generators (`ExteriorActions.physicalGens_charts`), the finite-type input
  of the powers rule for the charts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix PhysicalFrame
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

namespace RecordVacua

namespace ExteriorActions

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {q : ℕ} {X : RecordVacua laws}
  {PF : PhysicalFrame R q} {CL : RecordCodeLegs R laws q} (C : PhysicalClosure PF laws CL) (hX : X.PhysVacua PF)
  {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} {E : X.ExteriorActions rd}

include C hX

/-- **The turned right action is realized with its adjoint** when the right action is (Lemma 15.17): the passage of
the block through the letter, then the right action. -/
theorem ophys_tact (hr : ∀ a, OPhys laws PF (E.ract a)) (a : Fin p) : OPhys laws PF (E.tact a) :=
  OPhys.ocomp C (hr a) (ophys_bpassR C hX _ _ _)

/-- **The action of the whole letter of a piece is realized with its adjoint** when the two exterior actions are
(Lemma 15.17): `λ_a = √b ℓ (1 ⊗ r̄)` cut by the incidence of the type. -/
theorem ophys_act (hb : ∀ v, X.sqrtb v ≠ 0) (hl : ∀ a, OPhys laws PF (E.lact a))
    (hr : ∀ a, OPhys laws PF (E.ract a)) (a : Fin p) : OPhys laws PF (E.act a) :=
  OPhys.ocut C (X.z_central _ _) (X.z_star _ _) (hX.z _ _) (OPhys.smul _ (hb _)
    (OPhys.ocomp C (hl a) (OPhys.ocast _ _ (OPhys.otensor C (OPhys.oid C _) (ophys_tact C hX hr a)))))

/-- **The whole lifts with the charts of the two exterior actions are realized physically**
(Lemmas 15.17 and 17.24) when the vacua, the two actions, the cups of the base letters and the
readers of the pieces are. -/
theorem physicalWhole_charts (hb : ∀ v, X.sqrtb v ≠ 0) (hl : ∀ a, OPhys laws PF (E.lact a))
    (hr : ∀ a, OPhys laws PF (E.ract a)) (hcup : ∀ a, OPhys laws PF (ocup laws (base a)))
    (hrd : ∀ a, Phys0 PF (rd a)) : X.wholeLifts.PhysicalWhole E.toLocalActions.charts PF :=
  RecordVacua.physicalWhole C hX hb _ hrd
    (WholeLifts.LocalActions.phys0_charts E.toLocalActions C (ophys_act C hX hb hl hr) hcup)

/-- **The generators of the whole lifts with the charts of the two exterior actions, with the vacuum leg generators,
are realized physically** (Lemmas 13.28 and 15.16): the finite-type input of the powers rule for the charts. -/
theorem physicalGens_charts (hb : ∀ v, X.sqrtb v ≠ 0) (hl : ∀ a, OPhys laws PF (E.lact a))
    (hr : ∀ a, OPhys laws PF (E.ract a)) (hcup : ∀ a, OPhys laws PF (ocup laws (base a)))
    (hrd : ∀ a, Phys0 PF (rd a)) :
    PhysicalGens PF (LegGens.sup (WholeLifts.LiftGen X.wholeLifts E.toLocalActions.charts q) (X.VacGen q)) :=
  WholeLifts.physicalGens_sup X.wholeLifts E.toLocalActions.charts
    (physicalWhole_charts C hX hb hl hr hcup hrd) (physicalGens_vacGen hX)

end ExteriorActions

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
