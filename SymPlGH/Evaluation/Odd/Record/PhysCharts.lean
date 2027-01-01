module

public import SymPlGH.Evaluation.Odd.Record.PhysOpened
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeChart

/-!
# The charts of physically realized actions

Lemma 15.17 (the product chart of the two exterior actions, `P_a = (λ_a ⊗ 1)(1 ⊗ cup)`),
Lemma 17.24.

When the action of the whole letter of every piece and the cup of its base letter are realized physically with their
adjoints, so is the chart of every piece (`LocalActions.ophys_chart`): it is a composite of tensor products of these
with identities. In particular the charts and their adjoints are realized with no free legs, the chart hypothesis of
the physical realization of the whole lifts (`LocalActions.phys0_charts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Matrix PhysicalFrame

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} {q : ℕ} {PF : PhysicalFrame R q}
  {CL : RecordCodeLegs R laws q}

namespace LocalActions

variable (Λ : W.LocalActions rd)

/-- **The chart of a piece is realized with its adjoint** when the action of its whole letter and the cup of its base
letter are (Lemma 15.17): `P_a = (λ_a ⊗ 1)(1 ⊗ cup)`. -/
theorem ophys_chart (C : PhysicalClosure PF laws CL) (hact : ∀ a, OPhys laws PF (Λ.act a))
    (hcup : ∀ a, OPhys laws PF (ocup laws (base a))) (a : Fin p) : OPhys laws PF (Λ.chart a) :=
  OPhys.ocomp C (OPhys.otensor C (hact a) (OPhys.oid C _))
    (OPhys.ocast _ _ (OPhys.otensor C (OPhys.oid C _) (hcup a)))

/-- **The charts of the pieces and their adjoints are realized with no free legs**, the chart hypothesis of the
physical realization of the whole lifts. -/
theorem phys0_charts (C : PhysicalClosure PF laws CL) (hact : ∀ a, OPhys laws PF (Λ.act a))
    (hcup : ∀ a, OPhys laws PF (ocup laws (base a))) (a : Fin p) :
    Phys0 PF (Λ.charts.chart a) ∧ Phys0 PF (oadj laws (Λ.charts.chart a)) :=
  ⟨(Λ.ophys_chart C hact hcup a).2.1, (Λ.ophys_chart C hact hcup a).2.2⟩

end LocalActions

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
