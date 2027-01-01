module

public import SymPlGH.Paper.Section15StepsTransportCore
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsAvail
public import SymPlGH.Evaluation.Odd.Record.Wire.WireVacua

/-!
# Lemma 15.72(iii): the cuts have the two properties of Lemma 15.71

When the field splits the centre, the closed diagrams of the lifts are scalars on every cut (`W.Split`). So every
cut `e` (a minimal projection of `𝒞`) has the two properties that Lemma 15.71 asks of a central projection: its two
actions agree on the lifts at all places, and the closed diagrams of the lifts are scalars on it; and conversely a
nonzero central projection with the two properties is a cut (`cut_iff_closed_scalar`). At the host of a cell
(`WireCell.cuts_closed_scalar`) the field of the record splits the centre at the frame of the record
(`exists_fusedRecord_available`).

Paper: Lemma 15.72(iii); Lemma 15.71.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

/-- **The cuts are the central projections with the two properties of Lemma 15.71** (Lemma 15.72(iii)), when the
field splits the centre: every element of `𝒞` is a scalar on each cut, every cut acts in the same way from the left
and from the right on every lift and the closed diagrams of the lifts are scalars on it; and a nonzero self-adjoint
central idempotent with these two properties is a cut. -/
theorem cut_iff_closed_scalar (hW : W.Laws) (hmin : ∀ a, R.IsAtomIdem a → R.MinimalCentral a) :
    W.Split ∧
    (∀ e : W.Atom, W.Scalar e.1 ∧ ∀ z, W.Scalar z → ∃ c : L.K, R.prod e.1 z = c • e.1) ∧
    ∀ e : R.Reg → L.K, W.Scalar e → R.star e = e → R.prod e e = e → e ≠ 0 →
      (∀ z, W.Scalar z → ∃ c : L.K, R.prod e z = c • e) → W.IsAtom e := by
  have hsp : W.Split := WholeLifts.split W hW hmin
  exact ⟨hsp, fun e => ⟨e.2.1, fun z hz => hsp z hz e⟩,
    fun e hS hs hi h0 hcl => isAtom_of_closed_scalar hS hs hi h0 hcl⟩

/-- **At the host of a cell** (Lemma 15.72(iii)): for the whole lifts of a wire cell with its laws, when the field
splits the centre, every cut has the two properties of Lemma 15.71, and the central projections with them are the
cuts. -/
theorem WireCell.cuts_closed_scalar {C : WireCell laws} (hC : C.Laws)
    (hmin : ∀ a, R.IsAtomIdem a → R.MinimalCentral a) :
    (WireCell.lifts C).Split ∧
    (∀ e : (WireCell.lifts C).Atom, (WireCell.lifts C).Scalar e.1 ∧
      ∀ z, (WireCell.lifts C).Scalar z → ∃ c : L.K, R.prod e.1 z = c • e.1) ∧
    ∀ e : R.Reg → L.K, (WireCell.lifts C).Scalar e → R.star e = e → R.prod e e = e → e ≠ 0 →
      (∀ z, (WireCell.lifts C).Scalar z → ∃ c : L.K, R.prod e z = c • e) → (WireCell.lifts C).IsAtom e :=
  cut_iff_closed_scalar (WireCell.lifts_laws hC) hmin

end SymPlGH.Paper.Section15Steps
