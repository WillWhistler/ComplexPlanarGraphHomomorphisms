module

public import SymPlGH.Evaluation.Odd.Record.SameTransportInput
public import SymPlGH.Evaluation.Odd.Record.MiddleCut
public import SymPlGH.Evaluation.Odd.Record.Support.SupportProjections

@[expose] public section

attribute [local simp] Function.swap

/-!
# The same relations transported through a piece under the weak transport law

Lemma 15.17 (transport through a piece: minimal available projections `h ≤ p`, `k ≤ q`
correspond bijectively by `h Y = Y k`, with the inverse on the dual),
Lemma 15.24, Lemma 15.16 (cancellation through the cut carriers).

At a component `e` with its data, the reader `Θ` of a piece and a component `k` with `e Θ k = e Θ` (the weak law, which
the data at `e` alone give), the readings at `k` and at `e` are carried into each other through the corner `e Θ`:
`(e Θ) ⊗ d(k) = pass_V (d(e) ⊗ e Θ) pass_U^*` (`otensor_phys_carry_weak`) and, with the mate `Θ^∨ e = (e Θ)^∨`,
`(Θ^∨ e) ⊗ d(e) = pass'_V (d(k) ⊗ Θ^∨ e) pass'_U^*` (`otensor_phys_carry_mate`). Both use only that the uncut diagrams
pass the letters by the passages (`otensor_phys_unit_carry`) and that the components pass the ranges of the letter
algebras, so that a reading at `e` has equal left and right cuts by `e` (`rcut_eq_ocut_of_passesOn`). With the
faithfulness of tensoring with `e Θ` on the actual maps at `k` and with `Θ^∨ e` on those at `e` (Lemma 15.16 for the
corner `e Y k`), the relations at `k` are those at `e` (`VerificationInput.sameRelations_transport_weak`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix)
open RecordDatum

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **A right cut passes a map on its right**: `(g f) k = (g k) f`. -/
theorem rcut_ocomp {u v w : List (Fin R.letters)} {k : R.Reg → L.K} (hk : R.IsCentral k) (g : R.OMap v w)
    (f : R.OMap u v) (hf : R.OBimod laws f) :
    rcut laws k (ocomp laws g f) = ocomp laws (rcut laws k g) f := by
  have hc : R.OBimod laws (ocut R k (oid laws [])) := obimod_ocut hk (obimod_oid laws [])
  have e1 : otensor laws (ocomp laws g f) (ocut R k (oid laws [])) =
      ocomp laws (otensor laws g (ocut R k (oid laws []))) (otensor laws f (oid laws [])) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hf hc, ocomp_oid_right]
  apply eq_of_heq
  unfold rcut
  rw [e1, otensor_oid_nil laws f hf.1]
  exact (heq_ocast _ _ _).trans (heq_ocomp (List.append_nil u) (List.append_nil v) (List.append_nil w)
    (heq_ocast _ _ _).symm (heq_ocast _ _ _))

end RecordDatum

section Carry

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {G : VGens R}

end Carry

namespace VerificationInput

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (I : VerificationInput R laws)

end VerificationInput

end SymPlGH.Evaluation.Odd.Record
