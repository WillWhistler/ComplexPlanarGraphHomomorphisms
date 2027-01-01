module

public import SymPlGH.Evaluation.Odd.Record.PhaseSpinors
public import SymPlGH.Evaluation.Odd.Record.PhaseRecipeBuild

@[expose] public section

attribute [local simp] Function.swap

/-!
# The field, the collection and the block spinors of the phase data

Lemma 15.24 (an algebraic realisation in checking coordinates exists, in one conjugation-stable number field
for all bounded tables), Lemma 15.23 (the collection of Theorem 15.22 is read on the component in that realisation).

The fibre image of the trace of a live letter is the standard trace of its site (`omega_trace_unit`): the trace
is the adjoint of the unit, `ω` is a `*`-functor and sends the unit to the unit of the site. When the block
coefficients take finitely many algebraic values, one exact field `L′` with a conjugation and its complex
embedding `j` contain the record field and the field of the block coefficients
(`exists_phaseFieldData`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (siteTrace siteUnit siteAdj ActualCollection)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace VerificationData

variable (V : VerificationData R laws)

/-- **The trace of a live letter is read as the standard trace of its site** (Section 15): the trace is the
adjoint of the unit of the letter algebra. -/
theorem omega_trace_unit (a : Fin V.pieces) (ha : V.Live a) :
    V.omega [a] [] (cplx (oadj laws (ocut R V.comp (compress laws V.proj (letterUnit laws a))))) =
      siteTrace (S := pieceSites V.spin V.parity) a := by
  rw [V.omega_adj _ (V.unit_mem a), V.omega_unit a ha]
  ext y x
  simp [siteAdj, siteUnit, siteTrace, Matrix.transpose_apply]

end VerificationData

namespace VerShared

/-- **The field of the phase data with its complex embedding** (Section 15): an exact
field `L′` over the record field with a conjugation, whose complex embedding `j` is compatible with the
record field and the conjugation and contains the field of the block coefficients. -/
theorem exists_phaseFieldData (V : VerShared R laws) (ha : V.BlockCoeffAlgebraic) :
    ∃ (L' : ExactFieldPresentation) (ι : L.K →+* L'.K) (conj' : L'.K →+* L'.K) (j : L'.K →+* ℂ),
      Function.Injective j ∧ (∀ z, L'.complexEmbedding z = j z) ∧ (∀ z, j (conj' z) = star (j z)) ∧
        (∀ x, j (ι x) = L.complexEmbedding x) ∧ (blockScalarField L V.blockCoeff : Set ℂ) ⊆ Set.range j := by
  obtain ⟨L', ι, conj', hι, hconj, hfield⟩ := V.exists_phaseField ha
  exact ⟨L', ι.toRingHom, conj', L'.complexEmbedding, L'.complexEmbedding_injective, fun _ => rfl, hconj,
    hι, hfield⟩

end VerShared

end SymPlGH.Evaluation.Odd.Record
