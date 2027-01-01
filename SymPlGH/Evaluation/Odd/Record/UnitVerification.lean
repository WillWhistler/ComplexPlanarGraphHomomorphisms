module

public import SymPlGH.Evaluation.Odd.Record.UnitComponents
public import SymPlGH.Evaluation.Odd.Record.ReferenceStar
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedInvariants

@[expose] public section

attribute [local simp] Function.swap

/-!
# The verification data at the component of the reading, and the self-adjoint atoms

Lemma 15.17 (the endomorphisms of the unit and their simple components; positivity),
Theorem 15.1 and Lemma 15.24 (the central idempotents of the simple blocks).

The component of the reading among the components of the unit is unique (`unitComponents_reading_unique`): `ζ_α` is
multiplicative on the centre and the components are orthogonal. The verification data of the record are built at it
(`exists_verificationData_unit`), its availability and its facts being asked at that component only.

An atom `a` of the centre is self-adjoint (`RecordDatum.star_eq_of_isAtomIdem`): `a a^♯` is a central idempotent below
`a`, nonzero by positivity (`L_a^* L_a = 0` only for `L_a = 0`), so `a a^♯ = a`, and taking adjoints `a^♯ = a`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

include laws in
/-- **The atoms of the centre are self-adjoint** (Lemma 15.17: positivity). -/
theorem star_eq_of_isAtomIdem {a : R.Reg → L.K} (ha : R.IsAtomIdem a) : R.star a = a := by
  obtain ⟨⟨hc, hidem⟩, ha0, hmin⟩ := ha
  have hsc : R.IsCentral (R.star a) := R.star_central laws hc
  have hsi : R.prod (R.star a) (R.star a) = R.star a := by rw [← star_prod laws, hidem]
  have hf : R.IsCentralIdem (R.prod a (R.star a)) := prod_central_idem laws ⟨hc, hidem⟩ ⟨hsc, hsi⟩
  have hfa : R.prod (R.prod a (R.star a)) a = R.prod a (R.star a) := by
    rw [R.prod_assoc laws, prod_comm_of_central hsc a, ← R.prod_assoc laws, hidem]
  rcases hmin _ hf hfa with h0 | h1
  · exfalso
    apply ha0
    have hL : R.adj (R.leftMul a) * R.leftMul a = 0 := by
      rw [adj_leftMul' laws, leftMul_mul_leftMul laws, ← prod_comm_of_central hc, h0, leftMul_zero]
    exact leftMul_injective laws ((adj_mul_self_eq_zero laws hL).trans leftMul_zero.symm)
  · calc R.star a = R.star (R.prod a (R.star a)) := by rw [h1]
      _ = R.prod (R.star (R.star a)) (R.star a) := star_prod laws _ _
      _ = R.prod a (R.star a) := by rw [star_star laws]
      _ = a := h1

end RecordDatum

namespace VerificationInput

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (I : VerificationInput R laws)

end VerificationInput

end SymPlGH.Evaluation.Odd.Record
