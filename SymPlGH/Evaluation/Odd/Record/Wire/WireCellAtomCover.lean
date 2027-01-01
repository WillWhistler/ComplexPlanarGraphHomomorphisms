module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellCover
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorCutGrams

/-!
# Every atom of the scalars lies below a diagonal type when the supports sum to a nonzero multiple of the unit

Lemma 15.17 (available supports: central, closed under products, finitely many; the simple
components under a minimal available projection).

When the supports of the copies of the centre sum to a nonzero multiple `λ·1` of the unit at the base, they do so at
every position (`SlotOrbit.sum_suppAt_eq_smul_unit`), and every atom of the scalars below an incidence then lies below
the incidence of a diagonal type (`RecordVacua.exists_type_below_atom_of_sum`): `c · Σ_i s_i = λ c ≠ 0`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace SlotOrbit

variable (O : SlotOrbit R) {ι : Type} [Fintype ι] (A : LabelAction R ι)

include laws in
/-- **The supports sum to a multiple of the unit at every position when they do at the base.** -/
theorem sum_suppAt_eq_smul_unit {s : ι → R.Reg → L.K} {lam : L.K} (hs : ∑ i, s i = lam • R.unit) (p : O.V) :
    ∑ i, O.suppAt A s p i = lam • R.unit := by
  rw [O.sum_suppAt A s p, hs, Matrix.mulVec_smul, laws.slotAction_unit]

end SlotOrbit

namespace RecordVacua

variable {X : RecordVacua laws}

/-- **An atom of the scalars below an incidence lies below the incidence of a diagonal type** (Section 15), when the
supports of a position sum to a nonzero multiple of the unit. -/
theorem exists_type_below_atom_of_sum (hW : X.wholeLifts.Laws) {ls : Set (Fin R.letters)} {c : R.Reg → L.K}
    (hc : (X.wholeLifts.scalarLetterAlgebra hW ls).IsAtom c) (v : X.V) (si : Finset (X.ι v)) {lam : L.K}
    (hlam : lam ≠ 0) (hs : ∑ i ∈ si, X.s v i = lam • R.unit) (d : X.Inc v) (hd : R.prod c (X.z v d) = c) :
    ∃ i ∈ si, R.prod c (X.wholeLifts.inc ⟨v, i, i, d⟩) = c := by
  have e : R.prod c (lam • R.unit) = lam • R.prod c R.unit := R.prod_smul_right lam c R.unit
  have hne : R.prod c (∑ i ∈ si, X.s v i) ≠ 0 := by
    rw [hs, e, R.prod_unit_right' laws c]
    exact smul_ne_zero hlam hc.2.2.2.1
  exact X.exists_type_below_atom_of_ne hW hc v si hne d hd

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
