module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireMapLaws
public import SymPlGH.Evaluation.Odd.Record.PassageWord

/-!
# Passing the letters of the datum, read with the wire adjoined

Lemma 15.17 (the wire letters adjoined to the datum, the old letters unchanged), Lemma 15.17 (the central elements
passing the physical letters).

The right cut is carried to `R⁺ = R.adjoinWire W` (`adjoinWire_map_rcut`). So a central element of the unit algebra
whose left and right cuts agree on the bimodule maps of `R` has equal cuts on the bimodule maps of `R⁺` between words
of old letters (`ocut_eq_rcut_adjoinWire`): such a map is the reading of a bimodule map of `R`, and the reading carries
both cuts. Nothing is asked of the wire letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {W : R.WireLetters} (laws : R.Laws) (hW : W.Laws)

/-- The reading in `R⁺` follows an equality of the words. -/
theorem heq_adjoinWire_map {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') {f : R.OMap u v}
    {f' : R.OMap u' v'} (hf : HEq f f') : HEq (adjoinWireMap W u v f) (adjoinWireMap W u' v' f') := by
  subst hu hv
  cases eq_of_heq hf
  rfl

/-- **The right cut is carried.** -/
theorem adjoinWire_map_rcut {u v : List (Fin R.letters)} (k : R.Reg → L.K) (f : R.OMap u v) :
    adjoinWireMap W u v (rcut laws k f) = rcut (adjoinWire_laws laws hW) k (adjoinWireMap W u v f) := by
  apply eq_of_heq
  have h0 : adjoinWireMap W [] [] (ocut R k (oid laws [])) =
      ocut (R.adjoinWire W) k (oid (adjoinWire_laws laws hW) []) := by
    rw [adjoinWire_map_ocut, adjoinWire_map_oid laws hW]
    rfl
  have ht := adjoinWire_map_otensor laws hW f (ocut R k (oid laws []))
  rw [h0] at ht
  refine (heq_adjoinWire_map (List.append_nil u).symm (List.append_nil v).symm (heq_ocast _ _ _)).trans ?_
  refine HEq.trans ?_ (heq_ocast _ _ _).symm
  rw [ht]
  exact (heq_ocast _ _ _).symm

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
