module

public import SymPlGH.Paper.Section15EntryFormRootScalar

/-!
# Passing a word carried into another word (Section 15)

Lemmas on the central elements whose two actions agree on a word:

* `ocut_eq_rcut_of_passes_input`: a central element passing the input word of a bimodule map
  passes the map;
* `passes_of_leftInverse`: a central element passing a word passes every word carried into it by
  a bimodule map with a bimodule left inverse;
* `passes_wire_of_dualSeed`: a central element passing the word `V^v V` passes `V`, when `V^v`
  has a bimodule vector `j` with `j^* j` a nonzero multiple of the identity (the dual seed placed
  on the left of `V` is then a bimodule isometry up to a scalar).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.EntryForm

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Record
open RecordDatum RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

section Passing

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **A central element passing the input word of a bimodule map passes the map.** -/
theorem ocut_eq_rcut_of_passes_input {z : R.Reg → L.K} (hz : R.IsCentral z) {u v : List (Fin R.letters)}
    (hu : ocut R z (oid laws u) = rcut laws z (oid laws u)) (f : R.OMap u v) (hf : R.OBimod laws f) :
    ocut R z f = rcut laws z f := by
  rw [← ocomp_oid_right laws f, ← ocomp_ocut_right laws hz f (oid laws u) hf.1 hf.2.1, hu,
    ocomp_rcut hz f (oid laws u) hf.1 (obimod_oid laws u)]

/-- **A central element passing a word passes every word carried into it by a bimodule map with a
bimodule left inverse.** -/
theorem passes_of_leftInverse {z : R.Reg → L.K} (hz : R.IsCentral z) {u w : List (Fin R.letters)}
    {s : R.OMap u w} {t : R.OMap w u} (hs : R.OBimod laws s) (ht : R.OBimod laws t)
    (hts : ocomp laws t s = oid laws u) (hw : ocut R z (oid laws w) = rcut laws z (oid laws w)) :
    ocut R z (oid laws u) = rcut laws z (oid laws u) := by
  rw [← hts, ocut_ocomp, ocut_eq_rcut_of_passes_input hz hw t ht, ← rcut_ocomp hz t s hs]

variable {W : R.WireLetters} (hW : W.Laws)

local notation "xl" => adjoinWire_laws laws hW

/-- **A central element passing `V^v V` passes `V`**, given a bimodule vector `j` of `V^v` with
`j^* j = c` for a nonzero scalar `c`: the map `j ⊗ 1 : V → V^v V` is a bimodule map with the
bimodule left inverse `c⁻¹ (j ⊗ 1)^*`. -/
theorem passes_wire_of_dualSeed {z : (R.adjoinWire W).Reg → L.K} (hz : (R.adjoinWire W).IsCentral z)
    (j : (R.adjoinWire W).OMap [] [wireDual]) (hj : (R.adjoinWire W).OBimod xl j) {c : L.K} (hc : c ≠ 0)
    (hjj : ocomp xl (oadj xl j) j = c • oid xl [])
    (hp : ocut (R.adjoinWire W) z (oid xl [wireDual, wire]) = rcut xl z (oid xl [wireDual, wire])) :
    ocut (R.adjoinWire W) z (oid xl [wire]) = rcut xl z (oid xl [wire]) := by
  let s : (R.adjoinWire W).OMap [wire] [wireDual, wire] := otensor xl j (oid xl [wire])
  have hs : (R.adjoinWire W).OBimod xl s := obimod_otensor hj (obimod_oid xl [wire])
  have hadj : oadj xl s = otensor xl (oadj xl j) (oid xl [wire]) := by
    show oadj xl (otensor xl j (oid xl [wire])) = _
    rw [oadj_otensor xl j (oid xl [wire]) hj.2.2 (leftComm_oid xl [wire]), oadj_oid]
  have hss : ocomp xl (oadj xl s) s = c • oid xl [wire] := by
    rw [hadj]
    show ocomp xl (otensor xl (oadj xl j) (oid xl [wire])) (otensor xl j (oid xl [wire])) = _
    rw [otensor_ocomp_obimod xl (oadj xl j) (oid xl [wire]) j (oid xl [wire]) hj (obimod_oid xl [wire]), hjj,
      ocomp_oid_right, otensor_smul_left, otensor_oid_oid]
    rfl
  refine passes_of_leftInverse hz hs (t := c⁻¹ • oadj xl s) (obimod_smul _ (obimod_oadj xl hs)) ?_ hp
  rw [ocomp_smul_left, hss, smul_smul, inv_mul_cancel₀ hc, one_smul]

end Passing

end SymPlGH.Paper.EntryForm
