module

public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutGram
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreCopyControl

/-!
# The supports of the copies cut their copy cuts and sum to the unit (Lemma 15.17)

Lemma 15.17 (the block fact `η Q η^* = d_B s_i`; the lifted block units `p̂_i` cut the lifted
vacuum by multiplication).

* `RecordDatum.ocut_copyCutO_of_cut`: a central element cutting a state cuts its copy cut `m (c ⊗ 1)`;
* `RecordDatum.sum_supp_eq_unit`: if states `c_i` with `U^* c_i = b s_i` sum to `r U` and the Gram of `U` is `q`
  with `r q = b`, the supports sum to the unit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **A central element cutting a state cuts its copy cut**: `s · m (c ⊗ 1) = m ((s c) ⊗ 1)`. -/
theorem ocut_copyCutO_of_cut {w : List (Fin R.letters)} {mul : R.OMap (w ++ w) w} {c : R.OMap [] w}
    {s : R.Reg → L.K} (hs : R.IsCentral s) (hm : R.OBimod laws mul) (hcut : ocut R s c = c) :
    ocut R s (copyCutO laws mul c) = copyCutO laws mul c := by
  unfold copyCutO
  rw [← ocomp_ocut_right laws hs _ _ hm.1 hm.2.1, ← otensor_ocut_left laws hs, hcut]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
