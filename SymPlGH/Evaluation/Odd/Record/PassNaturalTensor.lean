module

public import SymPlGH.Evaluation.Odd.Record.VerificationNatural
public import SymPlGH.Evaluation.Odd.Record.PassageWord

/-!
# Passing the physical letters is kept by the tensor product

Lemma 15.17 (the projection rule: actual maps pass every physical letter by the
supplied passages; the class of such maps is closed under tensor products).

`RecordDatum.passNatural_otensor`: if `f` and `g` pass the letters, so does `f ⊗ g`. The passage of
`U U'` is the passage of `U'` followed by that of `U` (`passWord_append`); `g` passes first and then `f`,
by the interchange law.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {p : ℕ}
  {base : Fin p → Fin R.letters}

/-- Reassociating a composite with a transported middle factor gives a heterogeneously equal
composite. -/
theorem heq_ocomp_ocast_assoc {t u v v' w : List (Fin R.letters)} (h : R.OMap v' w) (g : R.OMap u v)
    (f : R.OMap t u) (hv : v = v') :
    HEq (ocomp laws h (ocast R rfl hv (ocomp laws g f))) (ocomp laws (ocomp laws h (ocast R rfl hv g)) f) := by
  subst hv
  exact heq_of_eq (ocomp_assoc laws h g f)

/-- **Passing the physical letters is kept by the tensor product** (Section 15). -/
theorem passNatural_otensor (pass' : R.Passages base) (hp : ∀ a b, R.OBimod laws (pass' a b))
    {U V U' V' : List (Fin p)} (f : R.OMap (R.jflat base U) (R.jflat base V))
    (g : R.OMap (R.jflat base U') (R.jflat base V')) (hf : R.OBimod laws f) (hg : R.OBimod laws g)
    (hnf : R.PassNatural laws pass' f) (hng : R.PassNatural laws pass' g) :
    R.PassNatural laws pass' (ocast R (jflat_append base U U').symm (jflat_append base V V').symm
      (otensor laws f g)) := by
  intro b
  have hP := obimod_passWord laws pass' hp b
  apply eq_of_heq
  -- the left side: `g` passes `b`, then `f` does
  have k1 : HEq (ocomp laws (otensor laws (oid laws (R.jflat base V)) (passWord laws pass' b V'))
        (otensor laws f (otensor laws g (oid laws [b]))))
      (ocomp laws (otensor laws (otensor laws f (oid laws [b])) g)
        (ocast R (v' := (R.jflat base U ++ [b]) ++ R.jflat base U') rfl (by simp)
          (otensor laws (oid laws (R.jflat base U)) (passWord laws pass' b U')))) := by
    have e : ocomp laws (otensor laws (oid laws (R.jflat base V)) (passWord laws pass' b V'))
        (otensor laws f (otensor laws g (oid laws [b]))) =
        ocomp laws (otensor laws f (otensor laws (oid laws [b]) g))
          (otensor laws (oid laws (R.jflat base U)) (passWord laws pass' b U')) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ hf (hP V'), ocomp_oid_left laws _ hf.1, hng b,
        otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_otensor (obimod_oid laws [b]) hg),
        ocomp_oid_right]
    refine (heq_of_eq e).trans ?_
    exact heq_ocomp (g' := otensor laws (otensor laws f (oid laws [b])) g)
      (f' := ocast R (v' := (R.jflat base U ++ [b]) ++ R.jflat base U') rfl (by simp)
          (otensor laws (oid laws (R.jflat base U)) (passWord laws pass' b U')))
      rfl (by simp) (by simp) (heq_otensor_assoc _ _ _).symm (heq_ocast _ _ _).symm
  -- then `f` passes `b`
  have e2 : ocomp laws (otensor laws (passWord laws pass' b V) (oid laws (R.jflat base V')))
      (otensor laws (otensor laws f (oid laws [b])) g) =
      ocomp laws (otensor laws (otensor laws (oid laws [b]) f) g)
        (otensor laws (passWord laws pass' b U) (oid laws (R.jflat base U'))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor hf (obimod_oid laws [b])) (obimod_oid laws _),
      ocomp_oid_left laws _ hg.1, hnf b, otensor_ocomp_obimod laws _ _ _ _ (hP U) hg, ocomp_oid_right]
  have hL := heq_of_eq (passWord_append pass' hp b V V')
  have hR := heq_of_eq (passWord_append pass' hp b U U')
  have hA : HEq (passWord laws pass' b (V ++ V'))
      (ocomp laws (otensor laws (passWord laws pass' b V) (oid laws (R.jflat base V')))
        (ocast R (v' := (R.jflat base V ++ [b]) ++ R.jflat base V') rfl (by simp)
          (otensor laws (oid laws (R.jflat base V)) (passWord laws pass' b V')))) :=
    hL.trans (heq_ocast _ _ _)
  have hA' : HEq (passWord laws pass' b (U ++ U'))
      (ocomp laws (otensor laws (passWord laws pass' b U) (oid laws (R.jflat base U')))
        (ocast R (v' := (R.jflat base U ++ [b]) ++ R.jflat base U') rfl (by simp)
          (otensor laws (oid laws (R.jflat base U)) (passWord laws pass' b U')))) :=
    hR.trans (heq_ocast _ _ _)
  have hB : HEq (otensor laws (ocast R (jflat_append base U U').symm (jflat_append base V V').symm
        (otensor laws f g)) (oid laws [b]))
      (otensor laws f (otensor laws g (oid laws [b]))) :=
    (heq_otensor (jflat_append base U U') (jflat_append base V V') rfl rfl (heq_ocast _ _ _) HEq.rfl).trans
      (heq_otensor_assoc _ _ _)
  have hB' : HEq (otensor laws (oid laws [b]) (ocast R (jflat_append base U U').symm (jflat_append base V V').symm
        (otensor laws f g)))
      (otensor laws (otensor laws (oid laws [b]) f) g) :=
    (heq_otensor rfl rfl (jflat_append base U U') (jflat_append base V V') HEq.rfl (heq_ocast _ _ _)).trans
      (heq_otensor_assoc _ _ _).symm
  refine (heq_ocomp ?hu ?hv ?hw hA hB).trans ?_
  case hu => simp [jflat_append]
  case hv => simp [jflat_append]
  case hw => simp [jflat_append]
  refine HEq.trans (heq_ocomp_ocast_assoc _ _ _ _).symm ?_
  refine (heq_ocomp rfl rfl rfl HEq.rfl ((heq_ocast _ _ _).trans k1)).trans ?_
  rw [ocomp_assoc, e2, ← ocomp_assoc]
  refine HEq.symm ((heq_ocomp ?hu' ?hv' ?hw' hB' hA').trans ?_)
  case hu' => simp [jflat_append]
  case hv' => simp [jflat_append]
  case hw' => simp [jflat_append]
  exact HEq.rfl

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
