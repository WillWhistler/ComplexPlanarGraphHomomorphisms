module

public import SymPlGH.Evaluation.Odd.Record.Cut.CutPassage

/-!
# The restricted passage commutes with the neutral maps of the moving word

Lemma 15.24 (the moving factor of a candidate lies in the corner of the moving word, whose
multiplications are neutral maps), Lemma 15.16 (neutral maps pass the physical letters; the symmetry
by cabling is natural).

* `projWord_comp_neutral`: a neutral map is fixed by the neutral projection of its target.
* `unitLeft_comp_neutral`: `unitLeft ν μ ∘ f = (1_ν ⊗ f) ∘ unitLeft ν μ` for a neutral endomorphism `f` of `H_μ`.
* `passN_natural_moving` (L3a): **a neutral endomorphism of the moving word commutes with the restricted passage**,
  `passN ν μ ∘ (f ⊗ 1_{T_ν}) = (1_{T_ν} ⊗ f) ∘ passN ν μ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped BigOperators Kronecker

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- **A neutral map is fixed by the neutral projection of its target.** -/
alias projWord_comp_neutral := SymPlGH.Evaluation.Odd.Record.VerificationData.projWord_ocomp_neutral

/-- **A neutral endomorphism of the moving word passes the unit on the left.** -/
theorem unitLeft_comp_neutral (ν μ : List (Fin V.pieces)) {f : R.OMap (R.jflat V.base μ) (R.jflat V.base μ)}
    (hf : f ∈ V.neutral μ μ) :
    ocomp laws (V.unitLeft ν μ) f = ocomp laws (V.idTensor ν f) (V.unitLeft ν μ) := by
  have hfb := V.obimod_neutral hf
  have hu := V.obimod_neutral (V.unitState_neutral ν)
  have hP := V.obimod_neutral (V.neutral_id μ)
  -- both sides are `1_ν ⊗ f`
  have hl : HEq (ocomp laws (V.unitLeft ν μ) f) (otensor laws (RecordDatum.unitState laws V.proj ν) f) := by
    have e : ocomp laws (otensor laws (RecordDatum.unitState laws V.proj ν) (projWord laws V.proj μ))
        (otensor laws (oid laws []) f) = otensor laws (RecordDatum.unitState laws V.proj ν) f := by
      rw [otensor_ocomp laws (RecordDatum.unitState laws V.proj ν) (projWord laws V.proj μ) (oid laws []) f
        (olin_oid []) hP.2.1, ocomp_oid_right, V.projWord_comp_neutral hf]
    refine (heq_ocomp rfl (by simp) (jflat_append V.base ν μ) (heq_ocast _ _ _)
      (heq_of_eq (oid_nil_otensor laws f hfb.1)).symm).trans ?_
    exact heq_of_eq e
  have hr : HEq (ocomp laws (V.idTensor ν f) (V.unitLeft ν μ))
      (otensor laws (RecordDatum.unitState laws V.proj ν) f) := by
    have e : ocomp laws (otensor laws (oid laws (R.jflat V.base ν)) f)
        (otensor laws (RecordDatum.unitState laws V.proj ν) (projWord laws V.proj μ)) =
        otensor laws (RecordDatum.unitState laws V.proj ν) f := by
      rw [otensor_ocomp laws (oid laws (R.jflat V.base ν)) f (RecordDatum.unitState laws V.proj ν)
        (projWord laws V.proj μ) hu.2.2 hfb.2.1, ocomp_oid_left laws _ hu.1, V.neutral_comp_projWord hf]
    refine (heq_ocomp rfl (jflat_append V.base ν μ) (jflat_append V.base ν μ) (heq_ocast _ _ _)
      (heq_ocast _ _ _)).trans ?_
    exact heq_of_eq e
  exact eq_of_heq (hl.trans hr.symm)

/-- **(L3a) A neutral endomorphism of the moving word commutes with the restricted passage** (Section 15):
`passN ν μ ∘ (f ⊗ 1_{T_ν}) = (1_{T_ν} ⊗ f) ∘ passN ν μ`. -/
theorem passN_natural_moving (ν μ : List (Fin V.pieces)) {f : R.OMap (R.jflat V.base μ) (R.jflat V.base μ)}
    (hf : f ∈ V.neutral μ μ) :
    ocomp laws (V.passN ν μ) (otensor laws f (oid laws (ν.map V.base))) =
      ocomp laws (otensor laws (oid laws (ν.map V.base)) f) (V.passN ν μ) := by
  have hfb := V.obimod_neutral hf
  have hL := V.obimod_neutral (V.unitLeft_neutral ν μ)
  have hI := V.obimod_idTensor ν hfb
  -- the left side: the unit, then `f`, read before the bend
  have e1 : ocomp laws (otensor laws (V.unitLeft ν μ) (oid laws (ν.map V.base)))
      (otensor laws f (oid laws (ν.map V.base))) =
      ocomp laws (otensor laws (V.idTensor ν f) (oid laws (ν.map V.base)))
        (otensor laws (V.unitLeft ν μ) (oid laws (ν.map V.base))) := by
    rw [← otensor_ocomp_oid _ _ hfb, V.unitLeft_comp_neutral ν μ hf, otensor_ocomp_oid _ _ hL]
  have hc : R.jflat V.base (ν ++ μ) ++ ν.map V.base = (R.jflat V.base ν ++ R.jflat V.base μ) ++ ν.map V.base := by
    simp [jflat_append]
  have step1 : ocomp laws (ocomp laws (V.bendW ν μ) (ocast R rfl hc
        (otensor laws (V.unitLeft ν μ) (oid laws (ν.map V.base))))) (otensor laws f (oid laws (ν.map V.base))) =
      ocomp laws (ocomp laws (V.bendW ν μ) (ocast R rfl hc
        (otensor laws (V.idTensor ν f) (oid laws (ν.map V.base)))))
        (otensor laws (V.unitLeft ν μ) (oid laws (ν.map V.base))) := by
    rw [← ocomp_assoc, ocomp_ocast_left', e1, ← ocomp_ocast_left', ocomp_assoc]
  have hN := V.bendW_natural hf ν
  show ocomp laws (ocomp laws (V.bendW ν μ) (ocast R rfl hc
        (otensor laws (V.unitLeft ν μ) (oid laws (ν.map V.base))))) (otensor laws f (oid laws (ν.map V.base))) =
      ocomp laws (otensor laws (oid laws (ν.map V.base)) f) (ocomp laws (V.bendW ν μ) (ocast R rfl hc
        (otensor laws (V.unitLeft ν μ) (oid laws (ν.map V.base)))))
  rw [step1, ocomp_assoc]
  apply eq_of_heq
  exact heq_ocomp rfl hc rfl hN (heq_ocast _ _ _).symm

end VerificationData

end SymPlGH.Evaluation.Odd.Record
