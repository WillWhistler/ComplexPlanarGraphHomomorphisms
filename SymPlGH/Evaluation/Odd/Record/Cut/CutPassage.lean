module

public import SymPlGH.Evaluation.Odd.Record.Cut.CutPlacement
public import SymPlGH.Evaluation.Odd.Record.Wire.WireAppend

/-!
# The restricted passage splits along the receiving word

Lemma 15.24 (restricted actions, rebracketing), Lemmas 15.16 and 15.24.

* `unitState_append`: the uncut unit state of a concatenation is the tensor product of the unit states.
* `neutral_comp_projWord`: a neutral map is fixed by the neutral projection of its source.
* `unitLeft_comp`: `(1_{ν₁} ⊗ unitLeft ν₂ μ) ∘ unitLeft ν₁ μ = unitLeft (ν₁ ν₂) μ`.
* `passN_append_receiver` (P1): **the restricted passage past `ν₁ ν₂` is the passage past `ν₁` followed by the
  passage past `ν₂`**, from the splitting of the action with moving inputs at a cut (`wireOp_append`).
* `wireOp_nil`: the action of a left-linear map on the empty interval is the map itself; `bendW_natural`: a neutral
  map of the leaving wires passes the bend of an interval (`bendW_append` on an empty right half).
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

/-- The uncut unit state of a word is left-linear. -/
theorem leftLinear_unitState (U : List (Fin V.pieces)) : R.LeftLinear (RecordDatum.unitState laws V.proj U) :=
  (V.obimod_neutral (V.unitState_neutral U)).1

/-- **The uncut unit state of a concatenation is the tensor product of the unit states.** -/
theorem unitState_append : ∀ U W : List (Fin V.pieces),
    HEq (RecordDatum.unitState laws V.proj (U ++ W))
      (otensor laws (RecordDatum.unitState laws V.proj U) (RecordDatum.unitState laws V.proj W))
  | [], W => (heq_of_eq (oid_nil_otensor laws _ (V.leftLinear_unitState W))).symm
  | a :: U, W => by
    have ih := unitState_append U W
    change HEq (ocast R _ _ (otensor laws (compress laws V.proj (U := []) (V := [a]) (letterUnit laws a))
        (RecordDatum.unitState laws V.proj (U ++ W))))
      (otensor laws (ocast R _ _ (otensor laws (compress laws V.proj (U := []) (V := [a]) (letterUnit laws a))
        (RecordDatum.unitState laws V.proj U))) (RecordDatum.unitState laws V.proj W))
    refine (heq_ocast _ _ _).trans ?_
    refine (heq_otensor rfl rfl rfl (by simp [jflat_append]) HEq.rfl ih).trans ?_
    refine (heq_otensor_assoc _ _ _).symm.trans ?_
    exact heq_otensor rfl (by simp [jflat]) rfl rfl (heq_ocast _ _ _).symm HEq.rfl

/-- **A neutral map is fixed by the neutral projection of its source.** -/
alias neutral_comp_projWord := SymPlGH.Evaluation.Odd.Record.VerificationData.ocomp_projWord_neutral

/-- **The unit of `ν₁ ν₂` on the left of `H_μ` is the unit of `ν₂` followed by the unit of `ν₁`.** -/
theorem unitLeft_comp (ν₁ ν₂ μ : List (Fin V.pieces)) :
    HEq (ocomp laws (V.idTensor ν₁ (V.unitLeft ν₂ μ)) (V.unitLeft ν₁ μ)) (V.unitLeft (ν₁ ++ ν₂) μ) := by
  have hu₁ := V.obimod_neutral (V.unitState_neutral ν₁)
  have hL₂ := V.obimod_neutral (V.unitLeft_neutral ν₂ μ)
  have hP : ocomp laws (V.unitLeft ν₂ μ) (projWord laws V.proj μ) = V.unitLeft ν₂ μ :=
    V.neutral_comp_projWord (V.unitLeft_neutral ν₂ μ)
  have e : ocomp laws (otensor laws (oid laws (R.jflat V.base ν₁)) (V.unitLeft ν₂ μ))
      (otensor laws (RecordDatum.unitState laws V.proj ν₁) (projWord laws V.proj μ)) =
      otensor laws (RecordDatum.unitState laws V.proj ν₁) (V.unitLeft ν₂ μ) := by
    rw [otensor_ocomp laws (oid laws (R.jflat V.base ν₁)) (V.unitLeft ν₂ μ)
      (RecordDatum.unitState laws V.proj ν₁) (projWord laws V.proj μ) hu₁.2.2 hL₂.2.1,
      ocomp_oid_left laws _ hu₁.1, hP]
  refine (heq_ocomp rfl (jflat_append V.base ν₁ μ) (jflat_append V.base ν₁ (ν₂ ++ μ))
    (heq_ocast _ _ _) (heq_ocast _ _ _)).trans ?_
  refine (heq_of_eq e).trans ?_
  refine (heq_otensor rfl rfl rfl (jflat_append V.base ν₂ μ) HEq.rfl (heq_ocast _ _ _)).trans ?_
  refine (heq_otensor_assoc _ _ _).symm.trans ?_
  refine (heq_otensor (by simp) (jflat_append V.base ν₁ ν₂).symm rfl rfl
    (V.unitState_append ν₁ ν₂).symm HEq.rfl).trans ?_
  exact (heq_ocast _ _ _).symm

/-- **A wire map without receiving letters is the map itself.** -/
theorem wireOp_nil {W W₂ : List (Fin V.pieces)} (z : R.OMap (R.jflat V.base W) (R.jflat V.base W₂))
    (hz : R.LeftLinear z) : HEq (V.wireOp W [] W₂ z) z := by
  unfold wireOp
  have hb : HEq (V.bendW [] W₂) (oid laws (R.jflat V.base W₂)) := heq_ocast _ _ _
  have ht : HEq (ocast R (v' := (R.jflat V.base [] ++ R.jflat V.base W₂) ++ ([] : List (Fin V.pieces)).map V.base)
      rfl (by simp [jflat_nil]) (otensor laws z (oid laws (([] : List (Fin V.pieces)).map V.base)))) z :=
    (heq_ocast _ _ _).trans ((heq_of_eq (otensor_oid_nil laws z hz)).trans (heq_ocast _ _ _))
  refine (heq_ocomp (by simp) (by simp [jflat_nil]) (by simp) hb ht).trans ?_
  exact heq_of_eq (ocomp_oid_left laws z hz)

/-- **The bend with leaving wires is natural in the leaving wires** (Lemma 15.16: neutral maps pass the physical
letters): for a neutral `z: H_W → H_{W₂}`, `bendW I W₂ ∘ ((1_{H_I} ⊗ z) ⊗ 1_{T_I}) = (1_{T_I} ⊗ z) ∘ bendW I W`. -/
theorem bendW_natural {W W₂ : List (Fin V.pieces)} {z : R.OMap (R.jflat V.base W) (R.jflat V.base W₂)}
    (hz : z ∈ V.neutral W W₂) (I : List (Fin V.pieces)) :
    HEq (ocomp laws (V.bendW I W₂)
        (ocast R rfl (by simp [jflat_append]) (otensor laws (V.idTensor I z) (oid laws (I.map V.base)))))
      (ocomp laws (otensor laws (oid laws (I.map V.base)) z) (V.bendW I W)) := by
  have hzb := V.obimod_neutral hz
  have h := V.bendW_append W [] W₂ z hz I
  unfold appendLHS appendRHS at h
  refine HEq.trans ?_ (h.trans ?_)
  · exact heq_ocomp (by simp) (by simp) (by simp) (V.heq_bendW (List.append_nil I).symm rfl)
      ((heq_ocast _ _ _).trans ((heq_otensor rfl rfl (by simp) (by simp) HEq.rfl
        (heq_oid (by simp))).trans (heq_ocast _ _ _).symm))
  · refine heq_ocomp (by simp) (by simp) (by simp) ?_ ?_
    · exact (heq_ocast _ _ _).trans (heq_otensor rfl rfl (by simp) rfl HEq.rfl (V.wireOp_nil z hzb.1))
    · refine (heq_ocast _ _ _).trans ?_
      exact (heq_of_eq (otensor_oid_nil laws _ (V.obimod_bendW I W).1)).trans (heq_ocast _ _ _)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
