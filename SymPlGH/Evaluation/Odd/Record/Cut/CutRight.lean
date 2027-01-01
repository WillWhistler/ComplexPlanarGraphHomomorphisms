module

public import SymPlGH.Evaluation.Odd.Record.Cut.CutPassageNatural

/-!
# The right placement passes the left word by the restricted passage

Lemma 15.24 (restricted actions: a factor placed on the right half passes the left half; a moving neutral
input passes every ordinary letter by a fixed map and meets its action at its letter).

For a bimodule state `y` of `H_μ`, placed on the right of `ν` by the unit of `ν` (`unitLeft ν μ ∘ y`), the action on
a chain composite `X₁ ⋆ X₂` is: `y` enters at the left end (`y ⋆ X₁`), passes the receiving word `ν` by the
restricted passage, and is bent against the physical word of `μ` (`act_rightPlaced_heq`, `act_chain_rightPlaced`,
L2). The proof splits the action with moving inputs at the cut between `ν` and `μ` (`wireOp_append`), the wire
crossing the cut being `H_μ` with the neutral projection as its map on the right half.

* `atUnit_otensor_oid_mul`: `atUnit (y ⊗ 1_w) * X = y ⋆ X` for a left-linear state `y`;
  `atUnit_ocast_otensor_oid_chainComp`: `atUnit (P ⊗ 1_w) (X₁ ⋆ X₂) = (P X₁) ⋆ X₂` with the target reassociated.
* `idTensor_projWord_unitLeft`, `passN_projWord_out`: the neutral projection of the moving word is absorbed by the
  unit on the left and by the restricted passage.
* `wireOp_unitLeft_state`: the action of `unitLeft ν μ ∘ y` on `ν` with `H_μ` leaving is `passN ν μ ∘ (y ⊗ 1)`.
* `unitLeft_comp_state`: `unitLeft ν μ ∘ y = u_ν ⊗ y` for a neutral state `y`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **A left-linear state tensored with an identity acts on a vector as the chain composite**:
`atUnit (y ⊗ 1_w) * X = y ⋆ X`. -/
theorem atUnit_otensor_oid_mul {u w : List (Fin R.letters)} (y : R.OMap [] u) (hy : R.LeftLinear y)
    (X : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) :
    (atUnit (R.regAlgebra laws) (otensor laws y (oid laws w)) :
        Matrix (R.Reg × WordIdx R.letterDim (u ++ w)) (R.Reg × WordIdx R.letterDim w) L.K) * X =
      R.chainComp (atUnit (R.regAlgebra laws) y) X := by
  have e : ocomp laws (otensor laws y (oid laws w)) (otensor laws (oid laws []) (leftExtend (R.regAlgebra laws) X :
      R.OMap [] w)) = otensor laws y (leftExtend (R.regAlgebra laws) X) := by
    rw [otensor_ocomp laws _ _ _ _ (olin_oid []) (obimod_oid laws w).2.1, ocomp_oid_right,
      ocomp_oid_left laws _ (R.leftLinear_leftExtend laws _)]
  rw [oid_nil_otensor laws _ (R.leftLinear_leftExtend laws _)] at e
  have h1 := ocomp_leftExtend_state (laws := laws) (otensor laws y (oid laws w)) (leftLinear_otensor laws _ _) X
  rw [e] at h1
  have h2 := congrArg (atUnit (R.regAlgebra laws)) h1
  rw [atUnit_leftExtend] at h2
  refine h2.symm.trans ?_
  rw [chainComp_eq_atUnit, ← R.eq_leftExtend_atUnit laws hy]

end RecordDatum

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- The neutral projection of the moving word is absorbed by the unit on the left. -/
theorem idTensor_projWord_unitLeft (ν μ : List (Fin V.pieces)) :
    ocomp laws (V.idTensor ν (projWord laws V.proj μ)) (V.unitLeft ν μ) = V.unitLeft ν μ := by
  rw [← V.unitLeft_comp_neutral ν μ (V.neutral_id μ)]
  exact V.neutral_comp_projWord (V.unitLeft_neutral ν μ)

/-- **The restricted passage lands in the neutral range of the moving word.** -/
theorem passN_projWord_out (ν μ : List (Fin V.pieces)) :
    ocomp laws (otensor laws (oid laws (ν.map V.base)) (projWord laws V.proj μ)) (V.passN ν μ) = V.passN ν μ := by
  rw [← V.passN_natural_moving ν μ (V.neutral_id μ)]
  unfold passN wireOp
  rw [← ocomp_assoc, ocomp_ocast_left', ← otensor_ocomp_oid _ _ (V.obimod_neutral (V.neutral_id μ)),
    V.neutral_comp_projWord (V.unitLeft_neutral ν μ)]

/-- The neutral projection of `μ` with no leaving wires after it. -/
def projNil (μ : List (Fin V.pieces)) : R.OMap (R.jflat V.base μ) (R.jflat V.base (μ ++ [])) :=
  ocast R rfl (congrArg (R.jflat V.base) (List.append_nil μ).symm) (projWord laws V.proj μ)

/-- The projection beside the empty word is neutral. -/
theorem projNil_neutral (μ : List (Fin V.pieces)) : V.projNil μ ∈ V.neutral μ (μ ++ []) := by
  have key : ∀ (μ' : List (Fin V.pieces)) (h : μ = μ'),
      ocast R rfl (congrArg (R.jflat V.base) h) (projWord laws V.proj μ) ∈ V.neutral μ μ' := by
    rintro μ' rfl
    exact V.neutral_id μ
  exact key _ (List.append_nil μ).symm

end VerificationData

end SymPlGH.Evaluation.Odd.Record
