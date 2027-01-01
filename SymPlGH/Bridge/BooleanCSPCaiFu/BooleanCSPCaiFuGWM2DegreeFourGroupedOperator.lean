module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGWM2DegreeFourActualBoundary
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGWM2DegreeThreeGroupedOperator

/-!
The degree-four M₂ transfer as a standard width-two planar operator.
Reflecting the right EQ₄ branch before joining two middle wires yields the
grouped external colour word.  The source value equals the printed transfer
tensor at every ordered boundary assignment.
-/

@[expose] public section

namespace SymPlGH.Bridge
open SymPlGH.Statement SymPlGH.Diagram.HalfEdge
open SymPlGH.Diagram.OrderedGadget
variable {K : Type} [Field K]

/-- The reflected branch of the degree-four `M₂`. -/
def m2FourReflectedBranch (a b : K) :
    PaletteFormalBoundary (guoWilliamsF2Palette a b)
      ![true,false,true,true] :=
  ((guoWilliamsF2DegreeFourEq a b).attachTwoPortAtFirst
    (guoWilliamsF2GeneratorBoundary a b) (by decide)).rotate.relabelColour (by
      funext i
      fin_cases i <;> decide)

/-- The branch and the reflected branch side by side. -/
def m2FourGroupedPair (a b : K) :=
  (guoWilliamsM2DegreeFourPathTwo a b).juxtapose (m2FourReflectedBranch a b)

/-- The grouped pair with one adjacent pair of ports joined. -/
def m2FourGroupedFirst (a b : K) :=
  (m2FourGroupedPair a b).closeAdjacentCanonical
    (7 : Fin 8) (0 : Fin 8) (6 : Fin 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The grouped pair with both adjacent pairs of ports joined. -/
def m2FourGroupedRaw (a b : K) :=
  (m2FourGroupedFirst a b).closeAdjacentCanonical
    (5 : Fin 6) (0 : Fin 6) (4 : Fin 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The degree-four `M₂` with its inputs and outputs grouped. -/
def m2FourGrouped (a b : K) :
    PaletteFormalBoundary (guoWilliamsF2Palette a b)
      ![false,false,true,true] :=
  (m2FourGroupedRaw a b).rotate.relabelColour (by
    funext i
    fin_cases i <;> decide)

/-- The first grouped degree-four `M2` gadget contracts the path with the reflected branch on one
    edge. -/
theorem m2FourGroupedFirst_value (a b : K)
    (w t0 b0 b1 t1 q : Fin 2) :
    (m2FourGroupedFirst a b).sourceValue ![w,t0,b0,b1,t1,q] =
      ∑ z : Fin 2,
        (guoWilliamsM2DegreeFourPathTwo a b).sourceValue ![z,w,t0,b0] *
          (m2FourReflectedBranch a b).sourceValue ![b1,t1,q,z] := by
  rw [m2FourGroupedFirst, PaletteFormalBoundary.sourceValue_closeAdjacentCanonical]
  change contractBoundaryPair (m2FourGroupedPair a b).sourceValue
    (wrapPairFirst 6) (wrapPairSecond 6)
    (![w,t0,b0,b1,t1,q] ∘ Encoding.FinRemoval.removeTwoEquivOfDistinct
      (wrapPairFirst 6) (wrapPairSecond 6) (wrapPair_distinct 6)) = _
  rw [wrapPair_contract_value]
  simp only [m2FourGroupedPair, PaletteFormalBoundary.sourceValue_juxtapose,
    juxtaposeBoundaryTensor]
  have hleft (z : Fin 2) :
      (Fin.cons z (Fin.snoc ![w,t0,b0,b1,t1,q] z) ∘ Fin.castAdd 4) =
        ![z,w,t0,b0] := by
    funext i
    fin_cases i <;> rfl
  have hright (z : Fin 2) :
      (Fin.cons z (Fin.snoc ![w,t0,b0,b1,t1,q] z) ∘ Fin.natAdd 4) =
        ![b1,t1,q,z] := by
    funext i
    fin_cases i <;> rfl
  simp_rw [hleft, hright]

/-- The raw grouped degree-four `M2` gadget has the values of the `M2` port tensor. -/
theorem m2FourGroupedRaw_value (a b : K)
    (t0 b0 b1 t1 : Fin 2) :
    (m2FourGroupedRaw a b).sourceValue ![t0,b0,b1,t1] =
      guoWilliamsM2PortTensor 4 a b ![t0,t1] ![b0,b1] := by
  rw [m2FourGroupedRaw, PaletteFormalBoundary.sourceValue_closeAdjacentCanonical]
  change contractBoundaryPair (m2FourGroupedFirst a b).sourceValue
    (wrapPairFirst 4) (wrapPairSecond 4)
    (![t0,b0,b1,t1] ∘ Encoding.FinRemoval.removeTwoEquivOfDistinct
      (wrapPairFirst 4) (wrapPairSecond 4) (wrapPair_distinct 4)) = _
  rw [wrapPair_contract_value]
  have houter (w : Fin 2) :
      Fin.cons w (Fin.snoc ![t0,b0,b1,t1] w) =
        ![w,t0,b0,b1,t1,w] := by
    funext i
    fin_cases i <;> rfl
  simp_rw [houter]
  simp only [m2FourGroupedFirst_value]
  have hmirror (q z : Fin 2) :
      (m2FourReflectedBranch a b).sourceValue ![b1,t1,q,z] =
      ((guoWilliamsF2DegreeFourEq a b).attachTwoPortAtFirst
        (guoWilliamsF2GeneratorBoundary a b) (by decide)).sourceValue
        ![t1,q,z,b1] := by
    rw [m2FourReflectedBranch,
      PaletteFormalBoundary.sourceValue_relabelColour,
      PaletteFormalBoundary.sourceValue_rotate]
    change ((guoWilliamsF2DegreeFourEq a b).attachTwoPortAtFirst
      (guoWilliamsF2GeneratorBoundary a b) (by decide)).sourceValue
      (![b1,t1,q,z] ∘ finRotate 4) = _
    congr 1
    funext i
    fin_cases i <;> rfl
  simp_rw [hmirror]
  simp only [guoWilliamsM2DegreeFourPathTwo, guoWilliamsM2DegreeFourPathOne,
    guoWilliamsM2DegreeFourBranch,
    PaletteFormalBoundary.sourceValue_attachTwoPortAtFirst,
    PaletteFormalBoundary.sourceValue_attachTwoPortAtLast,
    PaletteFormalBoundary.twoPortLastContract,
    guoWilliamsF2DegreeFourEq_sourceValue,
    guoWilliamsF2GeneratorBoundary_sourceValue]
  fin_cases t0 <;> fin_cases t1 <;> fin_cases b0 <;> fin_cases b1 <;>
    simp [caiFuCopySignature, guoWilliamsM2PortTensor,
      guoWilliamsGenerator, funext_iff, Fin.forall_fin_succ] <;> ring

private theorem rotateFour_apply (tensor : (Fin 4 → Fin 2) → K)
    (assignment : Fin 4 → Fin 2) :
    (rotateBoundaryTensorLinear 4 tensor) assignment =
      tensor (assignment ∘ finRotate 4) := rfl

/-- The grouped degree-four `M2` gadget at `![t1, t0, b0, b1]` is the degree-four `M2` port tensor
    at `![t0, t1]` and `![b0, b1]`. -/
theorem m2FourGrouped_value (a b : K)
    (t0 t1 b0 b1 : Fin 2) :
    (m2FourGrouped a b).sourceValue ![t1,t0,b0,b1] =
      guoWilliamsM2PortTensor 4 a b ![t0,t1] ![b0,b1] := by
  rw [m2FourGrouped, PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotate]
  rw [rotateFour_apply]
  have hassign : ![t1,t0,b0,b1] ∘ finRotate 4 =
      ![t0,b0,b1,t1] := by
    funext i
    fin_cases i <;> rfl
  rw [hassign]
  exact m2FourGroupedRaw_value a b t0 b0 b1 t1

end SymPlGH.Bridge
