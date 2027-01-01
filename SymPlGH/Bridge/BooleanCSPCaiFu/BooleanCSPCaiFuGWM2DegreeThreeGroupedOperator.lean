module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGWM2DegreeThreeActualBoundary
public import SymPlGH.Bridge.PaletteActual.PaletteActualAdjacentTwoPortBoxFirst
public import SymPlGH.Bridge.OuterPairContractionKernel
public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthWordCappedMatrix

@[expose] public section

attribute [local simp] Function.swap

/-!
The degree-three M₂ transfer as a genuine width-two planar operator.

The earlier four-port corolla exposes its ports in alternating cyclic order.
Reflecting one branch before the parallel join gives the grouped physical
boundary `[top₁, top₀, bottom₀, bottom₁]`, with two positive and two
negative ports. The resulting operator has the transpose of the published
top-to-bottom transfer matrix, as dictated by `operatorAssignment`.
-/

namespace SymPlGH.Bridge
open SymPlGH.Statement SymPlGH.Diagram.HalfEdge
open SymPlGH.Diagram.OrderedGadget
variable {K : Type} [Field K]

/-- The reflected branch of the degree-three `M₂`. -/
def m2ThreeReflectedBranch (a b : K) :
    PaletteFormalBoundary (guoWilliamsF2Palette a b)
      ![true,false,true] :=
  ((guoWilliamsF2EqThree a b).attachTwoPortAtFirst
    (guoWilliamsF2GeneratorBoundary a b) (by decide)).rotate.relabelColour (by
      funext i
      fin_cases i <;> decide)

/-- The branch and the reflected branch side by side. -/
def m2ThreeGroupedPair (a b : K) :=
  (guoWilliamsM2DegreeThreePath a b).juxtapose
    (m2ThreeReflectedBranch a b)

/-- The grouped pair with its adjacent ports joined. -/
def m2ThreeGroupedRaw (a b : K) :=
  (m2ThreeGroupedPair a b).closeAdjacentCanonical
    (5 : Fin 6) (0 : Fin 6) (4 : Fin 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The degree-three `M₂` with its inputs and outputs grouped. -/
def m2ThreeGrouped (a b : K) :
    PaletteFormalBoundary (guoWilliamsF2Palette a b)
      ![false,false,true,true] :=
  (m2ThreeGroupedRaw a b).rotate.relabelColour (by
    funext i
    fin_cases i <;> decide)

/-- The raw grouped degree-three `M2` gadget has the values of the `M2` port tensor. -/
theorem m2ThreeGroupedRaw_value (a b : K)
    (t0 b0 b1 t1 : Fin 2) :
    (m2ThreeGroupedRaw a b).sourceValue ![t0,b0,b1,t1] =
      guoWilliamsM2PortTensor 3 a b ![t0,t1] ![b0,b1] := by
  rw [m2ThreeGroupedRaw, PaletteFormalBoundary.sourceValue_closeAdjacentCanonical]
  change contractBoundaryPair (m2ThreeGroupedPair a b).sourceValue
    (wrapPairFirst 4) (wrapPairSecond 4)
    (![t0,b0,b1,t1] ∘ Encoding.FinRemoval.removeTwoEquivOfDistinct
      (wrapPairFirst 4) (wrapPairSecond 4) (wrapPair_distinct 4)) = _
  rw [wrapPair_contract_value]
  simp only [m2ThreeGroupedPair, PaletteFormalBoundary.sourceValue_juxtapose,
    juxtaposeBoundaryTensor]
  have hleft (z : Fin 2) :
      (Fin.cons z (Fin.snoc ![t0,b0,b1,t1] z) ∘ Fin.castAdd 3) =
        ![z,t0,b0] := by
    funext i
    fin_cases i <;> rfl
  have hright (z : Fin 2) :
      (Fin.cons z (Fin.snoc ![t0,b0,b1,t1] z) ∘ Fin.natAdd 3) =
        ![b1,t1,z] := by
    funext i
    fin_cases i <;> rfl
  simp_rw [hleft, hright]
  have hmirror (z : Fin 2) :
      (m2ThreeReflectedBranch a b).sourceValue ![b1,t1,z] =
      ((guoWilliamsF2EqThree a b).attachTwoPortAtFirst
        (guoWilliamsF2GeneratorBoundary a b) (by decide)).sourceValue
        ![t1,z,b1] := by
    rw [m2ThreeReflectedBranch,
      PaletteFormalBoundary.sourceValue_relabelColour,
      PaletteFormalBoundary.sourceValue_rotate]
    change ((guoWilliamsF2EqThree a b).attachTwoPortAtFirst
      (guoWilliamsF2GeneratorBoundary a b) (by decide)).sourceValue
      (![b1,t1,z] ∘ finRotate 3) = _
    congr 1
    funext i
    fin_cases i <;> rfl
  simp_rw [hmirror]
  simp only [guoWilliamsM2DegreeThreePath,
    guoWilliamsM2DegreeThreeBranch,
    PaletteFormalBoundary.sourceValue_attachTwoPortAtFirst,
    PaletteFormalBoundary.sourceValue_attachTwoPortAtLast,
    PaletteFormalBoundary.twoPortLastContract,
    guoWilliamsF2EqThree_sourceValue,
    guoWilliamsF2GeneratorBoundary_sourceValue]
  fin_cases t0 <;> fin_cases t1 <;> fin_cases b0 <;> fin_cases b1 <;>
    simp [caiFuCopySignature, guoWilliamsM2PortTensor,
      guoWilliamsGenerator, funext_iff, Fin.forall_fin_succ]


private theorem rotateFour_apply (tensor : (Fin 4 → Fin 2) → K)
    (assignment : Fin 4 → Fin 2) :
    (rotateBoundaryTensorLinear 4 tensor) assignment =
      tensor (assignment ∘ finRotate 4) := rfl

/-- The grouped degree-three `M2` gadget at `![t1, t0, b0, b1]` is the degree-three `M2` port
    tensor at `![t0, t1]` and `![b0, b1]`. -/
theorem m2ThreeGrouped_value (a b : K)
    (t0 t1 b0 b1 : Fin 2) :
    (m2ThreeGrouped a b).sourceValue ![t1,t0,b0,b1] =
      guoWilliamsM2PortTensor 3 a b ![t0,t1] ![b0,b1] := by
  rw [m2ThreeGrouped, PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotate]
  rw [rotateFour_apply]
  have hassign : ![t1,t0,b0,b1] ∘ finRotate 4 =
      ![t0,b0,b1,t1] := by
    funext i
    fin_cases i <;> rfl
  rw [hassign]
  exact m2ThreeGroupedRaw_value a b t0 b0 b1 t1


end SymPlGH.Bridge
