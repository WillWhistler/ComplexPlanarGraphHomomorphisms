module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPhysicalPortProduct
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuIncompatibleSupportDeletion
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSingletonGroupedProductDeletion

/-!
# Internal-variable form of the compatible-case star gadget

The retained tail port is an external Boolean colour. Every other
tail port is an internal CSP variable with one unary occurrence.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- Splitting a full Boolean assignment into one selected bit and
the assignments on all remaining physical ports. -/
noncomputable def caiFuPortAssignmentSplitEquiv
    {Port : Type} (survivor : Port) :
    (Fin 2 × ({port : Port // port ≠ survivor} → Fin 2)) ≃
      (Port → Fin 2) where
  toFun pair := caiFuFillRemovedPort survivor pair.1 pair.2
  invFun bits := (bits survivor, caiFuWithoutPort survivor bits)
  left_inv := by
    intro pair
    apply Prod.ext
    · exact caiFuFillRemovedPort_removed survivor pair.1 pair.2
    · exact caiFuWithoutPort_filled survivor pair.1 pair.2
  right_inv := by
    intro bits
    exact caiFuFillRemovedPort_original survivor bits

/-- A sum over full assignments with a pinned port is a sum over
assignments of the other ports. -/
theorem caiFuSum_pin_eq_internalSum
    {K Port : Type} [Field K] [Fintype Port]
    (survivor : Port) (state : Fin 2)
    (factor : (Port → Fin 2) → K) :
    (∑ bits : Port → Fin 2,
      (if bits survivor = state then 1 else 0) *
        factor bits) =
      ∑ internal : {port : Port // port ≠ survivor} → Fin 2,
        factor (caiFuFillRemovedPort survivor state
          internal) := by
  classical
  let equiv := caiFuPortAssignmentSplitEquiv survivor
  let summand : (Port → Fin 2) → K := fun bits =>
    (if bits survivor = state then 1 else 0) * factor bits
  have hreindex : (∑ bits : Port → Fin 2, summand bits) =
      ∑ pair : Fin 2 ×
          ({port : Port // port ≠ survivor} → Fin 2),
        summand (equiv pair) := by
    exact Fintype.sum_equiv equiv.symm summand
      (fun pair => summand (equiv pair))
        (by intro bits; simp)
  change (∑ bits : Port → Fin 2, summand bits) = _
  rw [hreindex, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single state]
  · simp [summand, equiv, caiFuPortAssignmentSplitEquiv]
  · intro other _ hneq
    simp [summand, equiv, caiFuPortAssignmentSplitEquiv,
      caiFuFillRemovedPort_removed, hneq]
  · simp

/-- The retained anchor's dummy unary weight is one, since it is
the second external colour of the binary gadget. -/
theorem caiFuPhysicalUnaryWeight_retainedAnchor
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (retained : Quotient partition)
    (anchor : (block : Quotient partition) →
      caiFuPartitionPorts partition block)
    (initial final : Quotient partition → K) :
    caiFuPhysicalUnaryWeight partition retained
        anchor initial final (anchor retained).val = 1 := by
  classical
  simp [caiFuPhysicalUnaryWeight,
    (anchor retained).property]

/-- The open star gadget's value is a sum over its internal ports.
The original first port and selected retained port are boundary
colours; every internal port has one normalized unary occurrence. -/
noncomputable def caiFuStarInternalBinarySum
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (original : Fin 2 → (Port → Fin 2) → K)
    (retained : Quotient partition)
    (anchor : (block : Quotient partition) →
      caiFuPartitionPorts partition block)
    (initial final : Quotient partition → K)
    (firstBit retainedBit : Fin 2) : K :=
  let survivor := (anchor retained).val
  ∑ internal : {port : Port // port ≠ survivor} → Fin 2,
    (∏ port : {port : Port // port ≠ survivor},
      if internal port = 0 then 1 else
        caiFuPhysicalUnaryWeight partition retained
          anchor initial final port.val) *
      original firstBit
        (caiFuFillRemovedPort survivor retainedBit internal)

/-- The indicator-pinned star sum is exactly the open gadget's
internal-variable sum, with no scalar or cancellation. -/
theorem caiFuPortStarBinarySum_eq_internalSum
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (original : Fin 2 → (Port → Fin 2) → K)
    (retained : Quotient partition)
    (anchor : (block : Quotient partition) →
      caiFuPartitionPorts partition block)
    (initial final : Quotient partition → K)
    (firstBit retainedBit : Fin 2) :
    caiFuPortStarBinarySum partition original retained
        anchor initial final firstBit retainedBit =
      caiFuStarInternalBinarySum partition original retained
        anchor initial final firstBit retainedBit := by
  classical
  let survivor := (anchor retained).val
  let weight := caiFuPhysicalUnaryWeight partition retained
    anchor initial final
  unfold caiFuPortStarBinarySum
  simp only [mul_assoc]
  rw [caiFuSum_pin_eq_internalSum survivor retainedBit]
  unfold caiFuStarInternalBinarySum
  apply Finset.sum_congr rfl
  intro internal _
  have hproduct :=
    caiFuSingletonFactorProduct_fillRemoved
      (fun port state => if state = 0 then 1 else weight port)
      survivor retainedBit internal
  have hsurvivor : weight survivor = 1 :=
    caiFuPhysicalUnaryWeight_retainedAnchor
      partition retained anchor initial final
  simp only [caiFuSingletonFactorProduct] at hproduct
  simp only [hsurvivor, ite_self, one_mul] at hproduct
  rw [hproduct]

end SymPlGH.Bridge
