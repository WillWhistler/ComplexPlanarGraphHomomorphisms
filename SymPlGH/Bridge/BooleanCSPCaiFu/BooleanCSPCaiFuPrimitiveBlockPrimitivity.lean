module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPrimitiveBlockSupport

/-!
# Primitivity of extracted Cai–Fu quotient factors

An active primitive quotient block has exactly the ports of its
underlying parity component. The port equivalence transports the
component indecomposability theorem to the actual quotient factor.
Inactive quotient blocks are singletons.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.CSP
open scoped Classical BigOperators

/-- The port fiber of an active component is exactly its primitive
quotient block. -/
noncomputable def CaiFuLocalParityFrame.activeComponentPortEquiv
    {K : Type} [Field K] {n : ℕ}
    {relations : List (BooleanPortParity n)}
    (frame : CaiFuLocalParityFrame n relations)
    (unary : Fin n → Fin 2 → K)
    (hsurjective : Function.Surjective frame.componentOf)
    (component : {component : frame.Component //
      frame.PrimitiveActive unary component}) :
    frame.Ports component.val ≃
      caiFuPartitionPorts
        (frame.primitivePortSetoid unary)
        (frame.primitiveIndexEquiv unary hsurjective
          (.inl component)) where
  toFun port := ⟨port.val,
    (frame.primitiveIndexToBlock_active_eq
      unary hsurjective component port.val port.property).symm⟩
  invFun port := ⟨port.val,
    frame.componentOf_activePrimitiveBlockPort
      unary hsurjective component port⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- A quotient block factor evaluated at the block of an index is
the corresponding disjoint-union factor for any local assignment. -/
theorem CaiFuLocalParityFrame.primitiveBlockFactor_indexLocal
    {K : Type} [Field K] {n : ℕ}
    {relations : List (BooleanPortParity n)}
    (frame : CaiFuLocalParityFrame n relations)
    (unary : Fin n → Fin 2 → K)
    (hsurjective : Function.Surjective frame.componentOf)
    (portFactor : Fin n → Fin 2 → K)
    (index :
      {component : frame.Component //
        frame.PrimitiveActive unary component} ⊕
      {port : Fin n //
        ¬ frame.PrimitiveActive unary
          (frame.componentOf port)})
    (bits : caiFuPartitionPorts
      (frame.primitivePortSetoid unary)
      (frame.primitiveIndexEquiv unary hsurjective index) →
      Fin 2) :
    frame.primitiveBlockFactor unary hsurjective portFactor
      (frame.primitiveIndexEquiv unary hsurjective index)
        bits =
      frame.primitiveIndexFactor unary hsurjective portFactor
        index bits := by
  classical
  let globalBits : Fin n → Fin 2 := fun port =>
    if h : Quotient.mk (frame.primitivePortSetoid unary) port =
        frame.primitiveIndexEquiv unary hsurjective index then
      bits ⟨port, h⟩ else 0
  have hrestriction :
      (fun port : caiFuPartitionPorts
        (frame.primitivePortSetoid unary)
        (frame.primitiveIndexEquiv unary hsurjective index) =>
          globalBits port.val) = bits := by
    funext port
    simp [globalBits, port.property]
  rw [← hrestriction]
  exact frame.primitiveBlockFactor_index
    unary hsurjective portFactor index globalBits

/-- On an active quotient block the factor is exactly the original
parity-component factor, with its ports reindexed by the canonical
equivalence. -/
theorem CaiFuLocalParityFrame.primitiveBlockFactor_active_eq
    {K : Type} [Field K] {n : ℕ}
    {relations : List (BooleanPortParity n)}
    (frame : CaiFuLocalParityFrame n relations)
    (unary : Fin n → Fin 2 → K)
    (hsurjective : Function.Surjective frame.componentOf)
    (portFactor : Fin n → Fin 2 → K)
    (component : {component : frame.Component //
      frame.PrimitiveActive unary component})
    (bits : caiFuPartitionPorts
      (frame.primitivePortSetoid unary)
      (frame.primitiveIndexEquiv unary hsurjective
        (.inl component)) → Fin 2) :
    frame.primitiveBlockFactor unary hsurjective portFactor
        (frame.primitiveIndexEquiv unary hsurjective
          (.inl component)) bits =
      frame.factor unary component.val
        (fun port => bits
          (frame.activeComponentPortEquiv
            unary hsurjective component port)) := by
  rw [frame.primitiveBlockFactor_indexLocal]
  rfl

/-- An active primitive quotient factor is nonzero at both of its
antipodal support points. -/
theorem CaiFuLocalParityFrame.primitiveBlockFactor_active_nonzero
    {K : Type} [Field K] {n : ℕ}
    {relations : List (BooleanPortParity n)}
    (frame : CaiFuLocalParityFrame n relations)
    (unary : Fin n → Fin 2 → K)
    (hsurjective : Function.Surjective frame.componentOf)
    (portFactor : Fin n → Fin 2 → K)
    (component : {component : frame.Component //
      frame.PrimitiveActive unary component}) :
    frame.primitiveBlockFactor unary hsurjective portFactor
      (frame.primitiveIndexEquiv unary hsurjective
        (.inl component))
      (fun port => parityFlipColour
        (frame.potential port.val) 0) ≠ 0 ∧
    frame.primitiveBlockFactor unary hsurjective portFactor
      (frame.primitiveIndexEquiv unary hsurjective
        (.inl component))
      (fun port => parityFlipColour
        (frame.potential port.val) 1) ≠ 0 := by
  constructor
  · rw [frame.primitiveBlockFactor_active_eq]
    exact component.property.1
  · rw [frame.primitiveBlockFactor_active_eq]
    exact component.property.2

end SymPlGH.Bridge
