module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPrimitiveBlockFactorization

/-!
# Support of extracted Cai–Fu primitive blocks

Each actual primitive quotient factor is supported on a pair of
antipodal assignments. Active blocks inherit the parity component's
two-point support. Inactive blocks contain one physical port, where
the two antipodal assignments exhaust the Boolean possibilities.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.CSP
open scoped Classical BigOperators

/-- Any port in an active primitive block belongs to that active
component. -/
theorem CaiFuLocalParityFrame.componentOf_activePrimitiveBlockPort
    {K : Type} [Field K] {n : ℕ}
    {relations : List (BooleanPortParity n)}
    (frame : CaiFuLocalParityFrame n relations)
    (unary : Fin n → Fin 2 → K)
    (hsurjective : Function.Surjective frame.componentOf)
    (component : {component : frame.Component //
      frame.PrimitiveActive unary component})
    (port : caiFuPartitionPorts
      (frame.primitivePortSetoid unary)
      (frame.primitiveIndexEquiv unary hsurjective
        (.inl component))) :
    frame.componentOf port.val = component.val := by
  have hrepresentative :
      Quotient.mk (frame.primitivePortSetoid unary) port.val =
      Quotient.mk (frame.primitivePortSetoid unary)
        (Classical.choose (hsurjective component.val)) := by
    exact port.property
  have hrelated := Quotient.exact hrepresentative
  rcases hrelated with hsame | ⟨hcomponent, _⟩
  · rw [hsame]
    exact Classical.choose_spec (hsurjective component.val)
  · rw [hcomponent]
    exact Classical.choose_spec (hsurjective component.val)

/-- An inactive primitive block contains just its indexing physical
port. -/
theorem CaiFuLocalParityFrame.port_eq_of_inactivePrimitiveBlockPort
    {K : Type} [Field K] {n : ℕ}
    {relations : List (BooleanPortParity n)}
    (frame : CaiFuLocalParityFrame n relations)
    (unary : Fin n → Fin 2 → K)
    (hsurjective : Function.Surjective frame.componentOf)
    (source : {port : Fin n //
      ¬ frame.PrimitiveActive unary
        (frame.componentOf port)})
    (port : caiFuPartitionPorts
      (frame.primitivePortSetoid unary)
      (frame.primitiveIndexEquiv unary hsurjective
        (.inr source))) :
    port.val = source.val := by
  exact (frame.port_eq_of_primitiveBlock_eq_inactive
    unary source.val port.val source.property
      port.property.symm).symm

/-- Every primitive quotient factor has the expected antipodal
support. The same pair is written using the parity potential on
physical ports, including singleton inactive blocks. -/
theorem CaiFuLocalParityFrame.primitiveIndexFactor_twoPointSupport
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
      Fin 2)
    (hnonzero : frame.primitiveIndexFactor unary hsurjective
      portFactor index bits ≠ 0) :
    bits = (fun port => parityFlipColour
      (frame.potential port.val) 0) ∨
    bits = (fun port => parityFlipColour
      (frame.potential port.val) 1) := by
  classical
  cases index with
  | inl component =>
      let localBits : frame.Ports component.val → Fin 2 :=
        fun port => bits ⟨port.val,
          (frame.primitiveIndexToBlock_active_eq
            unary hsurjective component port.val
              port.property).symm⟩
      have hlocal : frame.factor unary component.val
          localBits ≠ 0 := by
        exact hnonzero
      rcases frame.factor_twoPointSupport
          unary component.val localBits hlocal with hzero | hone
      · left
        funext port
        let componentPort : frame.Ports component.val :=
          ⟨port.val,
            frame.componentOf_activePrimitiveBlockPort
              unary hsurjective component port⟩
        have hvalue := congrFun hzero componentPort
        simpa [localBits, componentPort] using hvalue
      · right
        funext port
        let componentPort : frame.Ports component.val :=
          ⟨port.val,
            frame.componentOf_activePrimitiveBlockPort
              unary hsurjective component port⟩
        have hvalue := congrFun hone componentPort
        simpa [localBits, componentPort] using hvalue
  | inr source =>
      let sourcePort : caiFuPartitionPorts
          (frame.primitivePortSetoid unary)
          (frame.primitiveIndexEquiv unary hsurjective
            (.inr source)) := ⟨source.val, rfl⟩
      have hbit : bits sourcePort =
          parityFlipColour (frame.potential source.val) 0 ∨
        bits sourcePort =
          parityFlipColour (frame.potential source.val) 1 := by
        generalize hcolour : bits sourcePort = colour
        fin_cases colour <;>
          cases frame.potential source.val <;> decide
      rcases hbit with hzero | hone
      · left
        funext port
        have hsame := frame.port_eq_of_inactivePrimitiveBlockPort
          unary hsurjective source port
        have hport : port = sourcePort := Subtype.ext hsame
        simpa [hport, sourcePort] using hzero
      · right
        funext port
        have hsame := frame.port_eq_of_inactivePrimitiveBlockPort
          unary hsurjective source port
        have hport : port = sourcePort := Subtype.ext hsame
        simpa [hport, sourcePort] using hone

/-- Every factor of the actual primitive quotient is supported on a
single antipodal pair. This is the generalized-equality support
clause in Cai–Fu Definition 2.22. -/
theorem CaiFuLocalParityFrame.primitiveBlockFactor_twoPointSupport
    {K : Type} [Field K] {n : ℕ}
    {relations : List (BooleanPortParity n)}
    (frame : CaiFuLocalParityFrame n relations)
    (unary : Fin n → Fin 2 → K)
    (hsurjective : Function.Surjective frame.componentOf)
    (portFactor : Fin n → Fin 2 → K)
    (block : frame.PrimitiveBlock unary)
    (bits : caiFuPartitionPorts
      (frame.primitivePortSetoid unary) block → Fin 2)
    (hnonzero : frame.primitiveBlockFactor unary hsurjective
      portFactor block bits ≠ 0) :
    bits = (fun port => parityFlipColour
      (frame.potential port.val) 0) ∨
    bits = (fun port => parityFlipColour
      (frame.potential port.val) 1) := by
  classical
  let equiv := frame.primitiveIndexEquiv unary hsurjective
  let index := equiv.symm block
  let localBits : caiFuPartitionPorts
      (frame.primitivePortSetoid unary)
      (equiv index) → Fin 2 :=
    fun port => bits ⟨port.val,
      port.property.trans (equiv.apply_symm_apply block)⟩
  have hindex :
      frame.primitiveIndexFactor unary hsurjective
        portFactor index localBits ≠ 0 := hnonzero
  rcases frame.primitiveIndexFactor_twoPointSupport
      unary hsurjective portFactor index localBits hindex with
    hzero | hone
  · left
    funext port
    let indexPort : caiFuPartitionPorts
        (frame.primitivePortSetoid unary)
        (equiv index) :=
      ⟨port.val,
        port.property.trans
          (equiv.apply_symm_apply block).symm⟩
    have hvalue := congrFun hzero indexPort
    simpa [localBits, indexPort] using hvalue
  · right
    funext port
    let indexPort : caiFuPartitionPorts
        (frame.primitivePortSetoid unary)
        (equiv index) :=
      ⟨port.val,
        port.property.trans
          (equiv.apply_symm_apply block).symm⟩
    have hvalue := congrFun hone indexPort
    simpa [localBits, indexPort] using hvalue

end SymPlGH.Bridge
