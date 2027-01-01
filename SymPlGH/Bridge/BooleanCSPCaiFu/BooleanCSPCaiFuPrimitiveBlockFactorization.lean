module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPrimitiveBlockIndex

/-!
# Primitive-block factorization of product-type signatures

The active-component and inactive-port factors are indexed by the
primitive port quotient. This turns the semantic component
construction into the literal partition factorization of Cai–Fu
Definition 2.22.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.CSP
open scoped Classical BigOperators

/-- A factor on an index from the active-component/inactive-port
disjoint union. It depends only on the bits in the corresponding
primitive block. -/
noncomputable def CaiFuLocalParityFrame.primitiveIndexFactor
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
      Fin 2) : K :=
  match index with
  | .inl component =>
      frame.factor unary component.val
        (fun port => bits ⟨port.val,
          (frame.primitiveIndexToBlock_active_eq
            unary hsurjective component port.val
              port.property).symm⟩)
  | .inr port =>
      portFactor port.val (bits ⟨port.val, rfl⟩)

/-- Transport the disjoint-union factor to a function on each actual
primitive quotient block. -/
noncomputable def CaiFuLocalParityFrame.primitiveBlockFactor
    {K : Type} [Field K] {n : ℕ}
    {relations : List (BooleanPortParity n)}
    (frame : CaiFuLocalParityFrame n relations)
    (unary : Fin n → Fin 2 → K)
    (hsurjective : Function.Surjective frame.componentOf)
    (portFactor : Fin n → Fin 2 → K)
    (block : frame.PrimitiveBlock unary)
    (bits : caiFuPartitionPorts
      (frame.primitivePortSetoid unary) block → Fin 2) : K :=
  let index :=
    (frame.primitiveIndexEquiv unary hsurjective).symm block
  frame.primitiveIndexFactor unary hsurjective portFactor
    index
    (fun port => bits ⟨port.val,
      port.property.trans
        ((frame.primitiveIndexEquiv unary hsurjective).apply_symm_apply block)⟩)

/-- Evaluating a quotient factor at the block represented by an
index recovers the original active or unary factor. -/
theorem CaiFuLocalParityFrame.primitiveBlockFactor_index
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
    (bits : Fin n → Fin 2) :
    frame.primitiveBlockFactor unary hsurjective portFactor
      (frame.primitiveIndexEquiv unary hsurjective index)
      (fun port => bits port.val) =
    frame.primitiveIndexFactor unary hsurjective portFactor
      index (fun port => bits port.val) := by
  classical
  simpa only [primitiveBlockFactor] using
    congrArg (fun current =>
      frame.primitiveIndexFactor unary hsurjective
        portFactor current (fun port => bits port.val))
      ((frame.primitiveIndexEquiv unary hsurjective).symm_apply_apply index)

/-- The product over primitive blocks is exactly the assembled
product of active multi-port factors and inactive unary factors. -/
theorem CaiFuLocalParityFrame.primitiveBlockFactor_product
    {K : Type} [Field K] {n : ℕ}
    {relations : List (BooleanPortParity n)}
    (frame : CaiFuLocalParityFrame n relations)
    (unary : Fin n → Fin 2 → K)
    (hsurjective : Function.Surjective frame.componentOf)
    (portFactor : Fin n → Fin 2 → K)
    (bits : Fin n → Fin 2) :
    (∏ block : frame.PrimitiveBlock unary,
      frame.primitiveBlockFactor unary hsurjective
        portFactor block (fun port => bits port.val)) =
    (∏ component : frame.Component,
      if frame.PrimitiveActive unary component then
        frame.factor unary component
          (fun port => bits port.val) else 1) *
    (∏ port : Fin n,
      if frame.PrimitiveActive unary
          (frame.componentOf port) then 1
      else portFactor port (bits port)) := by
  classical
  let equiv := frame.primitiveIndexEquiv unary hsurjective
  have hindex :
      (∏ block : frame.PrimitiveBlock unary,
        frame.primitiveBlockFactor unary hsurjective
          portFactor block (fun port => bits port.val)) =
      ∏ index :
          {component : frame.Component //
            frame.PrimitiveActive unary component} ⊕
          {port : Fin n //
            ¬ frame.PrimitiveActive unary
              (frame.componentOf port)},
        frame.primitiveIndexFactor unary hsurjective
          portFactor index (fun port => bits port.val) := by
    symm
    apply Fintype.prod_equiv equiv
    intro index
    exact (frame.primitiveBlockFactor_index
      unary hsurjective portFactor index bits).symm
  rw [hindex, Fintype.prod_sum_type]
  simp only [primitiveIndexFactor]
  have hactive :
      (∏ component : {component : frame.Component //
          frame.PrimitiveActive unary component},
        frame.factor unary component.val
          (fun port => bits port.val)) =
      ∏ component : frame.Component,
        if frame.PrimitiveActive unary component then
          frame.factor unary component
            (fun port => bits port.val) else 1 := by
    simpa using (Fintype.prod_dite
      (p := frame.PrimitiveActive unary)
      (f := fun component _ =>
        frame.factor unary component
          (fun port => bits port.val))
      (g := fun _ _ => (1 : K))).symm
  have hinactive :
      (∏ port : {port : Fin n //
          ¬ frame.PrimitiveActive unary
            (frame.componentOf port)},
        portFactor port.val (bits port.val)) =
      ∏ port : Fin n,
        if frame.PrimitiveActive unary
            (frame.componentOf port) then 1
        else portFactor port (bits port) := by
    simpa using (Fintype.prod_dite
      (p := fun port : Fin n =>
        frame.PrimitiveActive unary
          (frame.componentOf port))
      (f := fun _ _ => (1 : K))
      (g := fun port _ =>
        portFactor port (bits port))).symm
  rw [hactive, hinactive]

/-- A nonzero product-type signature has an exact factorization over
its primitive port quotient, with a nonzero scalar and every block
factor nonzero somewhere. This is the value and indexing content of
Cai–Fu Definition 2.22 for the extracted parity frame. -/
theorem caiFuProductType_extractPrimitiveBlockFactorization
    {K : Type} [Field K]
    (sig : SymPlGH.Statement.Signature K 2)
    (hproduct : SymPlGH.GHStatement.IsBinaryProductType sig)
    (hnonzero : ∃ bits : Fin sig.arity → Fin 2,
      sig.table bits ≠ 0) :
    ∃ (scalar : K)
      (unary : Fin sig.arity → Fin 2 → K)
      (relations : List (BooleanPortParity sig.arity))
      (frame : CaiFuLocalParityFrame sig.arity relations)
      (portFactor : Fin sig.arity → Fin 2 → K)
      (hsurjective : Function.Surjective frame.componentOf),
      scalar ≠ 0 ∧
      (∀ bits : Fin sig.arity → Fin 2,
        sig.table bits = scalar *
          ∏ block : frame.PrimitiveBlock unary,
            frame.primitiveBlockFactor unary hsurjective
              portFactor block (fun port => bits port.val)) ∧
      (∀ block : frame.PrimitiveBlock unary,
        ∃ localBits : caiFuPartitionPorts
            (frame.primitivePortSetoid unary) block → Fin 2,
          frame.primitiveBlockFactor unary hsurjective
            portFactor block localBits ≠ 0) := by
  classical
  obtain ⟨scalar, unary, relations, frame,
    portFactor, hsurjective, hfactor, _⟩ :=
    caiFuProductType_extractActiveAndUnaryProduct
      sig hproduct hnonzero
  have hprimitive : ∀ bits : Fin sig.arity → Fin 2,
      sig.table bits = scalar *
        ∏ block : frame.PrimitiveBlock unary,
          frame.primitiveBlockFactor unary hsurjective
            portFactor block (fun port => bits port.val) := by
    intro bits
    rw [frame.primitiveBlockFactor_product]
    simpa only [mul_assoc] using hfactor bits
  obtain ⟨reference, hreference⟩ := hnonzero
  have hscalar : scalar ≠ 0 := by
    intro hzero
    have hvalue := hprimitive reference
    rw [hzero, zero_mul] at hvalue
    exact hreference hvalue
  have hproductNonzero :
      (∏ block : frame.PrimitiveBlock unary,
        frame.primitiveBlockFactor unary hsurjective
          portFactor block
            (fun port => reference port.val)) ≠ 0 := by
    intro hzero
    have hvalue := hprimitive reference
    rw [hzero, mul_zero] at hvalue
    exact hreference hvalue
  refine ⟨scalar, unary, relations, frame, portFactor,
    hsurjective, hscalar, hprimitive, ?_⟩
  intro block
  refine ⟨(fun port => reference port.val), ?_⟩
  exact (Finset.prod_ne_zero_iff.mp hproductNonzero)
    block (Finset.mem_univ block)

end SymPlGH.Bridge
