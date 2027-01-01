module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPrimitiveFactorProductAssembly

/-!
# Indexing Cai–Fu primitive blocks

The primitive port quotient is exactly the disjoint union of active
parity components and individual ports of inactive components. This
is the index conversion needed to turn the assembled product into a
literal product over primitive blocks.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.CSP
open scoped Classical BigOperators

/-- Map an active component or inactive physical port to its
primitive port block. The representative of an active component is
chosen using nonemptiness of its port fiber. -/
noncomputable def CaiFuLocalParityFrame.primitiveIndexToBlock
    {K : Type} [Field K] {n : ℕ}
    {relations : List (BooleanPortParity n)}
    (frame : CaiFuLocalParityFrame n relations)
    (unary : Fin n → Fin 2 → K)
    (hsurjective : Function.Surjective frame.componentOf) :
    {component : frame.Component //
      frame.PrimitiveActive unary component} ⊕
      {port : Fin n //
        ¬ frame.PrimitiveActive unary
          (frame.componentOf port)} →
      frame.PrimitiveBlock unary
  | .inl component =>
      Quotient.mk (frame.primitivePortSetoid unary)
        (Classical.choose (hsurjective component.val))
  | .inr port =>
      Quotient.mk (frame.primitivePortSetoid unary) port.val

/-- Two representatives of an active component have the same
primitive block. -/
theorem CaiFuLocalParityFrame.primitiveIndexToBlock_active_eq
    {K : Type} [Field K] {n : ℕ}
    {relations : List (BooleanPortParity n)}
    (frame : CaiFuLocalParityFrame n relations)
    (unary : Fin n → Fin 2 → K)
    (hsurjective : Function.Surjective frame.componentOf)
    (component : {component : frame.Component //
      frame.PrimitiveActive unary component})
    (port : Fin n)
    (hport : frame.componentOf port = component.val) :
    frame.primitiveIndexToBlock unary hsurjective
        (.inl component) =
      Quotient.mk (frame.primitivePortSetoid unary) port := by
  apply frame.primitiveBlock_eq_of_active unary
  · exact (Classical.choose_spec
      (hsurjective component.val)).trans hport.symm
  · rw [Classical.choose_spec (hsurjective component.val)]
    exact component.property

/-- The active-component/inactive-port map is injective. -/
theorem CaiFuLocalParityFrame.primitiveIndexToBlock_injective
    {K : Type} [Field K] {n : ℕ}
    {relations : List (BooleanPortParity n)}
    (frame : CaiFuLocalParityFrame n relations)
    (unary : Fin n → Fin 2 → K)
    (hsurjective : Function.Surjective frame.componentOf) :
    Function.Injective
      (frame.primitiveIndexToBlock unary hsurjective) := by
  classical
  intro first second heq
  cases first with
  | inl first =>
      cases second with
      | inl second =>
          have hrel := Quotient.exact heq
          have hcomponent : first.val = second.val := by
            rcases hrel with hsame | ⟨hcomponent, _⟩
            · calc
                first.val = frame.componentOf
                    (Classical.choose (hsurjective first.val)) :=
                    (Classical.choose_spec
                      (hsurjective first.val)).symm
                _ = frame.componentOf
                    (Classical.choose (hsurjective second.val)) :=
                    congrArg frame.componentOf hsame
                _ = second.val :=
                    Classical.choose_spec (hsurjective second.val)
            · simpa only [Classical.choose_spec
                (hsurjective first.val), Classical.choose_spec
                (hsurjective second.val)] using hcomponent
          congr 1
          exact Subtype.ext hcomponent
      | inr second =>
          have hrel := Quotient.exact heq
          have hactive : frame.PrimitiveActive unary
              (frame.componentOf second.val) := by
            rcases hrel with hsame | ⟨hcomponent, _⟩
            · rw [← hsame, Classical.choose_spec
                (hsurjective first.val)]
              exact first.property
            · rw [← hcomponent, Classical.choose_spec
                (hsurjective first.val)]
              exact first.property
          exact False.elim (second.property hactive)
  | inr first =>
      cases second with
      | inl second =>
          have hrel := Quotient.exact heq
          have hactive : frame.PrimitiveActive unary
              (frame.componentOf first.val) := by
            rcases hrel with hsame | ⟨_, hactive⟩
            · rw [hsame, Classical.choose_spec
                (hsurjective second.val)]
              exact second.property
            · exact hactive
          exact False.elim (first.property hactive)
      | inr second =>
          have hrel := Quotient.exact heq
          have hport : first.val = second.val := by
            rcases hrel with hsame | ⟨_, hactive⟩
            · exact hsame
            · exact False.elim (first.property hactive)
          congr 1
          exact Subtype.ext hport

/-- Every primitive block is either an active component block or
an inactive single-port block. -/
theorem CaiFuLocalParityFrame.primitiveIndexToBlock_surjective
    {K : Type} [Field K] {n : ℕ}
    {relations : List (BooleanPortParity n)}
    (frame : CaiFuLocalParityFrame n relations)
    (unary : Fin n → Fin 2 → K)
    (hsurjective : Function.Surjective frame.componentOf) :
    Function.Surjective
      (frame.primitiveIndexToBlock unary hsurjective) := by
  classical
  intro block
  induction block using Quotient.inductionOn with
  | _ port =>
      by_cases hactive : frame.PrimitiveActive unary
          (frame.componentOf port)
      · refine ⟨.inl ⟨frame.componentOf port, hactive⟩, ?_⟩
        exact frame.primitiveIndexToBlock_active_eq
          unary hsurjective _ port rfl
      · exact ⟨.inr ⟨port, hactive⟩, rfl⟩

/-- Canonical finite equivalence between the two factor families
and the primitive port quotient. -/
noncomputable def CaiFuLocalParityFrame.primitiveIndexEquiv
    {K : Type} [Field K] {n : ℕ}
    {relations : List (BooleanPortParity n)}
    (frame : CaiFuLocalParityFrame n relations)
    (unary : Fin n → Fin 2 → K)
    (hsurjective : Function.Surjective frame.componentOf) :
    ({component : frame.Component //
      frame.PrimitiveActive unary component} ⊕
      {port : Fin n //
        ¬ frame.PrimitiveActive unary
          (frame.componentOf port)}) ≃
      frame.PrimitiveBlock unary :=
  Equiv.ofBijective
    (frame.primitiveIndexToBlock unary hsurjective)
    ⟨frame.primitiveIndexToBlock_injective unary hsurjective,
     frame.primitiveIndexToBlock_surjective unary hsurjective⟩

end SymPlGH.Bridge
