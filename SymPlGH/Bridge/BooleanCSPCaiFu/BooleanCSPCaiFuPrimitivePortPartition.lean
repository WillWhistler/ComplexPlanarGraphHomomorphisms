module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuComponentPrimitiveClassification

/-!
# Cai–Fu primitive port partition

The parity-component decomposition has one factor per connected
parity component. If both antipodal factor values are nonzero, that
factor is primitive and its ports form one primitive block. If an
entry vanishes, the factor splits into unary pins and each port is a
singleton primitive block. This file constructs the resulting port
equivalence relation and proves these two block behaviours.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.CSP
open scoped Classical

/-- A component is active when its factor is nonzero at both
antipodal assignments. Exactly these components remain one block in
the primitive partition. -/
def CaiFuLocalParityFrame.PrimitiveActive
    {K : Type} [Field K] {n : ℕ}
    {relations : List (BooleanPortParity n)}
    (frame : CaiFuLocalParityFrame n relations)
    (unary : Fin n → Fin 2 → K)
    (component : frame.Component) : Prop :=
  frame.factor unary component
      (fun port => parityFlipColour
        (frame.potential port.val) 0) ≠ 0 ∧
    frame.factor unary component
      (fun port => parityFlipColour
        (frame.potential port.val) 1) ≠ 0

/-- Two ports belong to the same primitive block when they are the
same port, or belong to the same active parity component. -/
noncomputable def CaiFuLocalParityFrame.primitivePortSetoid
    {K : Type} [Field K] {n : ℕ}
    {relations : List (BooleanPortParity n)}
    (frame : CaiFuLocalParityFrame n relations)
    (unary : Fin n → Fin 2 → K) : Setoid (Fin n) where
  r := fun first second =>
    first = second ∨
      (frame.componentOf first = frame.componentOf second ∧
        frame.PrimitiveActive unary
          (frame.componentOf first))
  iseqv := ⟨
    by intro port; exact Or.inl rfl,
    by
      intro first second h
      rcases h with hsame | ⟨hcomponent, hactive⟩
      · exact Or.inl hsame.symm
      · exact Or.inr ⟨hcomponent.symm,
          hcomponent ▸ hactive⟩,
    by
      intro first middle last hfirst hsecond
      rcases hfirst with hsame | ⟨hfirstComp, hfirstActive⟩
      · subst middle
        exact hsecond
      rcases hsecond with hsame | ⟨hsecondComp, hsecondActive⟩
      · subst last
        exact Or.inr ⟨hfirstComp, hfirstActive⟩
      · exact Or.inr ⟨hfirstComp.trans hsecondComp,
          hfirstActive⟩⟩

/-- The finite set of primitive port blocks. -/
abbrev CaiFuLocalParityFrame.PrimitiveBlock
    {K : Type} [Field K] {n : ℕ}
    {relations : List (BooleanPortParity n)}
    (frame : CaiFuLocalParityFrame n relations)
    (unary : Fin n → Fin 2 → K) :=
  Quotient (frame.primitivePortSetoid unary)

/-- `frame.PrimitiveBlock unary` is finite. -/
noncomputable instance CaiFuLocalParityFrame.primitiveBlockFintype
    {K : Type} [Field K] {n : ℕ}
    {relations : List (BooleanPortParity n)}
    (frame : CaiFuLocalParityFrame n relations)
    (unary : Fin n → Fin 2 → K) :
    Fintype (frame.PrimitiveBlock unary) := by
  classical
  exact Quotient.fintype (frame.primitivePortSetoid unary)

/-- Active components remain intact as primitive blocks. -/
theorem CaiFuLocalParityFrame.primitiveBlock_eq_of_active
    {K : Type} [Field K] {n : ℕ}
    {relations : List (BooleanPortParity n)}
    (frame : CaiFuLocalParityFrame n relations)
    (unary : Fin n → Fin 2 → K)
    (first second : Fin n)
    (hcomponent : frame.componentOf first =
      frame.componentOf second)
    (hactive : frame.PrimitiveActive unary
      (frame.componentOf first)) :
    (Quotient.mk (frame.primitivePortSetoid unary) first) =
      Quotient.mk (frame.primitivePortSetoid unary) second := by
  apply Quotient.sound
  exact Or.inr ⟨hcomponent, hactive⟩

/-- Inactive components split completely: equality of primitive
blocks then forces equality of the original physical ports. -/
theorem CaiFuLocalParityFrame.port_eq_of_primitiveBlock_eq_inactive
    {K : Type} [Field K] {n : ℕ}
    {relations : List (BooleanPortParity n)}
    (frame : CaiFuLocalParityFrame n relations)
    (unary : Fin n → Fin 2 → K)
    (first second : Fin n)
    (hinactive : ¬ frame.PrimitiveActive unary
      (frame.componentOf first))
    (hblock :
      (Quotient.mk (frame.primitivePortSetoid unary) first) =
        Quotient.mk (frame.primitivePortSetoid unary) second) :
    first = second := by
  have hrelated := Quotient.exact hblock
  rcases hrelated with hsame | ⟨_, hactive⟩
  · exact hsame
  · exact False.elim (hinactive hactive)

end SymPlGH.Bridge
