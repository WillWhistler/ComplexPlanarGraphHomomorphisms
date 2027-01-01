module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCommonPartitionTensorIdentity
public import SymPlGH.Problem.BooleanCSPProductTypeComponentFrame

/-!
# Cai–Fu component factors from a parity solution frame

A product-type signature is a scalar, unary factors, and parity
relations. Given a complete parity-component frame for those
relations, this module extracts one genuine local factor per component
and proves its support lies in two antipodal assignments. It is the
factor-extraction half of Cai–Fu's primitive decomposition. Building
the frame from an arbitrary relation list and refining singleton
support components into unary primitive factors remain separate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP
open SymPlGH.GHStatement
open scoped Classical BigOperators

/-- A complete local parity solution frame for one ordered signature.
Every satisfying assignment is described by one Boolean choice per
component and the given parity potential. -/
structure CaiFuLocalParityFrame
    (n : ℕ) (relations : List (BooleanPortParity n)) where
  Component : Type
  [componentFintype : Fintype Component]
  [componentDecidableEq : DecidableEq Component]
  componentOf : Fin n → Component
  potential : Fin n → Bool
  relation_iff : ∀ bits : Fin n → Fin 2,
    (∀ relation ∈ relations, relation.Holds bits) ↔
      ∃ choice : Component → Fin 2,
        ∀ port : Fin n,
          bits port = parityFlipColour (potential port)
            (choice (componentOf port))

attribute [instance] CaiFuLocalParityFrame.componentFintype
  CaiFuLocalParityFrame.componentDecidableEq

/-- The ports of one parity component. -/
abbrev CaiFuLocalParityFrame.Ports
    {n : ℕ} {relations : List (BooleanPortParity n)}
    (frame : CaiFuLocalParityFrame n relations)
    (component : frame.Component) :=
  {port : Fin n // frame.componentOf port = component}

/-- One component factor, evaluated only on assignments to its own
port fiber. The unary factors are retained; the parity condition
allows one free Boolean choice for the entire component. -/
noncomputable def CaiFuLocalParityFrame.factor
    {K : Type} [Field K] {n : ℕ}
    {relations : List (BooleanPortParity n)}
    (frame : CaiFuLocalParityFrame n relations)
    (unary : Fin n → Fin 2 → K)
    (component : frame.Component)
    (localBits : frame.Ports component → Fin 2) : K :=
  (∏ port : frame.Ports component,
    unary port.val (localBits port)) *
    (if ∃ base : Fin 2,
      ∀ port : frame.Ports component,
        localBits port = parityFlipColour
          (frame.potential port.val) base
     then 1 else 0)

/-- Nonzero component-factor values obey one of the two parity
patterns. -/
theorem CaiFuLocalParityFrame.factor_support
    {K : Type} [Field K] {n : ℕ}
    {relations : List (BooleanPortParity n)}
    (frame : CaiFuLocalParityFrame n relations)
    (unary : Fin n → Fin 2 → K)
    (component : frame.Component)
    (localBits : frame.Ports component → Fin 2)
    (hnonzero : frame.factor unary component localBits ≠ 0) :
    ∃ base : Fin 2,
      ∀ port : frame.Ports component,
        localBits port = parityFlipColour
          (frame.potential port.val) base := by
  by_contra hnone
  unfold CaiFuLocalParityFrame.factor at hnonzero
  rw [ite_eq_right hnone] at hnonzero
  simp at hnonzero

/-- Each extracted factor is supported on two explicit antipodal
assignments of its port fiber. -/
theorem CaiFuLocalParityFrame.factor_twoPointSupport
    {K : Type} [Field K] {n : ℕ}
    {relations : List (BooleanPortParity n)}
    (frame : CaiFuLocalParityFrame n relations)
    (unary : Fin n → Fin 2 → K)
    (component : frame.Component)
    (localBits : frame.Ports component → Fin 2)
    (hnonzero : frame.factor unary component localBits ≠ 0) :
    localBits = (fun port => parityFlipColour
        (frame.potential port.val) 0) ∨
      localBits = (fun port => parityFlipColour
        (frame.potential port.val) 1) := by
  obtain ⟨base, hbase⟩ :=
    frame.factor_support unary component localBits hnonzero
  have hstate : base = 0 ∨ base = 1 := by omega
  rcases hstate with hzero | hone
  · left
    funext port
    simpa [hzero] using hbase port
  · right
    funext port
    simpa [hone] using hbase port

/-- Every global parity solution is exactly a choice of one base bit
on each component. This is the bridge between the frame and the
product of local support indicators. -/
theorem CaiFuLocalParityFrame.all_componentSupports_iff
    {n : ℕ} {relations : List (BooleanPortParity n)}
    (frame : CaiFuLocalParityFrame n relations)
    (bits : Fin n → Fin 2) :
    (∀ component : frame.Component,
      ∃ base : Fin 2,
        ∀ port : frame.Ports component,
          bits port.val = parityFlipColour
            (frame.potential port.val) base) ↔
      (∀ relation ∈ relations, relation.Holds bits) := by
  rw [frame.relation_iff bits]
  constructor
  · intro hlocal
    choose choice hchoice using hlocal
    refine ⟨choice, ?_⟩
    intro port
    exact hchoice (frame.componentOf port) ⟨port, rfl⟩
  · rintro ⟨choice, hchoice⟩ component
    refine ⟨choice component, ?_⟩
    intro port
    simpa [port.property] using hchoice port.val

/-- Extraction of a common-partition factorization from the actual
product-type table formula and a supplied local parity frame. Each
factor has its own subtype of ports and two-point support by the
preceding theorem. -/
theorem caiFuProductType_factorThroughFrame
    {K : Type} [Field K]
    (sig : Statement.Signature K 2)
    (scalar : K)
    (unary : Fin sig.arity → Fin 2 → K)
    (relations : List (BooleanPortParity sig.arity))
    (htable : ∀ bits : Fin sig.arity → Fin 2,
      sig.table bits =
        scalar *
          (∏ port : Fin sig.arity, unary port (bits port)) *
          (if ∀ relation ∈ relations,
            relation.Holds bits then 1 else 0))
    (frame : CaiFuLocalParityFrame sig.arity relations)
    (bits : Fin sig.arity → Fin 2) :
    sig.table bits =
      scalar *
        ∏ component : frame.Component,
          frame.factor unary component
            (fun port => bits port.val) := by
  classical
  have hunary :
      (∏ component : frame.Component,
        ∏ port : frame.Ports component,
          unary port.val (bits port.val)) =
      ∏ port : Fin sig.arity, unary port (bits port) := by
    exact Fintype.prod_fiberwise frame.componentOf
      (fun port => unary port (bits port))
  let support (component : frame.Component) : Prop :=
    ∃ base : Fin 2,
      ∀ port : frame.Ports component,
        bits port.val = parityFlipColour
          (frame.potential port.val) base
  have hsupport :
      (∏ component : frame.Component,
        if support component then (1 : K) else 0) =
      (if ∀ relation ∈ relations,
        relation.Holds bits then 1 else 0) := by
    have hiff :
        (∀ component : frame.Component, support component) ↔
        (∀ relation ∈ relations, relation.Holds bits) := by
      exact frame.all_componentSupports_iff bits
    by_cases h : ∀ component : frame.Component, support component
    · rw [ite_eq_left (hiff.mp h)]
      apply Finset.prod_eq_one
      intro component _
      exact ite_eq_left (h component)
    · rw [ite_eq_right (mt hiff.mpr h)]
      obtain ⟨component, hbad⟩ := not_forall.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ component)
        (ite_eq_right hbad)
  rw [htable bits]
  unfold CaiFuLocalParityFrame.factor
  rw [Finset.prod_mul_distrib, hunary, hsupport]
  ring

/-- If the whole product-type table is nonzero, every extracted
component factor is nonzero at the restriction of a witness
assignment. Consequently no component can disappear from the
common-partition product. -/
theorem caiFuProductType_componentsNonzero
    {K : Type} [Field K]
    (sig : Statement.Signature K 2)
    (scalar : K)
    (unary : Fin sig.arity → Fin 2 → K)
    (relations : List (BooleanPortParity sig.arity))
    (htable : ∀ bits : Fin sig.arity → Fin 2,
      sig.table bits =
        scalar *
          (∏ port : Fin sig.arity, unary port (bits port)) *
          (if ∀ relation ∈ relations,
            relation.Holds bits then 1 else 0))
    (frame : CaiFuLocalParityFrame sig.arity relations)
    (hnonzero : ∃ bits : Fin sig.arity → Fin 2,
      sig.table bits ≠ 0)
    (component : frame.Component) :
    ∃ localBits : frame.Ports component → Fin 2,
      frame.factor unary component localBits ≠ 0 := by
  obtain ⟨bits, hbits⟩ := hnonzero
  have hfactor := caiFuProductType_factorThroughFrame
    sig scalar unary relations htable frame bits
  have hprod :
      (∏ component : frame.Component,
        frame.factor unary component
          (fun port => bits port.val)) ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hfactor
    exact hbits hfactor
  exact ⟨fun port => bits port.val,
    Finset.prod_ne_zero_iff.mp hprod component
      (Finset.mem_univ component)⟩

end SymPlGH.Bridge
