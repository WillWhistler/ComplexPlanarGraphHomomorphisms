module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuInactiveComponentUnaryFactors

/-!
# Product assembly for Cai–Fu primitive components

The active parity components remain multi-port primitive factors.
Each inactive component splits into unary factors on its ports. A
finite fiberwise product identity assembles these local statements
into an exact global table factorization.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.CSP
open scoped Classical BigOperators

/-- Finite product algebra behind the primitive split. Inactive
component factors are replaced by products of port factors, while
active component factors remain intact. -/
theorem caiFuComponentProduct_splitActiveInactive
    {K Port Component : Type} [CommMonoid K]
    [Fintype Port] [Fintype Component]
    [DecidableEq Component]
    (componentOf : Port → Component)
    (active : Component → Prop)
    (componentFactor : Component → K)
    (portFactor : Port → K)
    (hinactive : ∀ component,
      ¬ active component →
        componentFactor component =
          ∏ port : {port : Port //
            componentOf port = component},
              portFactor port.val) :
    (∏ component : Component,
      componentFactor component) =
      (∏ component : Component,
        if active component then
          componentFactor component else 1) *
      (∏ port : Port,
        if active (componentOf port) then
          1 else portFactor port) := by
  classical
  have hsplit : ∀ component : Component,
      componentFactor component =
        (if active component then
          componentFactor component else 1) *
        (if active component then
          1 else componentFactor component) := by
    intro component
    by_cases h : active component <;> simp [h]
  have hfiber :
      (∏ component : Component,
        ∏ port : {port : Port //
          componentOf port = component},
          if active component then
            1 else portFactor port.val) =
      ∏ port : Port,
        if active (componentOf port) then
          1 else portFactor port := by
    calc
      (∏ component : Component,
        ∏ port : {port : Port //
          componentOf port = component},
          if active component then
            1 else portFactor port.val) =
        ∏ component : Component,
          ∏ port : {port : Port //
            componentOf port = component},
            if active (componentOf port.val) then
              1 else portFactor port.val := by
              apply Finset.prod_congr rfl
              intro component _
              apply Finset.prod_congr rfl
              intro port _
              simp [port.property]
      _ = _ := Fintype.prod_fiberwise componentOf
        (fun port =>
          if active (componentOf port) then
            1 else portFactor port)
  calc
    (∏ component : Component,
      componentFactor component) =
        ∏ component : Component,
          (if active component then
            componentFactor component else 1) *
          (if active component then
            1 else componentFactor component) := by
          apply Finset.prod_congr rfl
          intro component _
          exact hsplit component
    _ = (∏ component : Component,
          if active component then
            componentFactor component else 1) *
        (∏ component : Component,
          if active component then
            1 else componentFactor component) := by
          rw [Finset.prod_mul_distrib]
    _ = (∏ component : Component,
          if active component then
            componentFactor component else 1) *
        (∏ component : Component,
          ∏ port : {port : Port //
            componentOf port = component},
            if active component then
              1 else portFactor port.val) := by
          congr 1
          apply Finset.prod_congr rfl
          intro component _
          by_cases h : active component
          · simp [h]
          · simp [h, hinactive component h]
    _ = _ := by rw [hfiber]

/-- Choose one global unary table per physical port so that every
inactive component factor equals the product of its port tables.
The choices arise from the exact local scalar allocation theorem. -/
theorem CaiFuLocalParityFrame.exists_inactive_port_factors
    {K : Type} [Field K] {n : ℕ}
    {relations : List (BooleanPortParity n)}
    (frame : CaiFuLocalParityFrame n relations)
    (unary : Fin n → Fin 2 → K)
    (hsurjective : Function.Surjective frame.componentOf) :
    ∃ portFactor : Fin n → Fin 2 → K,
      ∀ (component : frame.Component)
        (_hinactive : ¬ frame.PrimitiveActive unary component)
        (bits : Fin n → Fin 2),
        frame.factor unary component
          (fun port => bits port.val) =
          ∏ port : frame.Ports component,
            portFactor port.val (bits port.val) := by
  classical
  have hexists : ∀ component : frame.Component,
      ∃ (pivot : frame.Ports component)
        (pinned : frame.Ports component → Fin 2),
        ¬ frame.PrimitiveActive unary component →
          ∀ bits : frame.Ports component → Fin 2,
            frame.factor unary component bits =
              ∏ port : frame.Ports component,
                (if port = pivot then
                  frame.factor unary component pinned
                 else (1 : K)) *
                (if bits port = pinned port then
                  (1 : K) else 0) := by
    intro component
    by_cases hactive : frame.PrimitiveActive unary component
    · obtain ⟨port, hport⟩ := hsurjective component
      exact ⟨⟨port, hport⟩, (fun _ => 0),
        fun hinactive => False.elim (hinactive hactive)⟩
    · obtain ⟨pivot, pinned, hfactor⟩ :=
        frame.inactiveFactor_existsUnaryProduct
          unary hsurjective component hactive
      exact ⟨pivot, pinned, fun _ => hfactor⟩
  choose pivot pinned hpinned using hexists
  let portFactor : Fin n → Fin 2 → K :=
    fun port state =>
      (if (⟨port, rfl⟩ : frame.Ports
          (frame.componentOf port)) =
            pivot (frame.componentOf port) then
        frame.factor unary (frame.componentOf port)
          (pinned (frame.componentOf port))
       else 1) *
      (if state =
          pinned (frame.componentOf port) ⟨port, rfl⟩
       then 1 else 0)
  refine ⟨portFactor, ?_⟩
  intro component hinactive bits
  rw [hpinned component hinactive
    (fun port => bits port.val)]
  apply Finset.prod_congr rfl
  intro port _
  rcases port with ⟨physical, hcomponent⟩
  cases hcomponent
  rfl

/-- Every nonzero product-type signature has an exact global product
of active multi-port primitive factors and unary factors on all
inactive ports. This is the value-level assembly of Cai–Fu's
primitive decomposition, with the two index families kept explicit. -/
theorem caiFuProductType_extractActiveAndUnaryProduct
    {K : Type} [Field K]
    (sig : SymPlGH.Statement.Signature K 2)
    (hproduct : SymPlGH.GHStatement.IsBinaryProductType sig)
    (hnonzero : ∃ bits : Fin sig.arity → Fin 2,
      sig.table bits ≠ 0) :
    ∃ (scalar : K)
      (unary : Fin sig.arity → Fin 2 → K)
      (relations : List (BooleanPortParity sig.arity))
      (frame : CaiFuLocalParityFrame sig.arity relations)
      (portFactor : Fin sig.arity → Fin 2 → K),
      Function.Surjective frame.componentOf ∧
      (∀ bits : Fin sig.arity → Fin 2,
        sig.table bits = scalar *
          (∏ component : frame.Component,
            if frame.PrimitiveActive unary component then
              frame.factor unary component
                (fun port => bits port.val)
            else 1) *
          (∏ port : Fin sig.arity,
            if frame.PrimitiveActive unary
                (frame.componentOf port) then
              1 else portFactor port (bits port))) ∧
      (∀ port : Fin sig.arity,
        ¬ frame.PrimitiveActive unary
            (frame.componentOf port) →
          ∃ state : Fin 2,
            portFactor port state ≠ 0) := by
  classical
  obtain ⟨scalar, unary, relations, frame,
    hsurjective, hfactor, _, _⟩ :=
    caiFuProductType_extractComponentFactors
      sig hproduct hnonzero
  obtain ⟨portFactor, hinactive⟩ :=
    frame.exists_inactive_port_factors unary hsurjective
  refine ⟨scalar, unary, relations, frame,
    portFactor, hsurjective, ?_, ?_⟩
  · intro bits
    rw [hfactor bits]
    rw [caiFuComponentProduct_splitActiveInactive
      frame.componentOf
      (frame.PrimitiveActive unary)
      (fun component => frame.factor unary component
        (fun port => bits port.val))
      (fun port => portFactor port (bits port))
      (fun component h => hinactive component h bits)]
    ring
  · intro port hportInactive
    obtain ⟨reference, hreference⟩ := hnonzero
    have hcomponents :
        (∏ component : frame.Component,
          frame.factor unary component
            (fun current => reference current.val)) ≠ 0 := by
      intro hzero
      have hvalue := hfactor reference
      rw [hzero, mul_zero] at hvalue
      exact hreference hvalue
    have hcomponent :
        frame.factor unary (frame.componentOf port)
          (fun current => reference current.val) ≠ 0 :=
      (Finset.prod_ne_zero_iff.mp hcomponents)
        (frame.componentOf port)
        (Finset.mem_univ _)
    rw [hinactive (frame.componentOf port)
      hportInactive reference] at hcomponent
    have hportValue :=
      (Finset.prod_ne_zero_iff.mp hcomponent)
        (⟨port, rfl⟩ : frame.Ports
          (frame.componentOf port))
        (Finset.mem_univ _)
    exact ⟨reference port, hportValue⟩

end SymPlGH.Bridge
