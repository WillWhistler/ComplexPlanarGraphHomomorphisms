module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchingComponentSwitch
public import SymPlGH.Problem.Binary.BinaryMatchgateIdentities

/-!
# Partners of the differing boundary ports

The overlay pairs exactly the ports appearing in the ordered matchgate
identity. Switching its component moves the toggled index to its
partner, with the same two original Boolean words.
-/

@[expose] public section

namespace SymPlGH.Bridge.OrderedOpenWeightedGraph

open SymPlGH.GHStatement
open scoped Classical

noncomputable section

variable {K : Type*} {n m e : ℕ} (graph : OrderedOpenWeightedGraph K n m e)

def matchingDifferencePorts (left right : Fin n → Fin 2) : Finset (Fin n) :=
  Finset.univ.filter fun port => left port ≠ right port

@[simp] theorem mem_matchingDifferencePorts (left right : Fin n → Fin 2) (port : Fin n) :
    port ∈ matchingDifferencePorts left right ↔ left port ≠ right port := by
  simp [matchingDifferencePorts]

theorem matchingDifferencePorts_toggle (left right : Fin n → Fin 2) (port : Fin n) :
    matchingDifferencePorts (binaryToggleAt left port) (binaryToggleAt right port) =
      matchingDifferencePorts left right := by
  ext candidate
  simp only [mem_matchingDifferencePorts]
  by_cases same : candidate = port
  · subst candidate
    rw [binaryToggleAt_apply_self, binaryToggleAt_apply_self]
    exact (show ∀ a b : Fin 2, (if a = 0 then (1 : Fin 2) else 0) ≠
      (if b = 0 then 1 else 0) ↔ a ≠ b by decide)
      (left port) (right port)
  · rw [binaryToggleAt_apply_ne left port candidate same, binaryToggleAt_apply_ne right port candidate same]

theorem mem_matchingDifferencePorts_toggle_iff (left right : Fin n → Fin 2) (toggle candidate : Fin n) :
    candidate ∈ matchingDifferencePorts (binaryToggleAt left toggle) (binaryToggleAt right toggle) ↔
      left candidate ≠ right candidate := by
  rw [matchingDifferencePorts_toggle, mem_matchingDifferencePorts]

variable {first second : Finset (Fin e)} {left right : Fin n → Fin 2}

/-- The other degree-one endpoint of the component at a differing port. -/
def matchingOverlayPartner
    (perfectFirst : graph.IsPerfectMatching left first)
    (perfectSecond : graph.IsPerfectMatching right second)
    (port : ↥(matchingDifferencePorts left right)) : ↥(matchingDifferencePorts left right) :=
  let existsPartner := graph.matchingOverlay_existsUnique_otherPort left right first second
    perfectFirst perfectSecond port.val ((mem_matchingDifferencePorts _ _ _).mp port.property)
  ⟨existsPartner.choose, (mem_matchingDifferencePorts _ _ _).mpr existsPartner.choose_spec.1.2.1⟩

theorem matchingOverlayPartner_ne
    (perfectFirst : graph.IsPerfectMatching left first)
    (perfectSecond : graph.IsPerfectMatching right second)
    (port : ↥(matchingDifferencePorts left right)) :
    (graph.matchingOverlayPartner perfectFirst perfectSecond port).val ≠ port.val :=
  (graph.matchingOverlay_existsUnique_otherPort left right first second perfectFirst perfectSecond
    port.val ((mem_matchingDifferencePorts _ _ _).mp port.property)).choose_spec.1.1

theorem matchingOverlayPartner_reachable
    (perfectFirst : graph.IsPerfectMatching left first)
    (perfectSecond : graph.IsPerfectMatching right second)
    (port : ↥(matchingDifferencePorts left right)) :
    (graph.matchingOverlayGraph first second).Reachable (Sum.inl port.val)
      (Sum.inl (graph.matchingOverlayPartner perfectFirst perfectSecond port).val) :=
  (graph.matchingOverlay_existsUnique_otherPort left right first second perfectFirst perfectSecond
    port.val ((mem_matchingDifferencePorts _ _ _).mp port.property)).choose_spec.1.2.2

theorem matchingOverlayPartner_eq_of_reachable
    (perfectFirst : graph.IsPerfectMatching left first)
    (perfectSecond : graph.IsPerfectMatching right second)
    (port other : ↥(matchingDifferencePorts left right)) (different : other.val ≠ port.val)
    (reachable : (graph.matchingOverlayGraph first second).Reachable (Sum.inl port.val) (Sum.inl other.val)) :
    graph.matchingOverlayPartner perfectFirst perfectSecond port = other := by
  have unique := (graph.matchingOverlay_existsUnique_otherPort left right first second
    perfectFirst perfectSecond port.val ((mem_matchingDifferencePorts _ _ _).mp port.property)).choose_spec.2
  exact Subtype.ext (unique other.val ⟨different, (mem_matchingDifferencePorts _ _ _).mp other.property,
    reachable⟩).symm

theorem matchingOverlayPartner_involutive
    (perfectFirst : graph.IsPerfectMatching left first)
    (perfectSecond : graph.IsPerfectMatching right second) :
    Function.Involutive (graph.matchingOverlayPartner perfectFirst perfectSecond) := by
  intro port
  exact graph.matchingOverlayPartner_eq_of_reachable perfectFirst perfectSecond _ port
    (graph.matchingOverlayPartner_ne perfectFirst perfectSecond port).symm
    (graph.matchingOverlayPartner_reachable perfectFirst perfectSecond port).symm

/-- The vertices reached from one port by edges in the two matchings. -/
def matchingOverlayPortComponent (first second : Finset (Fin e)) (port : Fin n) : Set (Fin n ⊕ Fin m) :=
  {vertex | (graph.matchingOverlayGraph first second).Reachable (Sum.inl port) vertex}

theorem matchingOverlayPortComponent_eq_support
    (first second : Finset (Fin e)) (port : Fin n) :
    graph.matchingOverlayPortComponent first second port =
      ((graph.matchingOverlayGraph first second).connectedComponentMk (Sum.inl port)).supp := by
  ext vertex
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
  exact ⟨SimpleGraph.Reachable.symm, SimpleGraph.Reachable.symm⟩

theorem matchingOverlayPortComponent_mem_iff
    (perfectFirst : graph.IsPerfectMatching left first)
    (perfectSecond : graph.IsPerfectMatching right second)
    (port other : ↥(matchingDifferencePorts left right)) :
    Sum.inl other.val ∈ graph.matchingOverlayPortComponent first second port.val ↔
      other.val = port.val ∨ other.val = (graph.matchingOverlayPartner perfectFirst perfectSecond port).val := by
  constructor
  · intro member
    by_cases same : other.val = port.val
    · exact Or.inl same
    · exact Or.inr (congrArg Subtype.val (graph.matchingOverlayPartner_eq_of_reachable
        perfectFirst perfectSecond port other same member)).symm
  · rintro (h | h)
    · change (graph.matchingOverlayGraph first second).Reachable (Sum.inl port.val) (Sum.inl other.val)
      rw [h]
    · change (graph.matchingOverlayGraph first second).Reachable (Sum.inl port.val) (Sum.inl other.val)
      rw [h]
      exact graph.matchingOverlayPartner_reachable perfectFirst perfectSecond port

private theorem switchToggle_active
    (input other : Fin n → Fin 2) (original partner : Fin n)
    (distinct : original ≠ partner)
    (leftDifferent : input original ≠ other original)
    (rightDifferent : input partner ≠ other partner)
    (component : Set (Fin n ⊕ Fin m))
    (containsFirst : Sum.inl original ∈ component)
    (containsSecond : Sum.inl partner ∈ component)
    (onlyEndpoints : ∀ port : Fin n, Sum.inl port ∈ component → input port ≠ other port →
        port = original ∨ port = partner) (vertex : Fin n ⊕ Fin m) :
    graph.active (binaryToggleAt input partner) vertex ↔
      if vertex ∈ component then graph.active (binaryToggleAt other original) vertex
      else graph.active (binaryToggleAt input original) vertex := by
  cases vertex with
  | inr internal =>
      by_cases h : Sum.inr internal ∈ component <;> simp [active, h]
  | inl port =>
      have hbit : ∀ a b : Fin 2, a ≠ b → (if a = 0 then 1 else 0) = b := by decide
      by_cases sameFirst : port = original
      · subst port
        rw [ite_eq_left containsFirst]
        change binaryToggleAt input partner original = 0 ↔ binaryToggleAt other original original = 0
        rw [binaryToggleAt_apply_ne _ _ _ distinct, binaryToggleAt_apply_self, hbit _ _ leftDifferent.symm]
      · by_cases sameSecond : port = partner
        · subst port
          rw [ite_eq_left containsSecond]
          change binaryToggleAt input partner partner = 0 ↔ binaryToggleAt other original partner = 0
          rw [binaryToggleAt_apply_self, binaryToggleAt_apply_ne _ _ _ sameFirst, hbit _ _ rightDifferent]
        · by_cases inside : Sum.inl port ∈ component
          · have same : input port = other port := by
              by_contra different
              exact (onlyEndpoints port inside different).elim sameFirst sameSecond
            rw [ite_eq_left inside]
            change binaryToggleAt input partner port = 0 ↔ binaryToggleAt other original port = 0
            rw [binaryToggleAt_apply_ne _ _ _ sameSecond, binaryToggleAt_apply_ne _ _ _ sameFirst, same]
          · rw [ite_eq_right inside]
            change binaryToggleAt input partner port = 0 ↔ binaryToggleAt input original port = 0
            rw [binaryToggleAt_apply_ne _ _ _ sameSecond, binaryToggleAt_apply_ne _ _ _ sameFirst]

/-- Swapping the component at the first toggled port supplies the two
matching selections at its partner in the same ordered identity. -/
theorem switchMatchingComponent_atPartner
    (left right : Fin n → Fin 2) (first second : Finset (Fin e))
    (port : Fin n) (different : left port ≠ right port)
    (perfectFirst : graph.IsPerfectMatching (binaryToggleAt left port) first)
    (perfectSecond : graph.IsPerfectMatching (binaryToggleAt right port) second) :
    let ports := matchingDifferencePorts (binaryToggleAt left port) (binaryToggleAt right port)
    let root : ↥ports := ⟨port, (mem_matchingDifferencePorts_toggle_iff left right port port).mpr different⟩
    let partner := (graph.matchingOverlayPartner perfectFirst perfectSecond root).val
    let component := graph.matchingOverlayPortComponent first second port
    graph.IsPerfectMatching (binaryToggleAt left partner) (graph.switchMatchingComponent component first second) ∧
      graph.IsPerfectMatching (binaryToggleAt right partner) (graph.switchMatchingComponent component second first) := by
  dsimp only
  let ports := matchingDifferencePorts (binaryToggleAt left port) (binaryToggleAt right port)
  let root : ↥ports := ⟨port, (mem_matchingDifferencePorts_toggle_iff left right port port).mpr different⟩
  let paired := graph.matchingOverlayPartner perfectFirst perfectSecond root
  let component := graph.matchingOverlayPortComponent first second port
  change graph.IsPerfectMatching (binaryToggleAt left paired.val)
    (graph.switchMatchingComponent component first second) ∧
      graph.IsPerfectMatching (binaryToggleAt right paired.val) (graph.switchMatchingComponent component second first)
  have near : Sum.inl port ∈ component := SimpleGraph.Reachable.rfl
  have far : Sum.inl paired.val ∈ component :=
    graph.matchingOverlayPartner_reachable perfectFirst perfectSecond root
  have distinct : port ≠ paired.val := (graph.matchingOverlayPartner_ne perfectFirst perfectSecond root).symm
  have partnerDifferent : left paired.val ≠ right paired.val :=
    (mem_matchingDifferencePorts_toggle_iff left right port paired.val).mp paired.property
  have only (candidate : Fin n) (inside : Sum.inl candidate ∈ component)
      (diff : left candidate ≠ right candidate) : candidate = port ∨ candidate = paired.val := by
    let p : ↥ports := ⟨candidate, (mem_matchingDifferencePorts_toggle_iff left right port candidate).mpr diff⟩
    exact (graph.matchingOverlayPortComponent_mem_iff perfectFirst perfectSecond root p).mp inside
  have closed (row : Fin e) (picked : row ∈ first ∪ second) :
      graph.source row ∈ component ↔ graph.target row ∈ component := by
    unfold component
    rw [graph.matchingOverlayPortComponent_eq_support]
    exact graph.matchingOverlayComponent_endpoint_mem_iff first second _ row picked
  exact ⟨graph.switchMatchingComponent_isPerfectMatching _ _ _ first second perfectFirst perfectSecond component closed
    (graph.switchToggle_active left right port paired.val distinct different partnerDifferent component near far only),
    graph.switchMatchingComponent_isPerfectMatching _ _ _ second first perfectSecond perfectFirst component
      (fun row picked => closed row (by simpa only [Finset.union_comm] using picked))
      (graph.switchToggle_active right left port paired.val distinct different.symm partnerDifferent.symm
        component near far (fun candidate inside diff => only candidate inside diff.symm))⟩

end

end SymPlGH.Bridge.OrderedOpenWeightedGraph
