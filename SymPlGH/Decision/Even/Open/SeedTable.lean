module

public import SymPlGH.Decision.Even.Sound
public import SymPlGH.Problem.TwoSorted.TwoSortedEdgeGaugeValue

/-!
# The table of a neutral gadget as a colour sum

See Section 42. The table of a gadget with two left ports, read at
the colours `a, b` of its ports, is the sum over the colourings `x` of its vertices of the indicators of the ports
times the weights of the vertices (the products of the fields of their marks) and the block at every edge
(`gadget_tensor_eq_colourSum`). A vertex whose weight vanishes at every colour makes the table zero
(`gadget_tensor_eq_zero`). In a connected gadget every vertex meets an edge (`gadget_degree_pos`): an isolated vertex
reaches only itself, so it would be both ports.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.TwoSorted SymPlGH.Algorithm.Pfaffian
open scoped BigOperators

/-- An isolated element reaches only itself. -/
theorem eqvGen_isolated {α ι : Type*} {src dst : ι → α} {v : α} (h : ∀ e, src e ≠ v ∧ dst e ≠ v) {w : α}
    (hw : Relation.EqvGen (EndpointStep src dst) v w) : w = v := by
  have key : ∀ x y, Relation.EqvGen (EndpointStep src dst) x y → (x = v ↔ y = v) := by
    intro x y hxy
    induction hxy with
    | rel x y hr =>
        obtain ⟨e, rfl, rfl⟩ := hr
        exact ⟨fun hx => absurd hx (h e).1, fun hy => absurd hy (h e).2⟩
    | refl => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (key v w hw).1 rfl

variable {n : ℕ} {Pr : Presentation n n} {R : ResiduePalette Pr} {period : ℕ}

/-- **The weight of a vertex of a gadget** at a colour: the product of the fields of its marks. -/
def gadgetWeight (G : CyclicBoundaryGadget R period (fun _ : Fin 2 => false)) :
    ShoreVertices G.graph.val → Fin n → Pr.field.K
  | .inl v, u => ((G.left v).map fun e => Pr.leftFields.get e.1 u).prod
  | .inr v, u => ((G.right v).map fun e => Pr.rightFields.get e.1 u).prod

/-- The end of an edge on the shore `L`. -/
def gadgetL (G : CyclicBoundaryGadget R period (fun _ : Fin 2 => false)) (e : Fin G.graph.val.edges.length) :
    ShoreVertices G.graph.val :=
  Sum.inl ⟨(G.graph.val.edges.get e).1, (Classical.choose G.graph.property e).1⟩

/-- The end of an edge on the shore `R`. -/
def gadgetR (G : CyclicBoundaryGadget R period (fun _ : Fin 2 => false)) (e : Fin G.graph.val.edges.length) :
    ShoreVertices G.graph.val :=
  Sum.inr ⟨(G.graph.val.edges.get e).2, (Classical.choose G.graph.property e).2⟩

/-- **The ports of a gadget of the shore word `L L` are distinct vertices of `L`.** -/
theorem gadget_ports_left (G : CyclicBoundaryGadget R period (fun _ : Fin 2 => false)) :
    ∃ p₀ p₁, G.ports 0 = Sum.inl p₀ ∧ G.ports 1 = Sum.inl p₁ ∧ p₀ ≠ p₁ := by
  have hl : ∀ i, ∃ p, G.ports i = Sum.inl p := by
    intro i
    have h := G.typed i
    rcases h' : G.ports i with p | p
    · exact ⟨p, rfl⟩
    · rw [h'] at h
      exact absurd h (by simp [shoreSide])
  obtain ⟨p₀, h₀⟩ := hl 0
  obtain ⟨p₁, h₁⟩ := hl 1
  refine ⟨p₀, p₁, h₀, h₁, fun h => ?_⟩
  have := G.ports.injective (h₀.trans (h ▸ h₁.symm))
  exact absurd this (by decide)

/-- **The table of a gadget with two left ports as a colour sum** (for Theorem 42.1): the indicators of the colours
of the ports, the weights of the vertices and the block at every edge. -/
theorem gadget_tensor_eq_colourSum (G : CyclicBoundaryGadget R period (fun _ : Fin 2 => false))
    (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period) (a b : Fin n) :
    (G.toLocal leftDivides rightDivides).tensor ![Sum.inl a, Sum.inl b] =
      ∑ x : ShoreVertices G.graph.val → Fin n,
        (if x (G.ports 0) = a then (1 : Pr.field.K) else 0) * (if x (G.ports 1) = b then 1 else 0) *
          (∏ v, gadgetWeight G v (x v)) * ∏ e, Pr.block (x (gadgetL G e)) (x (gadgetR G e)) := by
  classical
  obtain ⟨p₀, p₁, h₀, h₁, hne⟩ := gadget_ports_left G
  have hcol : (![Sum.inl a, Sum.inl b] : Fin 2 → Fin n ⊕ Fin n) = fun i => Sum.inl (![a, b] i) := by
    funext i
    fin_cases i <;> rfl
  let pins : Fin G.graph.val.leftVertices → Option (Fin n) := fun v =>
    if v = p₀ then some a else if v = p₁ then some b else none
  have pin_at : ∀ i (v : Fin G.graph.val.leftVertices), G.ports i = Sum.inl v → pins v = some (![a, b] i) := by
    intro i v hv
    fin_cases i
    · have : v = p₀ := Sum.inl_injective (hv.symm.trans h₀)
      simp [pins, this]
    · have : v = p₁ := Sum.inl_injective (hv.symm.trans h₁)
      simp [pins, this, hne.symm]
  have pin_off : ∀ v : Fin G.graph.val.leftVertices, Sum.inl v ∉ Set.range G.ports → pins v = none := by
    intro v hv
    have n₀ : v ≠ p₀ := fun h => hv ⟨0, h₀.trans (congrArg Sum.inl h.symm)⟩
    have n₁ : v ≠ p₁ := fun h => hv ⟨1, h₁.trans (congrArg Sum.inl h.symm)⟩
    simp [pins, n₀, n₁]
  rw [hcol, ResidueBoundaryGadget.tensor_inl_eq_of_leftPins _ ![a, b] pins pin_at pin_off]
  show weightedEdgeTableValue G.graph.val (Classical.choose G.graph.property) (fun _ => Pr.block)
      (fun v => pinnedMarkWeight Pr.leftFields.get ((G.left v).map Prod.fst) (pins v))
      (fun v => pinnedMarkWeight Pr.rightFields.get ((G.right v).map Prod.fst) none) = _
  unfold weightedEdgeTableValue
  rw [← (Equiv.sumArrowEquivProdArrow (Fin G.graph.val.leftVertices) (Fin G.graph.val.rightVertices)
    (Fin n)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun lc _ => Finset.sum_congr rfl fun rc _ => ?_
  -- the pinned weights of the left vertices
  have hL : ∀ v u, pinnedMarkWeight Pr.leftFields.get ((G.left v).map Prod.fst) (pins v) u =
      (if v = p₀ then (if u = a then (1 : Pr.field.K) else 0) else 1) *
        (if v = p₁ then (if u = b then (1 : Pr.field.K) else 0) else 1) * gadgetWeight G (Sum.inl v) u := by
    intro v u
    by_cases e₀ : v = p₀
    · by_cases hu : u = a <;>
        simp [pinnedMarkWeight, pins, e₀, hne, hu, gadgetWeight, List.map_map, Function.comp_def]
    · by_cases e₁ : v = p₁
      · by_cases hu : u = b <;>
          simp [pinnedMarkWeight, pins, e₁, hne.symm, hu, gadgetWeight, List.map_map, Function.comp_def]
      · simp [pinnedMarkWeight, pins, e₀, e₁, gadgetWeight, List.map_map, Function.comp_def]
  have hR : ∀ v u, pinnedMarkWeight Pr.rightFields.get ((G.right v).map Prod.fst) none u =
      gadgetWeight G (Sum.inr v) u := by
    intro v u
    simp [pinnedMarkWeight, gadgetWeight, List.map_map, Function.comp_def]
  simp only [hL, hR, Finset.prod_mul_distrib, Fintype.prod_sum_type, Finset.prod_ite_eq', Finset.mem_univ,
    ↓reduceIte, h₀, h₁, Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.sumArrowEquivProdArrow_symm_apply_inr,
    gadgetL, gadgetR]
  ring

/-- **The table read through a ring map**: the colour sum of the images of the weights and of the blocks. -/
theorem gadget_tensor_map_eq {S : Type*} [CommSemiring S] (φ : Pr.field.K →+* S)
    (G : CyclicBoundaryGadget R period (fun _ : Fin 2 => false))
    (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period) (a b : Fin n) :
    φ ((G.toLocal leftDivides rightDivides).tensor ![Sum.inl a, Sum.inl b]) =
      ∑ x : ShoreVertices G.graph.val → Fin n,
        (if x (G.ports 0) = a then (1 : S) else 0) * (if x (G.ports 1) = b then 1 else 0) *
          (∏ v, φ (gadgetWeight G v (x v))) * ∏ e, φ (Pr.block (x (gadgetL G e)) (x (gadgetR G e))) := by
  rw [gadget_tensor_eq_colourSum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [map_mul, map_prod, apply_ite φ, map_one, map_zero]

/-- **A vertex of zero weight makes the table zero.** -/
theorem gadget_tensor_eq_zero (G : CyclicBoundaryGadget R period (fun _ : Fin 2 => false))
    (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period) {v : ShoreVertices G.graph.val}
    (hv : ∀ u, gadgetWeight G v u = 0) (a b : Fin n) :
    (G.toLocal leftDivides rightDivides).tensor ![Sum.inl a, Sum.inl b] = 0 := by
  rw [gadget_tensor_eq_colourSum]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ v) (hv (x v))]
  simp

/-- **Every vertex of a connected gadget meets an edge** (Theorem 42.1: connected gadgets with an edge and two distinct
marks): an isolated vertex reaches only itself, so it would be both ports. -/
theorem gadget_degree_pos (G : CyclicBoundaryGadget R period (fun _ : Fin 2 => false))
    (hc : CyclicBoundaryGadget.Connected R period G) :
    (∀ v, 0 < G.graph.val.leftDegree v) ∧ ∀ v, 0 < G.graph.val.rightDegree v := by
  have key : ∀ u : ShoreVertices G.graph.val,
      (∀ e, (G.graph.val.toGraph (Classical.choose G.graph.property)).src e ≠ u ∧
        (G.graph.val.toGraph (Classical.choose G.graph.property)).dst e ≠ u) → False := by
    intro u hu
    obtain ⟨t, ⟨i, rfl⟩, ht⟩ := hc.1 u
    have h1 := eqvGen_isolated hu ht
    subst h1
    have h2 := hc.2
    fin_cases i
    · have := eqvGen_isolated hu h2
      exact absurd (G.ports.injective this) (by decide)
    · have := eqvGen_isolated hu (Relation.EqvGen.symm _ _ h2)
      exact absurd (G.ports.injective this) (by decide)
  refine ⟨fun v => ?_, fun v => ?_⟩
  · refine Nat.pos_of_ne_zero fun h0 => key (Sum.inl v) fun e => ⟨fun he => ?_, fun he => Sum.inr_ne_inl he⟩
    have hv : (G.graph.val.edges.get e).1 = v.val := congrArg Fin.val (Sum.inl_injective he)
    have hpos : 0 < G.graph.val.leftDegree v :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    omega
  · refine Nat.pos_of_ne_zero fun h0 => key (Sum.inr v) fun e => ⟨fun he => Sum.inl_ne_inr he, fun he => ?_⟩
    have hv : (G.graph.val.edges.get e).2 = v.val := congrArg Fin.val (Sum.inr_injective he)
    have hpos : 0 < G.graph.val.rightDegree v :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    omega

end SymPlGH.Decision.Even.Open
