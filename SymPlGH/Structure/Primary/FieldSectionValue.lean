module

public import SymPlGH.Structure.Primary.FieldSection

@[expose] public section

attribute [local simp] Function.swap

/-!
# The value of a binary section gadget

See Lemma 10.4. The tensor of a binary section gadget at row colours of its
ports is a sum over colourings of the private vertices of the graph with the ports listed first
(`tensor_eq_portValue`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Structure.Primary

open SymPlGH SymPlGH.TwoSorted PlanarHom PlanarHom.MultiGraph SymPlGH.FiniteType
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Classical BigOperators

/-- Pinning the colours of the listed ports collapses a sum over all colourings to a sum over
the colourings of the other vertices. -/
theorem sum_pinned {K V C : Type} [CommSemiring K] [Fintype V] [Fintype C] [DecidableEq C] {k : ℕ}
    (x : Fin k → C) (F : (Fin k ⊕ V → C) → K) :
    (∑ μ : Fin k ⊕ V → C, (∏ i, if μ (.inl i) = x i then (1 : K) else 0) * F μ) =
      ∑ κ : V → C, F (Sum.elim x κ) := by
  rw [← (Equiv.sumArrowEquivProdArrow (Fin k) V C).symm.sum_comp, Fintype.sum_prod_type]
  have e (α : Fin k → C) (κ : V → C) : (Equiv.sumArrowEquivProdArrow (Fin k) V C).symm (α, κ) = Sum.elim α κ := by
    funext u
    cases u <;> rfl
  simp only [e, Sum.elim_inl]
  have ind (α : Fin k → C) : (∏ i, if α i = x i then (1 : K) else 0) = if α = x then 1 else 0 := by
    by_cases h : α = x
    · subst h
      simp
    · rw [ite_eq_right h]
      obtain ⟨i, hi⟩ : ∃ i, α i ≠ x i := by
        by_contra all
        push Not at all
        exact h (funext all)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ite_eq_right hi])
  simp only [ind, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

section Live

variable {k : ℕ} {V E C K : Type} [Fintype V] [Fintype E] [Fintype C] [CommSemiring K]
  (G : MultiGraph (Fin k ⊕ V) E) (wt : V → C → K) (A : C → C → K)

/-- A weighted value of a graph with listed ports: weights at the private vertices, one
matrix on the edges. -/
def weightedPortValue (x : Fin k → C) : K :=
  ∑ κ : V → C, (∏ v, wt v (κ v)) * ∏ e, A (Sum.elim x κ (G.src e)) (Sum.elim x κ (G.dst e))

/-- **Deletion of closed components with vertex weights**: the value changes by one factor,
the value of the closed components, which may be zero. -/
theorem weightedPortValue_live :
    ∃ s : K, ∀ x : Fin k → C, weightedPortValue G wt A x =
      s * ∑ c : LiveVertex G → C, (∏ v, wt v.val (c v)) *
        ∏ e : LiveEdge G, A (Sum.elim x c ((liveGraph G).src e)) (Sum.elim x c ((liveGraph G).dst e)) := by
  let p : V → Prop := fun v => Reach G (.inr v)
  let comb : (LiveVertex G → C) → ({v // ¬ p v} → C) → V → C := fun c1 c2 =>
    (Equiv.piEquivPiSubtypeProd p (fun _ => C)).symm (c1, c2)
  have comb_live (c1 c2) (v : V) (hv : p v) : comb c1 c2 v = c1 ⟨v, hv⟩ := by
    simp [comb, Equiv.piEquivPiSubtypeProd, hv]
  have comb_dead (c1 c2) (v : V) (hv : ¬ p v) : comb c1 c2 v = c2 ⟨v, hv⟩ := by
    simp [comb, Equiv.piEquivPiSubtypeProd, hv]
  -- the factor of the closed components
  let P2 : (Fin k → C) → (LiveVertex G → C) → ({v // ¬ p v} → C) → K := fun x c1 c2 =>
    (∏ v : {v // ¬ p v}, wt v.1 (c2 v)) *
    ∏ e : {e // ¬ Reach G (G.src e)}, A (Sum.elim x (comb c1 c2) (G.src e.1))
      (Sum.elim x (comb c1 c2) (G.dst e.1))
  have P2_const : ∀ x x' c1 c1' c2, P2 x c1 c2 = P2 x' c1' c2 := by
    intro x x' c1 c1' c2
    simp only [P2]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine Finset.prod_congr rfl fun e _ => ?_
    have hd : ¬ Reach G (G.dst e.1) := fun h =>
      e.2 (h.of_eqvGen (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e.1, rfl, rfl⟩)))
    have key : ∀ u, ¬ Reach G u → Sum.elim x (comb c1 c2) u = Sum.elim x' (comb c1' c2) u := by
      rintro (i | v) hu
      · exact absurd ⟨i, Relation.EqvGen.refl _⟩ hu
      · simp only [Sum.elim_inr]
        rw [comb_dead _ _ v hu, comb_dead _ _ v hu]
    rw [key _ e.2, key _ hd]
  -- the live factor
  have live_eq : ∀ x c1 c2, ∏ e : LiveEdge G, A (Sum.elim x (comb c1 c2) (G.src e.1))
      (Sum.elim x (comb c1 c2) (G.dst e.1)) =
      ∏ e : LiveEdge G, A (Sum.elim x c1 ((liveGraph G).src e))
        (Sum.elim x c1 ((liveGraph G).dst e)) := by
    intro x c1 c2
    refine Finset.prod_congr rfl fun e _ => ?_
    have key : ∀ (u : Fin k ⊕ V) (hu : Reach G u),
        Sum.elim x (comb c1 c2) u = Sum.elim x c1 (liveVertex G u hu) := by
      rintro (i | v) hu
      · rfl
      · simp only [Sum.elim_inr, liveVertex]
        exact comb_live _ _ v hu
    rw [key _ e.2, key _ (reach_dst e.1 e.2)]
    rfl
  have weights : ∀ c1 c2, ∏ v, wt v (comb c1 c2 v) =
      (∏ v : LiveVertex G, wt v.val (c1 v)) * ∏ v : {v // ¬ p v}, wt v.1 (c2 v) := by
    intro c1 c2
    rw [← Fintype.prod_subtype_mul_prod_subtype p]
    congr 1
    · exact Finset.prod_congr rfl fun v _ => by rw [comb_live _ _ v.1 v.2]
    · exact Finset.prod_congr rfl fun v _ => by rw [comb_dead _ _ v.1 v.2]
  by_cases hx : IsEmpty (Fin k → C)
  · exact ⟨0, fun x => (hx.false x).elim⟩
  obtain ⟨x0⟩ := not_isEmpty_iff.mp hx
  by_cases hC : IsEmpty (LiveVertex G → C)
  · refine ⟨0, fun x => ?_⟩
    rw [zero_mul]
    unfold weightedPortValue
    have : IsEmpty (V → C) := ⟨fun col => hC.false fun v => col v.1⟩
    simp
  obtain ⟨c0⟩ := not_isEmpty_iff.mp hC
  refine ⟨∑ c2, P2 x0 c0 c2, fun x => ?_⟩
  have split : ∀ c1 c2, (∏ v, wt v (comb c1 c2 v)) * ∏ e, A (Sum.elim x (comb c1 c2) (G.src e))
      (Sum.elim x (comb c1 c2) (G.dst e)) =
      ((∏ v : LiveVertex G, wt v.val (c1 v)) * ∏ e : LiveEdge G, A (Sum.elim x c1 ((liveGraph G).src e))
        (Sum.elim x c1 ((liveGraph G).dst e))) * P2 x c1 c2 := by
    intro c1 c2
    first | rw [weights, ← live_eq x c1 c2, ← Fintype.prod_subtype_mul_prod_subtype (fun e => Reach G (G.src e))] | (rw [weights]; dsimp only; rw [← live_eq x c1 c2, ← Fintype.prod_subtype_mul_prod_subtype (fun e => Reach G (G.src e))])
    simp only [P2]
    ring
  unfold weightedPortValue
  rw [← (Equiv.piEquivPiSubtypeProd p (fun _ => C)).symm.sum_comp, Fintype.sum_prod_type,
    Finset.mul_sum]
  refine Finset.sum_congr (by convert rfl) fun c1 _ => ?_
  change ∑ c2, (∏ v, wt v (comb c1 c2 v)) * ∏ e, A (Sum.elim x (comb c1 c2) (G.src e))
    (Sum.elim x (comb c1 c2) (G.dst e)) = _
  simp only [split, ← Finset.mul_sum]
  rw [mul_comm]
  congr 1
  simp only [P2_const x x0 c1 c0]

end Live

section Assemble

variable (g : PlaneInput) (ports : Fin 2 ↪ ShoreVertices g.val) {n : ℕ}

/-- A colouring of the live vertices from colourings of the live rows and columns. -/
def liveAssemble (b : LiveRows g ports → Fin n) (a : LiveCols g ports → Fin n) :
    LiveVertex (portGraph g ports) → Fin n :=
  (Equiv.piEquivPiSubtypeProd (fun v : LiveVertex (portGraph g ports) => v.val.val.isLeft = true)
    (fun _ => Fin n)).symm (b, a)

/-- The assembled colouring reads row colours. -/
theorem liveAssemble_row (x : Fin 2 → Fin n) (b : LiveRows g ports → Fin n) (a : LiveCols g ports → Fin n)
    (u : Fin 2 ⊕ LiveVertex (portGraph g ports)) (w : Fin 2 ⊕ LiveRows g ports)
    (hu : liveSplit g ports u = rowLift w) :
    Sum.elim x (liveAssemble g ports b a) u = Sum.elim x b w := by
  rcases u with i | v
  · rcases w with k | r
    · have : finTwoEquiv i = decide (k = 1) := Sum.inl_injective hu
      have ki : k = i := by
        fin_cases i <;> fin_cases k <;> first | rfl | (exfalso; simp [finTwoEquiv] at this)
      subst ki
      rfl
    · cases hu
  · by_cases hv : v.val.val.isLeft = true
    · rw [liveSplit_inr_pos g ports v hv] at hu
      have := rowLift_injective' g ports (a₁ := w) (a₂ := .inr ⟨v, hv⟩) hu.symm
      subst this
      simp [liveAssemble, Equiv.piEquivPiSubtypeProd, hv]
    · rw [liveSplit_inr_neg g ports v hv] at hu
      rcases w with k | r <;> cases hu

/-- The assembled colouring reads column colours. -/
theorem liveAssemble_col (x : Fin 2 → Fin n) (b : LiveRows g ports → Fin n) (a : LiveCols g ports → Fin n)
    (u : Fin 2 ⊕ LiveVertex (portGraph g ports)) (c : LiveCols g ports)
    (hu : liveSplit g ports u = .inr (.inr c)) :
    Sum.elim x (liveAssemble g ports b a) u = a c := by
  rcases u with i | v
  · cases hu
  · by_cases hv : v.val.val.isLeft = true
    · rw [liveSplit_inr_pos g ports v hv] at hu
      cases hu
    · rw [liveSplit_inr_neg g ports v hv] at hu
      have := Sum.inr_injective (Sum.inr_injective hu)
      subst this
      simp [liveAssemble, Equiv.piEquivPiSubtypeProd, hv]

variable (left : ∀ i, shoreSide (ports i) = false)

/-- The live row or port at the source of a live edge. -/
abbrev rowOf (e : LiveEdge (portGraph g ports)) : Fin 2 ⊕ LiveRows g ports := (liveGadget_src g ports e).choose

/-- The live column at the target of a live edge. -/
abbrev colOf (e : LiveEdge (portGraph g ports)) : LiveCols g ports := (liveGadget_dst g ports left e).choose

/-- **The live sum by rows and columns.** -/
theorem liveSum_split {K : Type} [CommSemiring K] (wt : {v : ShoreVertices g.val // v ∉ Set.range ports} → Fin n → K)
    (A : Fin n → Fin n → K) (x : Fin 2 → Fin n) :
    (∑ c : LiveVertex (portGraph g ports) → Fin n, (∏ v, wt v.val (c v)) *
        ∏ e : LiveEdge (portGraph g ports),
          A (Sum.elim x c ((liveGraph (portGraph g ports)).src e)) (Sum.elim x c ((liveGraph (portGraph g ports)).dst e))) =
      ∑ b : LiveRows g ports → Fin n, ∑ a : LiveCols g ports → Fin n,
        ((∏ r, wt r.val.val (b r)) * ∏ c, wt c.val.val (a c)) *
          ∏ e, A (Sum.elim x b (rowOf g ports e)) (a (colOf g ports left e)) := by
  rw [← (Equiv.piEquivPiSubtypeProd (fun v : LiveVertex (portGraph g ports) => v.val.val.isLeft = true)
    (fun _ => Fin n)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  · rw [← Fintype.prod_subtype_mul_prod_subtype (fun v : LiveVertex (portGraph g ports) => v.val.val.isLeft = true)]
    congr 1
    · exact Finset.prod_congr rfl fun r _ => by simp [Equiv.piEquivPiSubtypeProd, r.property]
    · exact Finset.prod_congr rfl fun c _ => by simp [Equiv.piEquivPiSubtypeProd, c.property]
  · refine Finset.prod_congr rfl fun e _ => ?_
    have hs := (liveGadget_src g ports e).choose_spec
    have hd := (liveGadget_dst g ports left e).choose_spec
    congr 1
    · exact liveAssemble_row g ports x b a _ _ hs
    · exact liveAssemble_col g ports x b a _ _ hd

end Assemble

section Value

variable {F : ExactFieldPresentation} {l r q m n : ℕ} (D : TwinPhaseCompletionData F l r q q)
  (C : Matrix (Fin n) (Fin n) F.K) (column : Fin q ≃ Fin m × Fin n) (sector : Fin m) {o : ℕ}
  (G : ResidueBoundaryGadget (sectionPalette D C column sector o) (fun _ : Fin 2 => false))

/-- The private vertices of the plane input of the gadget. -/
abbrev SectionPrivate := {v : ShoreVertices G.input.graph.val // v ∉ Set.range G.ports}

/-- The weight of a private vertex: one at a row, the product of its marks at a column. -/
def sectionWeight (p : SectionPrivate D C column sector G) (y : Fin n) : F.K :=
  match p.val with
  | .inl _ => 1
  | .inr w => ((G.input.rightMarks w).map
      (fun k => (sectionPresentation D C column sector).rightFields.get k y)).prod

/-- The value of the gadget at row colours `x` of its ports, as a sum over colourings of the
private vertices of the graph with the ports listed first. -/
def portValue (x : Fin 2 → Fin n) : F.K :=
  weightedPortValue (portGraph G.input.graph G.ports) (sectionWeight D C column sector G) C x

/-- The weight of a vertex of the plane input of the gadget, with the ports pinned to `x`. -/
def pinnedWeight (x : Fin 2 → Fin n) : ShoreVertices G.input.graph.val → Fin n → F.K
  | .inl v, y => pinnedMarkWeight (sectionPresentation D C column sector).leftFields.get (G.input.leftMarks v)
      ((portState G.ports (fun i => (Sum.inl (x i) : Fin n ⊕ Fin n)) (.inl v)).bind leftState) y
  | .inr w, y => pinnedMarkWeight (sectionPresentation D C column sector).rightFields.get (G.input.rightMarks w)
      ((portState G.ports (fun i => (Sum.inl (x i) : Fin n ⊕ Fin n)) (.inr w)).bind rightState) y

/-- The section has no left marks. -/
theorem leftMarks_nil (v : Fin G.input.graph.val.leftVertices) : G.input.leftMarks v = [] := by
  cases h : G.input.leftMarks v with
  | nil => rfl
  | cons k _ => exact absurd k.isLt (by simp [sectionPresentation])

/-- The pinned weight at a port is the indicator of the pinned colour. -/
theorem pinnedWeight_port (x : Fin 2 → Fin n) (i : Fin 2) (y : Fin n) :
    pinnedWeight D C column sector G x (G.ports i) y = if y = x i then 1 else 0 := by
  have typed := G.typed i
  have read := portState_atPort G.ports (fun i => (Sum.inl (x i) : Fin n ⊕ Fin n)) i
  generalize hp : G.ports i = s at typed read
  rcases s with v | w
  · simp [pinnedWeight, read, leftMarks_nil, leftState, pinnedMarkWeight]
  · cases typed

/-- The pinned weight at a private vertex is the section weight. -/
theorem pinnedWeight_private (x : Fin 2 → Fin n) (p : SectionPrivate D C column sector G) (y : Fin n) :
    pinnedWeight D C column sector G x p.val y = sectionWeight D C column sector G p y := by
  have none : portState G.ports (fun i => (Sum.inl (x i) : Fin n ⊕ Fin n)) p.val = none := by
    have h : ¬ ∃ i, G.ports i = p.val := fun ⟨i, hi⟩ => p.property ⟨i, hi⟩
    simp [portState, h]
  unfold sectionWeight
  generalize hp : p.val = s at none ⊢
  rcases s with v | w
  · simp [pinnedWeight, none, leftMarks_nil, pinnedMarkWeight]
  · simp only [pinnedWeight, none, Option.bind, pinnedMarkWeight]
    simp only [Option.mem_def, reduceCtorEq, IsEmpty.forall_iff, implies_true, ite_true]

set_option maxHeartbeats 2000000 in
/-- The section gadget tensor at two left colours is the port value. -/
theorem tensor_eq_portValue (x : Fin 2 → Fin n) :
    @id F.K (G.tensor (fun i => .inl (x i))) = portValue D C column sector G x := by
  let g := G.input.graph
  let valid := Classical.choose g.property
  let ope := TwoSorted.orderedPortVertexEquiv G.ports
  let ω := pinnedWeight D C column sector G x
  have step1 : @id F.K (G.tensor (fun i => .inl (x i))) =
      ∑ c : ShoreVertices g.val → Fin n, (∏ e : Fin g.val.edges.length,
        C (c (.inl ⟨(g.val.edges.get e).1, (valid e).1⟩)) (c (.inr ⟨(g.val.edges.get e).2, (valid e).2⟩))) *
        ∏ s, ω s (c s) := by
    dsimp only [id, ResidueBoundaryGadget.tensor]
    split_ifs with h
    swap
    · exact absurd (fun i => rfl) h
    unfold FieldedInput.pinnedValue weightedEdgeTableValue
    rw [← (Equiv.sumArrowEquivProdArrow _ _ (Fin n)).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun la _ => Finset.sum_congr rfl fun ra _ => ?_
    rw [Fintype.prod_sum_type, ← mul_assoc]
    rfl
  have step2 : (∑ c : ShoreVertices g.val → Fin n, (∏ e : Fin g.val.edges.length,
        C (c (.inl ⟨(g.val.edges.get e).1, (valid e).1⟩)) (c (.inr ⟨(g.val.edges.get e).2, (valid e).2⟩))) *
        ∏ s, ω s (c s)) =
      ∑ μ : Fin 2 ⊕ SectionPrivate D C column sector G → Fin n,
        (∏ i, if μ (.inl i) = x i then (1 : F.K) else 0) *
          ((∏ p, sectionWeight D C column sector G p (μ (.inr p))) *
            ∏ e, C (μ ((portGraph G.input.graph G.ports).src e)) (μ ((portGraph G.input.graph G.ports).dst e))) := by
    refine Fintype.sum_equiv ((ope.symm).arrowCongr (Equiv.refl (Fin n))) _ _ fun c => ?_
    simp only [Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply, Equiv.symm_symm]
    rw [mul_comm, ← Fintype.prod_equiv ope (fun u => ω (ope u) (c (ope u))) (fun s => ω s (c s)) (fun _ => rfl),
      Fintype.prod_sum_type, mul_assoc]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      exact pinnedWeight_port D C column sector G x i _
    · congr 1
      · exact Finset.prod_congr rfl fun p _ => pinnedWeight_private D C column sector G x p _
      · refine Finset.prod_congr rfl fun e _ => ?_
        congr 1
        · rw [portGraph_src]
        · rw [portGraph_dst]
  rw [step1, step2]
  convert sum_pinned (K := F.K) (V := SectionPrivate D C column sector G) x
    (fun μ => (∏ p, sectionWeight D C column sector G p (μ (.inr p))) *
      ∏ e, C (μ ((portGraph G.input.graph G.ports).src e)) (μ ((portGraph G.input.graph G.ports).dst e))) using 2
  all_goals first | (unfold portValue weightedPortValue; exact Finset.sum_congr (by ext; simp) fun κ _ => rfl) |
    (ext; simp)

/-- Row vertices have section weight one. -/
theorem sectionWeight_row (r : LiveRows G.input.graph G.ports) (y : Fin n) :
    sectionWeight D C column sector G r.val.val y = 1 := by
  have spec := (liveRow_index G.input.graph G.ports r).choose_spec
  unfold sectionWeight
  split
  · rfl
  · rename_i w h
    change liveShore _ _ r.val = _ at h
    rw [spec] at h
    cases h

/-- A column vertex has the product of its section field values as weight. -/
theorem sectionWeight_col (c : LiveCols G.input.graph G.ports) (y : Fin n) :
    sectionWeight D C column sector G c.val.val y = ((G.input.rightMarks (colIndex _ _ c)).map
      (fun k => (sectionPresentation D C column sector).rightFields.get k y)).prod := by
  have spec := (liveCol_index G.input.graph G.ports c).choose_spec
  unfold sectionWeight
  split
  · rename_i v h
    change liveShore _ _ c.val = _ at h
    rw [spec] at h
    cases h
  · rename_i w h
    change liveShore _ _ c.val = _ at h
    rw [spec] at h
    cases h
    rfl

/-- The live sum of the gadget. -/
def liveSum (x : Fin 2 → Fin n) : F.K :=
  ∑ c : LiveVertex (portGraph G.input.graph G.ports) → Fin n,
    (∏ v, sectionWeight D C column sector G v.val (c v)) *
      ∏ e : LiveEdge (portGraph G.input.graph G.ports),
        C (Sum.elim x c ((liveGraph (portGraph G.input.graph G.ports)).src e))
          (Sum.elim x c ((liveGraph (portGraph G.input.graph G.ports)).dst e))

/-- The port value is a fixed scalar times the live sum. -/
theorem portValue_live : ∃ s : F.K, ∀ x : Fin 2 → Fin n,
    portValue D C column sector G x = s * liveSum D C column sector G x := by
  obtain ⟨s, hs⟩ := weightedPortValue_live (portGraph G.input.graph G.ports) (sectionWeight D C column sector G) C
  refine ⟨s, fun x => ?_⟩
  rw [show portValue D C column sector G x =
    weightedPortValue (portGraph G.input.graph G.ports) (sectionWeight D C column sector G) C x from rfl, hs x]
  unfold liveSum
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  exact Finset.sum_congr (by ext; simp) fun c _ => rfl

/-- Reading a list given as `List.ofFn f` returns the values of `f`. -/
theorem get_of_eq_ofFn {α : Type} {N : ℕ} (f : Fin N → α) (L : List α) (hL : L = List.ofFn f)
    (k : Fin L.length) : L.get k = f (Fin.cast (by simp [hL]) k) := by
  subst hL
  exact List.get_ofFn f k

/-- The section marks read the right mark product of the column. -/
theorem marks_read_left (c : LiveCols G.input.graph G.ports) (a' : Fin n) :
    PlaneNetwork.markValue D.normalizedCompletedPresentation.transpose false
      (sectionMarks D C column sector G (.inl c)) (.inl (column.symm (sector, a'))) =
    ((G.input.rightMarks (colIndex _ _ c)).map
      (fun k => D.normalizedRightMoment (Fin.cast (by simp [sectionPresentation]) k)
        (column.symm (sector, a')))).prod := by
  change ((List.map _ _).map _).prod = _
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply]
  exact congrFun (Primary.get_of_eq_ofFn D.normalizedRightMoment D.normalizedCompletedPresentation.transpose.leftFields rfl _) _

/-- The section field product is the normalized moment product. -/
theorem marks_read_right (c : LiveCols G.input.graph G.ports) (a' : Fin n) :
    ((G.input.rightMarks (colIndex _ _ c)).map
      (fun k => (sectionPresentation D C column sector).rightFields.get k a')).prod =
    ((G.input.rightMarks (colIndex _ _ c)).map
      (fun k => D.normalizedRightMoment (Fin.cast (by simp [sectionPresentation]) k)
        (column.symm (sector, a')))).prod := by
  congr 1
  refine List.map_congr_left fun k _ => ?_
  exact congrFun (Primary.get_of_eq_ofFn (fun k : Fin D.period => fun y => D.normalizedRightMoment k (column.symm (sector, y)))
    (sectionPresentation D C column sector).rightFields rfl _) _

/-- **The live sum is the inner sum of the section network at the odd label `sector`**, up to
the extra column. -/
theorem liveSum_eq_inner (x : Fin 2 → Fin n) :
    liveSum D C column sector G x * n = sectionInner D C column sector G (x 0) (x 1) sector := by
  let g := G.input.graph
  let ports := G.ports
  have xs : (![x 0, x 1] : Fin 2 → Fin n) = x := by
    funext i
    fin_cases i <;> rfl
  -- the inner product at a column
  have colEq (b : LiveRows g ports → Fin n) (c : LiveCols g ports) (a' : Fin n) :
      @id F.K (PlaneNetwork.markValue D.normalizedCompletedPresentation.transpose false
        (sectionMarks D C column sector G (.inl c)) (.inl (column.symm (sector, a')))) *
      ∏ h ∈ Finset.univ.filter (fun h => (gadgetSection D C column sector G).mid h = .inl c),
        C (Sum.elim ![x 0, x 1] b ((gadgetSection D C column sector G).halfEnd h)) a' ^
          sectionSigma D C column sector G h =
      sectionWeight D C column sector G c.val.val a' * ∏ e ∈ Finset.univ.filter (fun e => colOf g ports G.typed e = c),
        C (Sum.elim x b (rowOf g ports e)) a' := by
    congr 1
    · exact (marks_read_left D C column sector G c a').trans
        ((marks_read_right D C column sector G c a').symm.trans (sectionWeight_col D C column sector G c a').symm)
    · rw [Finset.prod_filter, Finset.prod_filter, Fintype.prod_sum_type]
      have z : (∏ u : Unit ⊕ Unit, if (gadgetSection D C column sector G).mid (.inr u) = .inl c then
          C (Sum.elim ![x 0, x 1] b ((gadgetSection D C column sector G).halfEnd (.inr u))) a' ^
            sectionSigma D C column sector G (.inr u) else 1) = 1 :=
        Finset.prod_eq_one fun u _ => by simp [sectionMid]
      rw [z, mul_one, xs]
      refine Finset.prod_congr rfl fun e _ => ?_
      change (if Sum.inl (colOf g ports G.typed e) = Sum.inl c then
        C (Sum.elim x b (rowOf g ports e)) a' ^ 1 else 1) = _
      simp only [Sum.inl.injEq, pow_one]
  -- the sum over the column colourings
  have regroup (b : LiveRows g ports → Fin n) :
      (∑ a : LiveCols g ports → Fin n, (∏ c, sectionWeight D C column sector G c.val.val (a c)) *
        ∏ e, C (Sum.elim x b (rowOf g ports e)) (a (colOf g ports G.typed e))) =
      ∏ c : LiveCols g ports, ∑ a' : Fin n, sectionWeight D C column sector G c.val.val a' *
        ∏ e ∈ Finset.univ.filter (fun e => colOf g ports G.typed e = c), C (Sum.elim x b (rowOf g ports e)) a' := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.prod_fiberwise Finset.univ (colOf g ports G.typed), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c _ => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    exact Finset.prod_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
  unfold liveSum
  rw [liveSum_split g ports G.typed (sectionWeight D C column sector G) C x]
  simp only [sectionWeight_row, Finset.prod_const_one, one_mul]
  unfold sectionInner
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [regroup b, Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun c _ => Finset.sum_congr rfl fun a' _ => ?_
    exact (colEq b c a').symm
  · rw [Fintype.prod_unique]
    have one (a' : Fin n) : @id F.K (PlaneNetwork.markValue D.normalizedCompletedPresentation.transpose false
        (sectionMarks D C column sector G (.inr default)) (.inl (column.symm (sector, a')))) *
        ∏ h ∈ Finset.univ.filter (fun h => (gadgetSection D C column sector G).mid h = .inr default),
          C (Sum.elim ![x 0, x 1] b ((gadgetSection D C column sector G).halfEnd h)) a' ^
            sectionSigma D C column sector G h = 1 := by
      rw [Finset.prod_filter]
      have p1 : (∏ h, if (gadgetSection D C column sector G).mid h = .inr default then
          C (Sum.elim ![x 0, x 1] b ((gadgetSection D C column sector G).halfEnd h)) a' ^
            sectionSigma D C column sector G h else 1) = 1 := by
        refine Finset.prod_eq_one fun h _ => ?_
        rcases h with e | u
        · simp [sectionMid]
        · simp [sectionSigma, sectionLift]
      rw [p1, mul_one]
      rfl
    simp only [one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

end Value

end SymPlGH.Structure.Primary
