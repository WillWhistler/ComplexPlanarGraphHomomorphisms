module

public import SymPlGH.Hardness.Sorted.ShoreRewrite
public import PlanarHom.GraphComponentConnectivity
public import PlanarHom.GraphComponentDecomposition

/-!
# Contraction of the identity edges

In a graph over the language `N` with the identity appended as the label `a`
(`extTables`), the identity edges are contracted: the vertices are the classes
of the graph of identity edges (computed by the component algorithm
`PlanarHom.GraphComponentCode.parts`), the identity edges are removed, and
every other edge joins the classes of its ends (`contract`). If every identity
edge stays on one shore, the restricted value is unchanged, the class of a
vertex inheriting its shore (`restricted_contract`). Identity loops are removed
with the other identity edges, contributing the factor one.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.ShoreRewrite

open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.PrescribedDomains
open PlanarHom.GraphComponentCode
open scoped BigOperators Classical

variable {a : ℕ}

/-- The graph of the identity edges. -/
def idCode (a : ℕ) (g : MixedCode) : MixedCode :=
  ⟨g.vertices, g.edges.filter (fun e => decide (e.2.2 = a)), []⟩

/-- The class of a vertex: the index of its part. -/
def classOf (a : ℕ) (g : MixedCode) (v : ℕ) : ℕ :=
  (parts (idCode a g)).findIdx (fun xs => xs.contains v)

/-- A representative of a class: the first vertex of its part. -/
def classRep (a : ℕ) (g : MixedCode) (c : ℕ) : ℕ :=
  ((parts (idCode a g)).getD c []).headD 0

/-- **The contracted graph.** -/
def contract (a : ℕ) (g : MixedCode) : MixedCode :=
  ⟨(parts (idCode a g)).length,
    (g.edges.filter (fun e => decide (e.2.2 ≠ a))).map
      (fun e => (classOf a g e.1, (classOf a g e.2.1, e.2.2))), []⟩

/-- The identity-edge code of a valid graph is valid. -/
theorem idCode_valid {g : MixedCode} {u : ℕ} (hg : g.Valid (a + 1) u) : (idCode a g).Valid (a + 1) 0 :=
  ⟨fun e he => hg.1 e (List.mem_filter.mp he).1, fun _ h => by simp [idCode] at h⟩

/-- Every vertex lies in the part of its identity class. -/
theorem mem_part_classOf {g : MixedCode} {v : ℕ} (hv : v < g.vertices) :
    ∃ h : classOf a g v < (parts (idCode a g)).length, v ∈ (parts (idCode a g))[classOf a g v] := by
  obtain ⟨xs, hxs, hvx⟩ := vertex_mem_part (idCode a g) v hv
  have hlt : classOf a g v < (parts (idCode a g)).length :=
    List.findIdx_lt_length_of_exists ⟨xs, hxs, by simpa using hvx⟩
  exact ⟨hlt, by simpa [classOf] using List.findIdx_getElem (w := hlt)⟩

/-- The identity class of a vertex is in range. -/
theorem classOf_lt {g : MixedCode} {v : ℕ} (hv : v < g.vertices) :
    classOf a g v < (parts (idCode a g)).length := (mem_part_classOf hv).1

/-- Two parts containing one vertex have the same index. -/
theorem index_eq_of_mem {g : MixedCode} {i j : ℕ} (hi : i < (parts (idCode a g)).length)
    (hj : j < (parts (idCode a g)).length) {v : ℕ} (hvi : v ∈ (parts (idCode a g))[i])
    (hvj : v ∈ (parts (idCode a g))[j]) : i = j := by
  have eq := part_eq_of_common (idCode a g) _ _ (List.getElem_mem hi) (List.getElem_mem hj) v hvi hvj
  exact (List.Nodup.getElem_inj_iff (parts_nodup _)).mp eq

/-- Two vertices lie in the same identity class exactly when they are joined by identity edges. -/
theorem classOf_eq_iff {g : MixedCode} {u : ℕ} (hg : g.Valid (a + 1) u) {x y : ℕ}
    (hx : x < g.vertices) (hy : y < g.vertices) :
    classOf a g x = classOf a g y ↔ Reach (idCode a g).edges x y := by
  rw [← together_iff_reach (idCode a g) (idCode_valid hg) x y hx]
  obtain ⟨hlx, hmx⟩ := mem_part_classOf (a := a) hx
  obtain ⟨hly, hmy⟩ := mem_part_classOf (a := a) hy
  constructor
  · intro h
    refine ⟨_, List.getElem_mem hlx, hmx, ?_⟩
    simp only [h]
    exact hmy
  · rintro ⟨xs, hxs, hxx, hyx⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxs
    exact (index_eq_of_mem hlx hi hmx hxx).trans (index_eq_of_mem hi hly hyx hmy)

/-- The representative of an identity class is a vertex of that class. -/
theorem classRep_spec {g : MixedCode} {c : ℕ} (hc : c < (parts (idCode a g)).length) :
    classRep a g c < g.vertices ∧ classOf a g (classRep a g c) = c := by
  have hmem : classRep a g c ∈ (parts (idCode a g))[c] := by
    have hne := parts_nonempty (idCode a g) _ (List.getElem_mem hc)
    simp only [classRep, List.getD_eq_getElem _ _ hc]
    cases h : (parts (idCode a g))[c] with
    | nil => exact absurd h hne
    | cons x xs => simp
  have hlt : classRep a g c < g.vertices :=
    part_vertex_lt (idCode a g) _ (List.getElem_mem hc) _ hmem
  obtain ⟨hl, hm⟩ := mem_part_classOf (a := a) hlt
  exact ⟨hlt, index_eq_of_mem hl hc hm hmem⟩

/-- Contracting the identity edges of a valid graph gives a valid graph without the identity label. -/
theorem contract_valid {g : MixedCode} (hg : g.Valid (a + 1) 0) : (contract a g).Valid a 0 := by
  refine ⟨fun e he => ?_, fun _ h => by simp [contract] at h⟩
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
  obtain ⟨he₀, hne⟩ := List.mem_filter.mp he₀
  obtain ⟨h1, h2, h3⟩ := hg.1 e₀ he₀
  have hne' : e₀.2.2 ≠ a := by simpa using hne
  exact ⟨classOf_lt h1, classOf_lt h2, by simp only; omega⟩

/-- Along identity edges, a function constant on their ends is constant. -/
theorem reach_const {g : MixedCode} {β : Type} (f : ℕ → β)
    (hf : ∀ e ∈ g.edges, e.2.2 = a → f e.1 = f e.2.1) {x y : ℕ}
    (h : Reach (idCode a g).edges x y) : f x = f y := by
  induction h with
  | refl => rfl
  | tail _ hadj ih =>
    obtain ⟨_, e, he, hxy | hxy⟩ := hadj
    · obtain ⟨he, hl⟩ := List.mem_filter.mp he
      rw [ih, ← hxy.1, ← hxy.2]
      exact hf e he (by simpa using hl)
    · obtain ⟨he, hl⟩ := List.mem_filter.mp he
      rw [ih, ← hxy.1, ← hxy.2]
      exact (hf e he (by simpa using hl)).symm

section Value

variable {C R : Type} [Fintype C] [DecidableEq C] [CommSemiring R]

omit [Fintype C] [DecidableEq C] in
private theorem dite_of_true {p : Prop} [Decidable p] (hp : p) {α : Sort*} (f : p → α) (g : ¬p → α) :
    dite p f g = f hp := by simp [hp]

omit [Fintype C] [DecidableEq C] in
private theorem binaryValue_eq' {n b' : ℕ} (M' : Fin b' → Matrix C C R) (σ : Fin n → C)
    (e : ℕ × (ℕ × ℕ)) (h : e.1 < n ∧ e.2.1 < n ∧ e.2.2 < b') :
    binaryValue n b' M' σ e = M' ⟨e.2.2, h.2.2⟩ (σ ⟨e.1, h.1⟩) (σ ⟨e.2.1, h.2.1⟩) := by
  simp only [binaryValue, h.1, h.2.1, h.2.2, and_self, ↓reduceDIte]

/-- **Contraction of the identity edges keeps the restricted value**, when
every identity edge stays on one shore. -/
theorem restricted_contract (tag : C → Fin 2) (N : Fin a → Matrix C C R) (g : MixedCode)
    (hg : g.Valid (a + 1) 0) (τ : ℕ → Fin 2) (hτ : ∀ e ∈ g.edges, e.2.2 = a → τ e.1 = τ e.2.1) :
    evaluateRestricted g hg (extTables N) (fun i : Fin 0 => i.elim0) (fun _ => (1 : R))
        (shoreDomains tag) (fun v => τ v.val) =
      evaluateRestricted (contract a g) (contract_valid hg) N (fun i : Fin 0 => i.elim0)
        (fun _ => (1 : R)) (shoreDomains tag) (fun c => τ (classRep a g c.val)) := by
  have hu : g.unaries = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun x hx => absurd (hg.2 x hx).2 (Nat.not_lt_zero _)
  let n := g.vertices
  let k := (parts (idCode a g)).length
  let cls : Fin n → Fin k := fun v => ⟨classOf a g v, classOf_lt v.isLt⟩
  let rep : Fin k → Fin n := fun c => ⟨classRep a g c, (classRep_spec c.isLt).1⟩
  have hcr : ∀ c, cls (rep c) = c := fun c => Fin.ext (classRep_spec c.isLt).2
  have reachRep : ∀ v : Fin n, Reach (idCode a g).edges v (rep (cls v)) := fun v =>
    (classOf_eq_iff hg v.isLt (rep (cls v)).isLt).mp (by
      have := congrArg Fin.val (hcr (cls v)); exact this.symm)
  have hsame : ∀ v : Fin n, τ v = τ (rep (cls v)) := fun v => reach_const τ hτ (reachRep v)
  have IdEdge : ∀ e ∈ g.edges, e.2.2 = a → classOf a g e.1 = classOf a g e.2.1 := fun e he hl =>
    (classOf_eq_iff hg (hg.1 e he).1 (hg.1 e he).2.1).mpr
      (edge_reach _ e (List.mem_filter.mpr ⟨he, by simpa using hl⟩))
  let F : (Fin n → C) → R := fun σ =>
    if Allowed (shoreDomains tag) (fun v : Fin n => τ v.val) σ then
      (g.edges.map (binaryValue n (a + 1) (extTables N) σ)).prod else 0
  let G : (Fin k → C) → R := fun ρ =>
    if Allowed (shoreDomains tag) (fun c : Fin k => τ (classRep a g c.val)) ρ then
      ((contract a g).edges.map (binaryValue k a N ρ)).prod else 0
  have lhs : evaluateRestricted g hg (extTables N) (fun i : Fin 0 => i.elim0) (fun _ => (1 : R))
      (shoreDomains tag) (fun v => τ v.val) = ∑ σ, F σ := by
    unfold evaluateRestricted
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [F, hu, Finset.prod_const_one, one_mul, List.map_nil, List.prod_nil, mul_one]
    rfl
  have rhs : evaluateRestricted (contract a g) (contract_valid hg) N (fun i : Fin 0 => i.elim0)
      (fun _ => (1 : R)) (shoreDomains tag) (fun c => τ (classRep a g c.val)) = ∑ ρ, G ρ := by
    unfold evaluateRestricted
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have cu : (contract a g).unaries = [] := rfl
    simp only [G, cu, Finset.prod_const_one, one_mul, List.map_nil, List.prod_nil, mul_one]
    rfl
  -- assignments with nonzero value respect the identity edges
  have respect : ∀ σ, F σ ≠ 0 → ∀ e ∈ g.edges, ∀ h : e.1 < n ∧ e.2.1 < n ∧ e.2.2 < a + 1,
      e.2.2 = a → σ ⟨e.1, h.1⟩ = σ ⟨e.2.1, h.2.1⟩ := by
    intro σ hF e he h hl
    by_contra hne
    apply hF
    simp only [F]
    split_ifs
    · refine List.prod_eq_zero (List.mem_map.mpr ⟨e, he, ?_⟩)
      rw [binaryValue_eq' _ σ e h]
      simp only [extTables, hl, lt_irrefl, dite_false, Matrix.one_apply]
      exact ite_eq_right hne
    · rfl
  have factor : ∀ σ, F σ ≠ 0 → σ = (σ ∘ rep) ∘ cls := by
    intro σ hF
    funext v
    let f : ℕ → C := fun x => if h : x < n then σ ⟨x, h⟩ else σ v
    have hf : ∀ e ∈ g.edges, e.2.2 = a → f e.1 = f e.2.1 := fun e he hl => by
      have h := hg.1 e he
      simp only [f]
      rw [dite_of_true h.1, dite_of_true h.2.1]
      exact respect σ hF e he h hl
    have := reach_const f hf (reachRep v)
    simp only [f] at this
    rw [dite_of_true v.isLt, dite_of_true (rep (cls v)).isLt] at this
    exact this
  have inj : Function.Injective (fun ρ : Fin k → C => ρ ∘ cls) := by
    intro ρ ρ' h
    funext c
    have := congrFun h (rep c)
    simpa only [Function.comp_apply, hcr] using this
  have allowed : ∀ ρ : Fin k → C,
      Allowed (shoreDomains tag) (fun v : Fin n => τ v.val) (ρ ∘ cls) ↔
        Allowed (shoreDomains tag) (fun c : Fin k => τ (classRep a g c.val)) ρ := by
    intro ρ
    constructor
    · intro hA c
      have := hA (rep c)
      simp only [Function.comp_apply, hcr] at this
      exact this
    · intro hA v
      have := hA (cls v)
      simp only [Function.comp_apply]
      rw [hsame v]
      exact this
  have edges : ∀ ρ : Fin k → C, ∀ l : List (ℕ × (ℕ × ℕ)), (∀ e ∈ l, e ∈ g.edges) →
      (l.map (binaryValue n (a + 1) (extTables N) (ρ ∘ cls))).prod =
        (((l.filter (fun e => decide (e.2.2 ≠ a))).map
          (fun e => (classOf a g e.1, (classOf a g e.2.1, e.2.2)))).map (binaryValue k a N ρ)).prod := by
    intro ρ l hl
    induction l with
    | nil => rfl
    | cons e l ih =>
      have he := hl e List.mem_cons_self
      have h := hg.1 e he
      have ih' := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
      by_cases hla : e.2.2 = a
      · rw [List.filter_cons_of_neg (by simpa using hla), List.map_cons, List.prod_cons, ← ih',
          binaryValue_eq' _ _ e h]
        simp only [extTables, hla, lt_irrefl, dite_false, Matrix.one_apply, Function.comp_apply]
        have hc : cls ⟨e.1, h.1⟩ = cls ⟨e.2.1, h.2.1⟩ := Fin.ext (IdEdge e he hla)
        rw [hc, ite_eq_left rfl, one_mul]
      · rw [List.filter_cons_of_pos (by simpa using hla)]
        simp only [List.map_cons, List.prod_cons]
        rw [← ih', binaryValue_eq' _ _ e h,
          binaryValue_eq' N ρ _ ⟨classOf_lt h.1, classOf_lt h.2.1, by simp only; omega⟩]
        simp only [extTables, show e.2.2 < a by omega, dite_true, Function.comp_apply]
        rfl
  have claimC : ∀ ρ, F (ρ ∘ cls) = G ρ := by
    intro ρ
    simp only [F, G]
    by_cases hA : Allowed (shoreDomains tag) (fun c : Fin k => τ (classRep a g c.val)) ρ
    · rw [ite_eq_left ((allowed ρ).mpr hA), ite_eq_left hA]
      exact edges ρ g.edges fun e he => he
    · rw [ite_eq_right (mt (allowed ρ).mp hA), ite_eq_right hA]
  have himg : ∑ σ ∈ Finset.univ.image (fun ρ : Fin k → C => ρ ∘ cls), F σ = ∑ ρ, F (ρ ∘ cls) :=
    Finset.sum_image (fun ρ _ ρ' _ h => inj h)
  rw [lhs, rhs, ← Finset.sum_congr rfl fun ρ _ => claimC ρ, ← himg]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hσ => ?_
  by_contra hF
  exact hσ (Finset.mem_image.mpr ⟨σ ∘ rep, Finset.mem_univ _, (factor σ hF).symm⟩)

end Value

end SymPlGH.Hardness.Sorted.ShoreRewrite
