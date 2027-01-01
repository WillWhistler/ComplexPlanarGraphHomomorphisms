module

public import SymPlGH.Paper.Census.OperationsConnected

/-!
# Every connected multigraph reduces

Section 50.4. A connected multigraph with at least one edge occurrence is a core (no loop, no
two parallel occurrences, every degree at least three), or it has a loop, two parallel
occurrences, a vertex of degree one or a vertex of degree two; a vertex of degree zero is
impossible. In the last four cases it is, up to isomorphism, obtained by one operation from a
multigraph with one edge occurrence fewer, which is connected because the operations keep
connectivity both ways (`reduction`).

A code is read off a numbering of the vertices and a list of the edge occurrences, each written
with its ends in a chosen order (`iso_of_list`).
-/

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement GraphCode

section Generic

variable {V E : Type} (G : MultiGraph V E)

/-- **A code read off a multigraph**: a numbering of the vertices and a list of all edge
occurrences without repetition, each written with its ends in either order. -/
theorem iso_of_list {n : ℕ} (σ : V ≃ Fin n) (L : List E) (hnd : L.Nodup) (hall : ∀ e, e ∈ L)
    (f : E → ℕ × ℕ)
    (hf : ∀ e, f e = ((σ (G.src e)).val, (σ (G.dst e)).val) ∨
      f e = ((σ (G.dst e)).val, (σ (G.src e)).val))
    (g : GraphCode) (hgv : g.vertices = n) (hge : g.edges = L.map f) (hg : g.Valid) :
    MultiGraph.Iso G (g.toGraph hg) := by
  classical
  have hlen : L.length = g.edges.length := by rw [hge, List.length_map]
  let eqv := List.Nodup.getEquivOfForallMemList L hnd hall
  refine ⟨σ.trans (finCongr hgv.symm), eqv.symm.trans (finCongr hlen), fun x => ?_⟩
  have hx : L[(eqv.symm x).val] = x := by
    simp [eqv]
  have hgk : g.edges[(eqv.symm x).val]'(by rw [← hlen]; exact (eqv.symm x).isLt) = f x := by
    simp only [hge, List.getElem_map, hx]
  rcases hf x with h1 | h1
  · left
    constructor <;> refine Fin.ext ?_ <;>
      simp [GraphCode.toGraph, hgk, h1]
  · right
    constructor <;> refine Fin.ext ?_ <;>
      simp [GraphCode.toGraph, hgk, h1]

variable {G}

/-- Isomorphic multigraphs are connected together. -/
theorem connected_of_iso {W F : Type} {H : MultiGraph W F} (hiso : MultiGraph.Iso G H)
    (hc : MultiGraph.Connected G) : MultiGraph.Connected H := by
  obtain ⟨v, e, he⟩ := hiso
  obtain ⟨⟨x⟩, hpc⟩ := hc
  refine ⟨⟨v x⟩, MultiGraph.preconnected_of_map v ?_
    (fun w => ⟨v.symm w, by rw [Equiv.apply_symm_apply]⟩) hpc⟩
  rintro a b ⟨y, hy⟩
  apply Relation.ReflTransGen.single
  refine ⟨e y, ?_⟩
  rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases he y with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩

end Generic

section Reduction

variable {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph V E)

/-- The conclusion of `ReductionStatement` for one multigraph. -/
def Reduces : Prop :=
  ∃ (g : GraphCode) (hg : g.Valid), g.edges.length = Fintype.card E ∧
    MultiGraph.Iso G (g.toGraph hg) ∧
    (IsCore g ∨ ∃ (g' : GraphCode) (o : Op), g'.Valid ∧ o.Fits g' ∧ Connected g' ∧
      g'.edges.length + 1 = Fintype.card E ∧ g = apply g' o)

variable {G}

omit [Fintype V] in
/-- One operation on a code with one occurrence fewer gives a code of `G`; the smaller code is
connected because `G` is. -/
theorem reduces_of_op (hc : MultiGraph.Connected G) (g' : GraphCode) (o : Op) (hg' : g'.Valid)
    (ho : o.Fits g') (hlen : g'.edges.length + 1 = Fintype.card E)
    (hiso : MultiGraph.Iso G ((apply g' o).toGraph (apply_valid hg' ho))) : Reduces G :=
  ⟨apply g' o, apply_valid hg' ho, by rw [apply_edges_length, hlen], hiso,
    Or.inr ⟨g', o, hg', ho, (operationsConnected g' o hg' ho).mp ⟨_, connected_of_iso hiso hc⟩,
      hlen, rfl⟩⟩

/-- All occurrences but one, listed. -/
theorem erase_list [DecidableEq E] (e₀ : E) :
    ((Finset.univ.erase e₀).toList).Nodup ∧ e₀ ∉ (Finset.univ.erase e₀).toList ∧
      (∀ e, e ≠ e₀ → e ∈ (Finset.univ.erase e₀).toList) ∧
      ((Finset.univ.erase e₀).toList).length + 1 = Fintype.card E := by
  classical
  refine ⟨Finset.nodup_toList _, by simp, fun e he => by simp [he], ?_⟩
  rw [Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨e₀⟩
  omega

omit [Fintype E] in
theorem append_list {L : List E} {e₀ : E} (hnd : L.Nodup) (hnot : e₀ ∉ L)
    (hall : ∀ e, e ≠ e₀ → e ∈ L) : (L ++ [e₀]).Nodup ∧ ∀ e, e ∈ L ++ [e₀] := by
  refine ⟨?_, fun e => ?_⟩
  · rw [List.nodup_append]
    refine ⟨hnd, List.nodup_singleton _, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    rintro rfl
    exact hnot ha
  · by_cases he : e = e₀
    · simp [he]
    · exact List.mem_append_left _ (hall e he)

/-- The ends of an occurrence, in order. -/
def endsOf (G : MultiGraph V E) (σ : V ≃ Fin (Fintype.card V)) (e : E) : ℕ × ℕ :=
  ((σ (G.src e)).val, (σ (G.dst e)).val)

/-! ### A loop -/

theorem reduces_of_loop (hc : MultiGraph.Connected G) (e₀ : E) (he₀ : G.src e₀ = G.dst e₀) :
    Reduces G := by
  classical
  let σ := Fintype.equivFin V
  obtain ⟨hnd, hnot, hall, hlen⟩ := erase_list e₀
  set L := (Finset.univ.erase e₀).toList
  obtain ⟨hnd', hall'⟩ := append_list hnd hnot hall
  let g' : GraphCode := ⟨Fintype.card V, L.map (endsOf G σ)⟩
  have hg' : g'.Valid := by
    rw [valid_iff_mem]
    intro p hp
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨(σ _).isLt, (σ _).isLt⟩
  have ho : (Op.loop (σ (G.src e₀)).val).Fits g' := (σ _).isLt
  refine reduces_of_op hc g' _ hg' ho (by simpa [g'] using hlen) ?_
  refine iso_of_list G σ (L ++ [e₀]) hnd' hall' (endsOf G σ) (fun e => Or.inl rfl) _ rfl ?_ _
  simp [apply, addLoop, g', endsOf, he₀]

/-! ### Two parallel occurrences -/

theorem reduces_of_parallel (hc : MultiGraph.Connected G) (e₁ e₂ : E) (hne : e₁ ≠ e₂)
    (hpar : (G.src e₂ = G.src e₁ ∧ G.dst e₂ = G.dst e₁) ∨
      (G.src e₂ = G.dst e₁ ∧ G.dst e₂ = G.src e₁)) : Reduces G := by
  classical
  let σ := Fintype.equivFin V
  obtain ⟨hnd, hnot, hall, hlen⟩ := erase_list e₂
  set L := (Finset.univ.erase e₂).toList
  obtain ⟨hnd', hall'⟩ := append_list hnd hnot hall
  let f : E → ℕ × ℕ := fun e => if e = e₂ then endsOf G σ e₁ else endsOf G σ e
  have he₁ : e₁ ∈ L := hall e₁ hne
  let i := L.idxOf e₁
  have hi : i < L.length := List.idxOf_lt_length_of_mem he₁
  have hLi : L[i] = e₁ := List.getElem_idxOf hi
  let g' : GraphCode := ⟨Fintype.card V, L.map f⟩
  have hg' : g'.Valid := by
    rw [valid_iff_mem]
    intro p hp
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
    simp only [f, endsOf]
    split_ifs <;> exact ⟨(σ _).isLt, (σ _).isLt⟩
  have ho : (Op.parallel i).Fits g' := show i < (L.map f).length by simpa using hi
  refine reduces_of_op hc g' _ hg' ho (by simpa [g'] using hlen) ?_
  refine iso_of_list G σ (L ++ [e₂]) hnd' hall' f (fun e => ?_) _ rfl ?_ _
  · by_cases he : e = e₂
    · subst he
      simp only [f, ↓reduceIte, endsOf]
      rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [h1, h2]
      · right; rw [h1, h2]
    · simp [f, he, endsOf]
  · have hgetD : (L.map f).getD i (0, 0) = f e₁ := by
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, hLi]
    simp only [apply, addParallel, g', List.map_append, List.map_singleton]
    rw [hgetD]
    simp [f]

/-! ### Degrees -/

/-- The occurrences with an end at `x`. -/
noncomputable def incident (G : MultiGraph V E) (x : V) : Finset E :=
  open Classical in Finset.univ.filter fun e => G.src e = x ∨ G.dst e = x

omit [Fintype V] in
theorem mem_incident (G : MultiGraph V E) {x : V} {e : E} : e ∈ incident G x ↔ G.src e = x ∨ G.dst e = x := by
  classical
  simp [incident]

omit [Fintype V] in
/-- Without loops, no vertex is without occurrences in a connected multigraph with one. -/
theorem incident_nonempty (G : MultiGraph V E) (hc : MultiGraph.Connected G) (hloop : ∀ e, G.src e ≠ G.dst e)
    (e : E) (x : V) : (incident G x).Nonempty := by
  have key : ∀ y, y ≠ x → (incident G x).Nonempty := by
    intro y hy
    rcases Relation.ReflTransGen.cases_head (hc.2 x y) with h | ⟨c, hxc, _⟩
    · exact absurd h.symm hy
    · obtain ⟨d, hd⟩ := hxc
      refine ⟨d, (mem_incident G).mpr ?_⟩
      rcases hd with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
  by_cases hs : G.src e = x
  · exact key (G.dst e) (fun h => hloop e (hs.trans h.symm))
  · exact key (G.src e) hs

/-! ### A vertex of degree one -/

/-- A numbering of the vertices with `x` last. -/
noncomputable def lastNumbering (x : V) : V ≃ Fin (Fintype.card V) :=
  (Fintype.equivFin V).trans (Equiv.swap (Fintype.equivFin V x)
    ⟨Fintype.card V - 1, by have := (Fintype.equivFin V x).isLt; omega⟩)

theorem lastNumbering_self (x : V) : (lastNumbering x x).val = Fintype.card V - 1 := by
  simp [lastNumbering]

theorem lastNumbering_lt {x y : V} (hy : y ≠ x) : (lastNumbering x y).val < Fintype.card V - 1 := by
  have h1 := (lastNumbering x y).isLt
  have h2 : lastNumbering x y ≠ lastNumbering x x := fun h => hy ((lastNumbering x).injective h)
  have h3 := lastNumbering_self x
  have : (lastNumbering x y).val ≠ Fintype.card V - 1 := fun h => h2 (Fin.ext (h.trans h3.symm))
  omega

theorem reduces_of_pendant (hc : MultiGraph.Connected G) (x : V) (e₀ : E) (u : V) (hux : u ≠ x)
    (hends : (G.src e₀ = u ∧ G.dst e₀ = x) ∨ (G.src e₀ = x ∧ G.dst e₀ = u))
    (hother : ∀ e, e ≠ e₀ → G.src e ≠ x ∧ G.dst e ≠ x) : Reduces G := by
  classical
  let σ := lastNumbering x
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  obtain ⟨hnd, hnot, hall, hlen⟩ := erase_list e₀
  set L := (Finset.univ.erase e₀).toList
  obtain ⟨hnd', hall'⟩ := append_list hnd hnot hall
  let f : E → ℕ × ℕ := fun e => if e = e₀ then ((σ u).val, (σ x).val) else endsOf G σ e
  let g' : GraphCode := ⟨Fintype.card V - 1, L.map f⟩
  have hg' : g'.Valid := by
    rw [valid_iff_mem]
    intro p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    have hne : e ≠ e₀ := fun h => hnot (h ▸ he)
    simp only [f, hne, ↓reduceIte, endsOf]
    exact ⟨lastNumbering_lt (hother e hne).1, lastNumbering_lt (hother e hne).2⟩
  have ho : (Op.pendant (σ u).val).Fits g' := lastNumbering_lt hux
  refine reduces_of_op hc g' _ hg' ho (by simpa [g'] using hlen) ?_
  refine iso_of_list G σ (L ++ [e₀]) hnd' hall' f (fun e => ?_) _ ?_ ?_ _
  · by_cases he : e = e₀
    · subst he
      simp only [f, ↓reduceIte]
      rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [h1, h2]
      · right; rw [h1, h2]
    · simp [f, he, endsOf]
  · simp only [apply, addPendant, g']; omega
  · simp only [apply, addPendant, g', List.map_append, List.map_singleton]
    simp [f, σ, lastNumbering_self]

/-! ### A vertex of degree two -/

/-- An entry of a list after one entry is replaced: the new entry, or an entry at another
index. -/
theorem mem_set_cases {α : Type} {l : List α} {i : ℕ} {y p : α} (hp : p ∈ l.set i y) :
    p = y ∨ ∃ (k : ℕ) (hk : k < l.length), k ≠ i ∧ l[k] = p := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
  rw [List.getElem_set]
  split_ifs with h
  · exact Or.inl rfl
  · exact Or.inr ⟨k, by simpa using hk, Ne.symm h, rfl⟩

theorem reduces_of_degreeTwo (hc : MultiGraph.Connected G) (x : V) (e₁ e₂ : E) (hne : e₁ ≠ e₂)
    (a b : V) (hax : a ≠ x) (hbx : b ≠ x)
    (h₁ : (G.src e₁ = a ∧ G.dst e₁ = x) ∨ (G.src e₁ = x ∧ G.dst e₁ = a))
    (h₂ : (G.src e₂ = x ∧ G.dst e₂ = b) ∨ (G.src e₂ = b ∧ G.dst e₂ = x))
    (hother : ∀ e, e ≠ e₁ → e ≠ e₂ → G.src e ≠ x ∧ G.dst e ≠ x) : Reduces G := by
  classical
  let σ := lastNumbering x
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  obtain ⟨hnd, hnot, hall, hlen⟩ := erase_list e₂
  set L := (Finset.univ.erase e₂).toList
  obtain ⟨hnd', hall'⟩ := append_list hnd hnot hall
  let f : E → ℕ × ℕ := fun e =>
    if e = e₁ then ((σ a).val, (σ x).val)
    else if e = e₂ then ((σ x).val, (σ b).val) else endsOf G σ e
  have he₁ : e₁ ∈ L := hall e₁ hne
  let i := L.idxOf e₁
  have hi : i < L.length := List.idxOf_lt_length_of_mem he₁
  have hLi : L[i] = e₁ := List.getElem_idxOf hi
  let g' : GraphCode := ⟨Fintype.card V - 1, (L.map f).set i ((σ a).val, (σ b).val)⟩
  have hg' : g'.Valid := by
    rw [valid_iff_mem]
    intro p hp
    rcases mem_set_cases hp with rfl | ⟨k, hk, hki, rfl⟩
    · exact ⟨lastNumbering_lt hax, lastNumbering_lt hbx⟩
    · have hk' : k < L.length := by simpa using hk
      have hk1 : L[k] ≠ e₁ := by
        rw [← hLi]
        intro h
        exact hki ((List.Nodup.getElem_inj_iff hnd).mp h)
      have hk2 : L[k] ≠ e₂ := fun h => hnot (h ▸ List.getElem_mem hk')
      simp only [List.getElem_map, f, hk1, hk2, ↓reduceIte, endsOf]
      exact ⟨lastNumbering_lt (hother _ hk1 hk2).1, lastNumbering_lt (hother _ hk1 hk2).2⟩
  have ho : (Op.subdivide i).Fits g' :=
    show i < ((L.map f).set i ((σ a).val, (σ b).val)).length by simpa using hi
  refine reduces_of_op hc g' _ hg' ho (by simpa [g'] using hlen) ?_
  refine iso_of_list G σ (L ++ [e₂]) hnd' hall' f (fun e => ?_) _ ?_ ?_ _
  · by_cases he : e = e₁
    · subst he
      simp only [f, ↓reduceIte]
      rcases h₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [h1, h2]
      · right; rw [h1, h2]
    · by_cases he' : e = e₂
      · subst he'
        simp only [f, he, ↓reduceIte, ↓reduceIte]
        rcases h₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; rw [h1, h2]
        · right; rw [h1, h2]
      · simp [f, he, he', endsOf]
  · simp only [apply, subdivide, g']; omega
  · have hlenm : i < (L.map f).length := by simpa using hi
    have hgetD : ((L.map f).set i ((σ a).val, (σ b).val)).getD i (0, 0) =
        ((σ a).val, (σ b).val) := by
      rw [List.getD_eq_getElem _ _ (by simpa using hi)]
      simp
    have hfi : (L.map f)[i] = ((σ a).val, Fintype.card V - 1) := by
      rw [List.getElem_map, hLi]
      simp [f, σ, lastNumbering_self]
    simp only [apply, subdivide, g', hgetD, List.set_set, List.map_append, List.map_singleton]
    have : (L.map f).set i ((σ a).val, Fintype.card V - 1) = L.map f := by
      rw [← hfi, List.set_getElem_self]
    rw [this]
    simp [f, Ne.symm hne, σ, lastNumbering_self]

/-! ### A core -/

theorem length_filter_map {L : List E} (hnd : L.Nodup) (hall : ∀ e, e ∈ L) (f : E → ℕ × ℕ)
    (p : ℕ × ℕ → Bool) :
    ((L.map f).filter p).length = (Finset.univ.filter fun e => p (f e) = true).card := by
  classical
  rw [List.filter_map, List.length_map, ← List.toFinset_card_of_nodup (hnd.filter _),
    List.toFinset_filter]
  congr 1
  ext e
  simp [hall e]

theorem reduces_of_core (hloop : ∀ e, G.src e ≠ G.dst e)
    (hpar : ∀ e₁ e₂, e₁ ≠ e₂ → ¬ ((G.src e₂ = G.src e₁ ∧ G.dst e₂ = G.dst e₁) ∨
      (G.src e₂ = G.dst e₁ ∧ G.dst e₂ = G.src e₁)))
    (hdeg : ∀ x, 3 ≤ (incident G x).card) : Reduces G := by
  classical
  let σ := Fintype.equivFin V
  let L := (Finset.univ : Finset E).toList
  have hnd : L.Nodup := Finset.nodup_toList _
  have hall : ∀ e, e ∈ L := fun e => Finset.mem_toList.mpr (Finset.mem_univ e)
  let g : GraphCode := ⟨Fintype.card V, L.map (endsOf G σ)⟩
  have hg : g.Valid := by
    rw [valid_iff_mem]
    intro p hp
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨(σ _).isLt, (σ _).isLt⟩
  refine ⟨g, hg, by simp [g, L], iso_of_list G σ L hnd hall (endsOf G σ) (fun e => Or.inl rfl)
    g rfl rfl hg, Or.inl ⟨?_, ?_, ?_⟩⟩
  · intro p hp
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
    intro h
    exact hloop e (σ.injective (Fin.ext h))
  · simp only [g, List.map_map]
    refine hnd.map_on ?_
    intro e₁ _ e₂ _ h
    by_contra hne
    simp only [Function.comp, endsOf, Prod.mk.injEq] at h
    have hv : ((σ (G.src e₂)).val = (σ (G.src e₁)).val ∧ (σ (G.dst e₂)).val = (σ (G.dst e₁)).val) ∨
        ((σ (G.src e₂)).val = (σ (G.dst e₁)).val ∧ (σ (G.dst e₂)).val = (σ (G.src e₁)).val) := by
      omega
    apply hpar e₁ e₂ hne
    rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨σ.injective (Fin.ext h1), σ.injective (Fin.ext h2)⟩
    · exact Or.inr ⟨σ.injective (Fin.ext h1), σ.injective (Fin.ext h2)⟩
  · intro v hv
    let x := σ.symm ⟨v, hv⟩
    have hsrc : ∀ e, ((σ (G.src e)).val = v) ↔ G.src e = x := fun e => by
      constructor
      · intro h; rw [Equiv.eq_symm_apply]; exact Fin.ext h
      · intro h; rw [h]; simp [x]
    have hdst : ∀ e, ((σ (G.dst e)).val = v) ↔ G.dst e = x := fun e => by
      constructor
      · intro h; rw [Equiv.eq_symm_apply]; exact Fin.ext h
      · intro h; rw [h]; simp [x]
    simp only [g]
    rw [length_filter_map hnd hall, length_filter_map hnd hall]
    have hdisj : Disjoint (Finset.univ.filter fun e => decide ((endsOf G σ e).1 = v) = true)
        (Finset.univ.filter fun e => decide ((endsOf G σ e).2 = v) = true) := by
      rw [Finset.disjoint_filter]
      intro e _ h1 h2
      simp only [endsOf] at h1 h2
      exact hloop e (((hsrc e).mp (of_decide_eq_true h1)).trans ((hdst e).mp (of_decide_eq_true h2)).symm)
    rw [← Finset.card_union_of_disjoint hdisj]
    refine le_trans (hdeg x) (le_of_eq (congrArg Finset.card ?_))
    ext e
    simp only [mem_incident, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      endsOf, decide_eq_true_eq, hsrc, hdst]

end Reduction

/-- **Every connected multigraph reduces** (Section 50.4): it is a core, or it arises by one of
the four operations from a connected multigraph with one edge occurrence fewer. -/
theorem reduction : ReductionStatement := by
  intro V E _ _ G hc hE
  classical
  obtain ⟨e⟩ : Nonempty E := Fintype.card_pos_iff.mp hE
  show Reduces G
  by_cases hloop : ∃ e₀, G.src e₀ = G.dst e₀
  · obtain ⟨e₀, he₀⟩ := hloop
    exact reduces_of_loop hc e₀ he₀
  push Not at hloop
  by_cases hpar : ∃ e₁ e₂, e₁ ≠ e₂ ∧ ((G.src e₂ = G.src e₁ ∧ G.dst e₂ = G.dst e₁) ∨
      (G.src e₂ = G.dst e₁ ∧ G.dst e₂ = G.src e₁))
  · obtain ⟨e₁, e₂, hne, hp⟩ := hpar
    exact reduces_of_parallel hc e₁ e₂ hne hp
  have hpar' : ∀ e₁ e₂, e₁ ≠ e₂ → ¬ ((G.src e₂ = G.src e₁ ∧ G.dst e₂ = G.dst e₁) ∨
      (G.src e₂ = G.dst e₁ ∧ G.dst e₂ = G.src e₁)) := fun e₁ e₂ hne hp => hpar ⟨e₁, e₂, hne, hp⟩
  by_cases hsmall : ∃ x, (incident G x).card ≤ 2
  · obtain ⟨x, hx⟩ := hsmall
    have hpos := (incident_nonempty G hc hloop e x).card_pos
    -- the other end of an occurrence at `x`
    have other : ∀ d ∈ incident G x, ∃ u, u ≠ x ∧
        ((G.src d = u ∧ G.dst d = x) ∨ (G.src d = x ∧ G.dst d = u)) := by
      intro d hd
      rcases (mem_incident G).mp hd with h | h
      · exact ⟨G.dst d, fun h' => hloop d (h.trans h'.symm), Or.inr ⟨h, rfl⟩⟩
      · exact ⟨G.src d, fun h' => hloop d (h'.trans h.symm), Or.inl ⟨rfl, h⟩⟩
    have hout : ∀ d, d ∉ incident G x → G.src d ≠ x ∧ G.dst d ≠ x := fun d hd =>
      ⟨fun h => hd ((mem_incident G).mpr (Or.inl h)), fun h => hd ((mem_incident G).mpr (Or.inr h))⟩
    rcases (show (incident G x).card = 1 ∨ (incident G x).card = 2 by omega) with h1 | h2
    · obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp h1
      obtain ⟨u, hux, hends⟩ := other e₀ (by rw [he₀]; exact Finset.mem_singleton_self _)
      refine reduces_of_pendant hc x e₀ u hux hends (fun d hd => hout d ?_)
      rw [he₀]; simpa using hd
    · obtain ⟨e₁, e₂, hne, he⟩ := Finset.card_eq_two.mp h2
      obtain ⟨a, hax, ha⟩ := other e₁ (by rw [he]; simp)
      obtain ⟨b, hbx, hb⟩ := other e₂ (by rw [he]; simp)
      refine reduces_of_degreeTwo hc x e₁ e₂ hne a b hax hbx ha ?_
        (fun d hd1 hd2 => hout d (by rw [he]; simp [hd1, hd2]))
      rcases hb with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inr ⟨h3, h4⟩
      · exact Or.inl ⟨h3, h4⟩
  · push Not at hsmall
    exact reduces_of_core hloop hpar' (fun x => hsmall x)

end SymPlGH.Paper.Census
