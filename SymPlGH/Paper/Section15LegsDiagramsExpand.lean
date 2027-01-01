module

public import SymPlGH.Paper.Section15LegsDiagramsBuild

/-!
# Parallel and subdivided copies of the edges of a drawn graph

* `MultiGraph.subdivParallel`, `OrderedPortDrawing.subdivParallel`: next to every edge of a graph
  drawn with ordered terminals, `k` parallel copies with a midpoint each;
* `MultiGraph.expand`, `OrderedPortDrawing.nonempty_expand`: every edge and every half of a copy
  is then repeated a given number of times;
* `LegBuild.nonempty_drawn`: a graph drawn with ordered terminals whose edges, read as pairs of a
  left and a right vertex, are the members of a list, is a drawing of the graph of that list.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph unitInterval

variable {V E : Type} {n : ℕ}

/-- Next to every edge, `k` parallel copies with a midpoint each: the edges are the old edges and
the two halves of every copy. -/
def _root_.PlanarHom.MultiGraph.subdivParallel (G : MultiGraph V E) (k : ℕ) :
    MultiGraph (V ⊕ E × Fin k) (E ⊕ (E × Fin k) × Bool) where
  src := Sum.elim (fun d => .inl (G.src d)) (fun p => if p.2 then .inr p.1 else .inl (G.src p.1.1))
  dst := Sum.elim (fun d => .inl (G.dst d)) (fun p => if p.2 then .inl (G.dst p.1.1) else .inr p.1)

/-- The copy of an edge that is kept, among `k + 1` parallel copies. -/
def keptCopy (k : ℕ) (d : E) : (_ : E) × Fin (k + 1) := ⟨d, Fin.last k⟩

/-- The copies of an edge that receive a midpoint. -/
def slotCopy (k : ℕ) (x : E × Fin k) : (_ : E) × Fin (k + 1) := ⟨x.1, x.2.castSucc⟩

theorem slotCopy_injective (k : ℕ) : Function.Injective (slotCopy (E := E) k) := by
  rintro ⟨d, j⟩ ⟨d', j'⟩ h
  simp only [slotCopy, Sigma.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  rw [Fin.castSucc_inj.mp (eq_of_heq h2)]

theorem keptCopy_ne_slotCopy (k : ℕ) (d : E) (x : E × Fin k) : keptCopy k d ≠ slotCopy k x := by
  intro h
  simp only [keptCopy, slotCopy, Sigma.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  exact (Fin.castSucc_lt_last x.2).ne (eq_of_heq h2).symm

/-- A graph drawn with ordered terminals has such a drawing with `k` parallel subdivided copies
next to every edge. -/
theorem OrderedPortDrawing.nonempty_subdivParallel [Finite V] [Finite E] {G : MultiGraph V E}
    {ports : Fin n ↪ V} (D : OrderedPortDrawing G ports) (k : ℕ) :
    Nonempty (OrderedPortDrawing (G.subdivParallel k) (ports.trans ⟨Sum.inl, Sum.inl_injective⟩)) := by
  obtain ⟨out, same, inside⟩ :=
    D.drawing.exists_replicateDrawing_upperHalfPlane D.nonnegative D.curves (fun _ => k + 1)
  refine ⟨{
    drawing :=
      { point := Sum.elim out.point (fun x => out.curve (slotCopy k x) PlaneDrawing.half)
        point_injective := by
          rintro (v | x) (w | y) h
          · exact congrArg Sum.inl (out.point_injective h)
          · exact (out.interior_avoids (slotCopy k y) _ PlaneDrawing.half_inside v h.symm).elim
          · exact (out.interior_avoids (slotCopy k x) _ PlaneDrawing.half_inside w h).elim
          · exact congrArg Sum.inr (slotCopy_injective k (out.interior_injective _ _ _ _
              PlaneDrawing.half_inside PlaneDrawing.half_inside h).1)
        curve := Sum.elim (fun d => out.curve (keptCopy k d))
          (fun p => (out.curve (slotCopy k p.1)).comp (PlaneDrawing.halfParameter p.2))
        curve_zero := by
          rintro (d | ⟨x, b⟩)
          · exact out.curve_zero (keptCopy k d)
          · cases b
            · simp only [MultiGraph.subdivParallel, Sum.elim_inr, Bool.false_eq_true, ite_false, ContinuousMap.comp_apply,
                PlaneDrawing.halfParameter_false_zero]
              exact out.curve_zero (slotCopy k x)
            · simp [MultiGraph.subdivParallel]
        curve_one := by
          rintro (d | ⟨x, b⟩)
          · exact out.curve_one (keptCopy k d)
          · cases b
            · simp [MultiGraph.subdivParallel]
            · simp only [MultiGraph.subdivParallel, Sum.elim_inr, ite_true, ContinuousMap.comp_apply,
                PlaneDrawing.halfParameter_true_one]
              exact out.curve_one (slotCopy k x)
        interior_injective := by
          rintro (d | ⟨x, b⟩) (d' | ⟨y, b'⟩) s t hs ht h
          · obtain ⟨h1, h2⟩ := out.interior_injective _ _ s t hs ht h
            simp only [keptCopy, Sigma.mk.injEq] at h1
            exact ⟨congrArg Sum.inl h1.1, h2⟩
          · exact (keptCopy_ne_slotCopy k d y (out.interior_injective _ _ s _ hs
              (PlaneDrawing.halfParameter_inside b' ht) h).1).elim
          · exact (keptCopy_ne_slotCopy k d' x (out.interior_injective _ _ _ t
              (PlaneDrawing.halfParameter_inside b hs) ht h).1.symm).elim
          · obtain ⟨h1, h2⟩ := out.interior_injective _ _ _ _
              (PlaneDrawing.halfParameter_inside b hs) (PlaneDrawing.halfParameter_inside b' ht) h
            obtain ⟨rfl, rfl⟩ := PlaneDrawing.halfParameter_injective hs ht h2
            obtain rfl : x = y := slotCopy_injective k h1
            exact ⟨rfl, rfl⟩
        interior_avoids := by
          rintro (d | ⟨x, b⟩) t ht (v | y) h
          · exact out.interior_avoids _ t ht v h
          · exact keptCopy_ne_slotCopy k d y (out.interior_injective _ _ t _ ht PlaneDrawing.half_inside h).1
          · exact out.interior_avoids _ _ (PlaneDrawing.halfParameter_inside b ht) v h
          · exact PlaneDrawing.halfParameter_ne_half b ht (out.interior_injective _ _ _ _
              (PlaneDrawing.halfParameter_inside b ht) PlaneDrawing.half_inside h).2 }
    nonnegative := by
      rintro (v | x)
      · change 0 ≤ (out.point v).2
        rw [same]
        exact D.nonnegative v
      · exact (inside _ _ PlaneDrawing.half_inside).le
    curves := by
      rintro (d | ⟨x, b⟩) t ht
      · exact inside _ t ht
      · exact inside _ _ (PlaneDrawing.halfParameter_inside b ht)
    axis := fun i => by
      change (out.point (ports i)).2 = 0
      rw [same]
      exact D.axis i
    order := by
      change StrictMono fun i => (out.point (ports i)).1
      rw [same]
      exact D.order }⟩

/-- Every edge and every half of a parallel copy is repeated a given number of times. -/
def _root_.PlanarHom.MultiGraph.expand (G : MultiGraph V E) (k : ℕ) (mult : E ⊕ (E × Fin k) × Bool → ℕ) :
    MultiGraph (V ⊕ E × Fin k) ((y : E ⊕ (E × Fin k) × Bool) × Fin (mult y)) :=
  (G.subdivParallel k).replicateOccurrences mult

theorem OrderedPortDrawing.nonempty_expand [Finite V] [Finite E] {G : MultiGraph V E}
    {ports : Fin n ↪ V} (D : OrderedPortDrawing G ports) (k : ℕ) (mult : E ⊕ (E × Fin k) × Bool → ℕ) :
    Nonempty (OrderedPortDrawing (G.expand k mult) (ports.trans ⟨Sum.inl, Sum.inl_injective⟩)) := by
  obtain ⟨D1⟩ := D.nonempty_subdivParallel k
  obtain ⟨out, same, inside⟩ := D1.drawing.exists_replicateDrawing_upperHalfPlane D1.nonnegative D1.curves mult
  exact ⟨⟨out, fun v => by rw [same]; exact D1.nonnegative v, inside,
    fun i => by rw [same]; exact D1.axis i, by rw [same]; exact D1.order⟩⟩

/-- Reversing some edges of a graph drawn with ordered terminals. -/
def OrderedPortDrawing.reverseWhere {G : MultiGraph V E} {ports : Fin n ↪ V} (D : OrderedPortDrawing G ports)
    (flip : E → Bool) : OrderedPortDrawing (G.reverseWhere flip) ports where
  drawing := D.drawing.reverseWhere flip
  nonnegative := D.nonnegative
  curves e t ht := D.curves e _ (PlaneDrawing.selectedParameter_inside (flip e) t ht)
  axis := D.axis
  order := D.order

end SymPlGH

namespace SymPlGH.TwoSorted.LegBuild

open SymPlGH PlanarHom PlanarHom.MultiGraph
open scoped Classical BigOperators

/-- A finite family with the members of a list, counted with repetition, is numbered by the
places of the list. -/
theorem exists_equiv_of_map_eq {X α : Type} [Fintype X] (pair : X → α) (L : List α)
    (h : (Finset.univ : Finset X).val.map pair = (L : Multiset α)) :
    ∃ ψ : X ≃ Fin L.length, ∀ x, L.get (ψ x) = pair x := by
  have hL : (Finset.univ : Finset (Fin L.length)).val.map L.get = (L : Multiset α) := by
    rw [Fin.univ_val_map, List.ofFn_get]
  have card (a : α) : Fintype.card {x : X // pair x = a} = Fintype.card {k : Fin L.length // L.get k = a} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have c1 := Multiset.count_map (f := pair) (s := (Finset.univ : Finset X).val) (b := a)
    have c2 := Multiset.count_map (f := L.get) (s := (Finset.univ : Finset (Fin L.length)).val) (b := a)
    rw [h] at c1
    rw [hL] at c2
    have e1 : (Finset.univ.filter fun x : X => pair x = a).card =
        Multiset.card ((Finset.univ : Finset X).val.filter fun x => a = pair x) := by
      rw [← Finset.filter_val]
      exact congrArg Finset.card (Finset.filter_congr fun x _ => eq_comm)
    have e2 : (Finset.univ.filter fun k : Fin L.length => L.get k = a).card =
        Multiset.card ((Finset.univ : Finset (Fin L.length)).val.filter fun k => a = L.get k) := by
      rw [← Finset.filter_val]
      exact congrArg Finset.card (Finset.filter_congr fun x _ => eq_comm)
    rw [e1, e2, ← c1, ← c2]
  let fibre (a : α) : {x : X // pair x = a} ≃ {k : Fin L.length // L.get k = a} :=
    Fintype.equivOfCardEq (card a)
  refine ⟨(Equiv.sigmaFiberEquiv pair).symm.trans
    ((Equiv.sigmaCongrRight fibre).trans (Equiv.sigmaFiberEquiv L.get)), fun x => ?_⟩
  exact ((fibre (pair x)) ⟨x, rfl⟩).2

variable {V E LV RV : Type} [Fintype E] {n : ℕ}

/-- **A drawing of the graph of a list of edges.** A graph drawn with ordered terminals, with a
numbering of its vertices as left and right vertices, in which every edge joins a left and a right
vertex, and whose edges, as pairs of a left and a right vertex, are the members of the list,
gives a drawing of the graph of the list with the same terminals. -/
theorem nonempty_drawn {H : MultiGraph V E} {ports : Fin n ↪ V} (D : OrderedPortDrawing H ports)
    (ν : V ≃ LV ⊕ RV) (pair : E → LV × RV)
    (ends : ∀ x, (ν (H.src x) = .inl (pair x).1 ∧ ν (H.dst x) = .inr (pair x).2) ∨
      (ν (H.dst x) = .inl (pair x).1 ∧ ν (H.src x) = .inr (pair x).2))
    (L : List (LV × RV)) (same : (Finset.univ : Finset E).val.map pair = (L : Multiset (LV × RV))) :
    Nonempty (OrderedPortDrawing (listGraph L) (ports.trans ν.toEmbedding)) := by
  obtain ⟨ψ, hψ⟩ := exists_equiv_of_map_eq pair L same
  let flip (x : E) : Bool := decide (ν (H.src x) ≠ .inl (pair x).1)
  let inc : IncidenceEquiv (H.reverseWhere flip) (listGraph L) :=
    { vertex := ν
      edge := ψ
      src_eq := fun x => by
        change Sum.inl (L.get (ψ x)).1 = ν (if flip x then H.dst x else H.src x)
        rw [hψ]
        rcases ends x with ⟨h1, _⟩ | ⟨h1, h2⟩
        · have : flip x = false := by simp [flip, h1]
          rw [this]
          exact h1.symm
        · have : flip x = true := by simp [flip, h2]
          rw [this]
          exact h1.symm
      dst_eq := fun x => by
        change Sum.inr (L.get (ψ x)).2 = ν (if flip x then H.src x else H.dst x)
        rw [hψ]
        rcases ends x with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have : flip x = false := by simp [flip, h1]
          rw [this]
          exact h2.symm
        · have : flip x = true := by simp [flip, h2]
          rw [this]
          exact h2.symm }
  exact ⟨(D.reverseWhere flip).transport inc⟩

/-- The members of a family in which each index is repeated a given number of times. -/
theorem map_sigma_fin {Y α : Type} [Fintype Y] (mult : Y → ℕ) (f : Y → α) :
    (Finset.univ : Finset ((y : Y) × Fin (mult y))).val.map (fun p => f p.1) =
      ∑ y, mult y • ({f y} : Multiset α) := by
  have h1 : (Finset.univ : Finset ((y : Y) × Fin (mult y))).val.map (fun p => f p.1) =
      ∑ p : (y : Y) × Fin (mult y), ({f p.1} : Multiset α) := by
    calc (Finset.univ : Finset ((y : Y) × Fin (mult y))).val.map (fun p => f p.1)
        = (∑ a : (y : Y) × Fin (mult y), ({a} : Multiset _)).map (fun p => f p.1) := by
          rw [Finset.sum_multiset_singleton]
      _ = ∑ a : (y : Y) × Fin (mult y), (({a} : Multiset _).map fun p => f p.1) :=
          map_sum (Multiset.mapAddMonoidHom fun p : (y : Y) × Fin (mult y) => f p.1) _ _
      _ = _ := by simp
  rw [h1, Fintype.sum_sigma]
  simp

end SymPlGH.TwoSorted.LegBuild
