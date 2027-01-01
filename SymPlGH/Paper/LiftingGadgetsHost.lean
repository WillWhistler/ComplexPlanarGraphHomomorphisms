module

public import SymPlGH.Paper.LiftingGadgetsHub

/-!
# Attaching rooted pieces at the inner vertices of a host gadget (Lemma 11.5)

A *rooted piece* of a side `s` (`RootedPiece`) is a drawn rooted graph whose edges join the two
sides, the root of side `s`; its value at the index of the root (`RootedPiece.occurrenceValue`) is the rooted
value with the moments of the degrees of its new vertices as weights.

`exists_attachPieces`: attaching one piece at an inner vertex `v` for each entry `(v, d)` of a list
gives a drawn gadget with the same terminals, whose value on twin classes with weights `h` at the old
vertices is the sum over the indices `β` of the old inner vertices of `∏ h_v(β_v)`, of the values of
the pieces at `β_v`, and of the entries on the old edges; the old inner vertices gain the root
degrees of their pieces, and every new vertex carries the moment of its degree.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement
open scoped BigOperators Classical

namespace TwinnedHadamardBlock

variable {l r : ℕ} {Ψ : Fin l → Fin r → Qbar} (T : TwinnedHadamardBlock Ψ)

/-- **A rooted piece** of the side `s`: a rooted graph drawn in the upper half-plane with its root on
the axis, whose edges join the two sides, the root on the side `s`. -/
structure RootedPiece (s : Fin 2) where
  W : Type
  F : Type
  [fW : Fintype W]
  [fF : Fintype F]
  graph : MultiGraph (PUnit.{1} ⊕ W) F
  sort : W → Fin 2
  drawing : Nonempty (SymPlGH.OrderedBoundaryDrawing (SymPlGH.rootedPortGraph (toLibGraph graph)))
  bipartite : ∀ f, Sum.elim (fun _ => s) sort (graph.src f) ≠ Sum.elim (fun _ => s) sort (graph.dst f)

attribute [instance] RootedPiece.fW RootedPiece.fF

namespace RootedPiece

variable {T} {s : Fin 2} (P : RootedPiece s)

/-- The moments of the degrees of the new vertices of a piece. -/
def weights (T : TwinnedHadamardBlock Ψ) : P.W → Fin T.order → Qbar :=
  fun w i => T.sideMoment (P.sort w) i (vertexDegree P.graph (.inr w))

/-- **The value of a piece** at the index `b` of its root. -/
def occurrenceValue (T : TwinnedHadamardBlock Ψ) (b : Fin T.order) : Qbar :=
  sidedRootValue T.core P.graph s P.sort (P.weights T) b

/-- The degree of the root of a piece. -/
def rootDegree : ℕ := vertexDegree P.graph (.inl PUnit.unit)

end RootedPiece

/-- The weights at the vertices of a grown host: `h` at the images of the old inner vertices, `ν`
elsewhere. -/
def hostWeights {V Vc : Type} (ι : V → Vc) (h : V → Fin T.order → Qbar) (ν : Vc → Fin T.order → Qbar) :
    Vc → Fin T.order → Qbar :=
  fun x => if hx : ∃ v, ι v = x then h hx.choose else ν x

theorem hostWeights_image {V Vc : Type} {ι : V → Vc} (inj : Function.Injective ι)
    (h : V → Fin T.order → Qbar) (ν : Vc → Fin T.order → Qbar) (v : V) :
    T.hostWeights ι h ν (ι v) = h v := by
  have hx : ∃ v', ι v' = ι v := ⟨v, rfl⟩
  unfold hostWeights
  rw [dite_eq_left_of_eq_true (eq_true hx), inj hx.choose_spec]

theorem hostWeights_not_image {V Vc : Type} (ι : V → Vc) (h : V → Fin T.order → Qbar)
    (ν : Vc → Fin T.order → Qbar) {x : Vc} (hx : ¬ ∃ v, ι v = x) :
    T.hostWeights ι h ν x = ν x := by
  unfold hostWeights; rw [dite_eq_right_of_eq_false (eq_false hx)]

/-- The product over the entries `(v', d)` of a list at the vertex `v` of the values of the pieces. -/
def entryFactor {V : Type} [DecidableEq V] (piece : ∀ s : Fin 2, ℕ → RootedPiece s)
    (side : V → Fin 2) (L : List (V × ℕ)) (v : V) (b : Fin T.order) : Qbar :=
  ((L.filter fun p => p.1 = v).map fun p => (piece (side v) p.2).occurrenceValue T b).prod

/-- The sum of the root degrees of the pieces of the entries at `v`. -/
def entryDegree {V : Type} [DecidableEq V] (piece : ∀ s : Fin 2, ℕ → RootedPiece s)
    (side : V → Fin 2) (L : List (V × ℕ)) (v : V) : ℕ :=
  ((L.filter fun p => p.1 = v).map fun p => (piece (side v) p.2).rootDegree).sum

/-- **Attaching the pieces of a list of entries.** -/
theorem exists_attachPieces {k : ℕ} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : MultiGraph (Fin k ⊕ V) E) (sort : Fin k ⊕ V → Fin 2) (draw : Nonempty (TerminalDrawing G))
    (bip : ∀ e, sort (G.src e) ≠ sort (G.dst e)) (piece : ∀ s : Fin 2, ℕ → RootedPiece s)
    (L : List (V × ℕ)) :
    ∃ (Vc Ec : Type) (_ : Fintype Vc) (_ : Fintype Ec) (Gc : MultiGraph (Fin k ⊕ Vc) Ec)
      (sortc : Fin k ⊕ Vc → Fin 2) (ι : V → Vc) (ν : Vc → Fin T.order → Qbar),
      Nonempty (TerminalDrawing Gc) ∧ Function.Injective ι ∧
      (∀ i, sortc (.inl i) = sort (.inl i)) ∧ (∀ v, sortc (.inr (ι v)) = sort (.inr v)) ∧
      (∀ e, sortc (Gc.src e) ≠ sortc (Gc.dst e)) ∧
      (∀ i, vertexDegree Gc (.inl i) = vertexDegree G (.inl i)) ∧
      (∀ v, vertexDegree Gc (.inr (ι v)) =
        vertexDegree G (.inr v) + entryDegree piece (fun v => sort (.inr v)) L v) ∧
      (∀ x, (¬ ∃ v, ι v = x) → ν x = fun i => T.sideMoment (sortc (.inr x)) i (vertexDegree Gc (.inr x))) ∧
      ∀ (h : V → Fin T.order → Qbar) (αT : Fin k → Fin T.order),
        gadgetInstanceValue T.core Gc sortc (T.hostWeights ι h ν) αT =
          ∑ β : V → Fin T.order, (∏ v, h v (β v) *
              T.entryFactor piece (fun v => sort (.inr v)) L v (β v)) *
            ∏ e, readSides T.core (sort (G.src e)) (sort (G.dst e)) (Sum.elim αT β (G.src e))
              (Sum.elim αT β (G.dst e)) := by
  induction L using List.reverseRecOn with
  | nil =>
    refine ⟨V, E, inferInstance, inferInstance, G, sort, id, fun _ _ => 0, draw, Function.injective_id,
      fun _ => rfl, fun _ => rfl, bip, fun _ => rfl, fun v => ?_, fun x hx => absurd ⟨x, rfl⟩ hx,
      fun h αT => ?_⟩
    · simp [entryDegree]
    · unfold gadgetInstanceValue
      refine Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun β _ => ?_
      congr 1
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [show T.hostWeights id h (fun _ _ => 0) v = h v from
        T.hostWeights_image Function.injective_id h _ v]
      simp [entryFactor]
  | append_singleton L p ih =>
    obtain ⟨Vc, Ec, iVc, iEc, Gc, sortc, ι, ν, drawc, inj, sideT, sideV, bipc, degT, degV, newW, val⟩ := ih
    obtain ⟨v₀, d⟩ := p
    let P := piece (sort (.inr v₀)) d
    refine ⟨Vc ⊕ P.W, Ec ⊕ P.F, inferInstance, inferInstance, attachAt Gc (.inr (ι v₀)) P.graph,
      attachSort sortc P.sort, fun v => .inl (ι v), Sum.elim ν (P.weights T),
      attachAt_drawing Gc _ P.graph drawc P.drawing, fun a b hab => inj (Sum.inl_injective hab),
      fun i => sideT i, fun v => sideV v, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (e | f)
      · simp only [attachAt, Sum.elim_inl, attachSort_hostVertex]
        exact bipc e
      · simp only [attachAt, Sum.elim_inr, attachSort_rootedVertex]
        have := P.bipartite f
        rwa [show sortc (.inr (ι v₀)) = sort (.inr v₀) from sideV v₀]
    · intro i
      rw [vertexDegree_attachAt_terminal, degT i, ite_eq_right (by simp), add_zero]
    · intro v
      rw [vertexDegree_attachAt_inner, degV v]
      by_cases hv : v = v₀
      · subst hv
        rw [ite_eq_left rfl]
        simp only [entryDegree, List.filter_append, List.map_append, List.sum_append]
        simp [RootedPiece.rootDegree, P]
        ring
      · rw [ite_eq_right (fun h => hv (inj (Sum.inr_injective h)).symm)]
        simp [entryDegree, List.filter_append, Ne.symm hv]
    · rintro (x | w) hx
      · have hx' : ¬ ∃ v, ι v = x := fun ⟨v, hv⟩ => hx ⟨v, congrArg Sum.inl hv⟩
        rw [Sum.elim_inl, newW x hx']
        funext i
        show _ = T.sideMoment (sortc (.inr x)) i _
        rw [vertexDegree_attachAt_inner, ite_eq_right]
        · rfl
        · intro h; exact hx' ⟨v₀, Sum.inr_injective h⟩
      · funext i
        show P.weights T w i = T.sideMoment (P.sort w) i _
        rw [vertexDegree_attachAt_rooted]; rfl
    · intro h αT
      have hw : T.hostWeights (fun v => (Sum.inl (ι v) : Vc ⊕ P.W)) h (Sum.elim ν (P.weights T)) =
          Sum.elim (T.hostWeights ι h ν) (P.weights T) := by
        funext x
        rcases x with x | w
        · by_cases hx : ∃ v, ι v = x
          · obtain ⟨v, rfl⟩ := hx
            rw [T.hostWeights_image (fun a b hab => inj (Sum.inl_injective hab)) h _ v, Sum.elim_inl,
              T.hostWeights_image inj]
          · rw [T.hostWeights_not_image _ h _ (fun ⟨v, hv⟩ => hx ⟨v, Sum.inl_injective hv⟩),
              Sum.elim_inl, Sum.elim_inl, T.hostWeights_not_image _ h _ hx]
        · rw [T.hostWeights_not_image _ h _ (fun ⟨v, hv⟩ => Sum.inl_ne_inr hv), Sum.elim_inr, Sum.elim_inr]
      rw [hw, gadgetInstanceValue_attachAt, sideV v₀]
      let h' : V → Fin T.order → Qbar := fun v i => h v i * if v = v₀ then P.occurrenceValue T i else 1
      have key := val h' αT
      have lhs : ∀ βc : Vc → Fin T.order,
          (∏ x, T.hostWeights ι h ν x (βc x)) * P.occurrenceValue T (βc (ι v₀)) =
            ∏ x, T.hostWeights ι h' ν x (βc x) := by
        intro βc
        have split : ∀ x, T.hostWeights ι h' ν x (βc x) =
            T.hostWeights ι h ν x (βc x) * if x = ι v₀ then P.occurrenceValue T (βc x) else 1 := by
          intro x
          by_cases hx : ∃ v, ι v = x
          · obtain ⟨v, rfl⟩ := hx
            rw [T.hostWeights_image inj, T.hostWeights_image inj]
            simp only [h', inj.eq_iff]
          · rw [T.hostWeights_not_image _ _ _ hx, T.hostWeights_not_image _ _ _ hx,
              ite_eq_right (fun h => hx ⟨v₀, h.symm⟩), mul_one]
        simp only [split, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
      have : gadgetInstanceValue T.core Gc sortc (T.hostWeights ι h' ν) αT =
          ∑ βc : Vc → Fin T.order, (∏ x, T.hostWeights ι h ν x (βc x)) *
            P.occurrenceValue T (Sum.elim αT βc (.inr (ι v₀))) *
            ∏ e, readSides T.core (sortc (Gc.src e)) (sortc (Gc.dst e)) (Sum.elim αT βc (Gc.src e))
              (Sum.elim αT βc (Gc.dst e)) := by
        unfold gadgetInstanceValue
        refine Finset.sum_congr rfl fun βc _ => ?_
        rw [← lhs]; rfl
      rw [show (∑ βc : Vc → Fin T.order, (∏ x, T.hostWeights ι h ν x (βc x)) *
          sidedRootValue T.core P.graph (sort (.inr v₀)) P.sort (P.weights T) (Sum.elim αT βc (.inr (ι v₀))) *
          ∏ e, readSides T.core (sortc (Gc.src e)) (sortc (Gc.dst e)) (Sum.elim αT βc (Gc.src e))
            (Sum.elim αT βc (Gc.dst e))) =
          gadgetInstanceValue T.core Gc sortc (T.hostWeights ι h' ν) αT from this.symm, key]
      refine Finset.sum_congr rfl fun β _ => ?_
      congr 1
      refine Finset.prod_congr rfl fun v _ => ?_
      simp only [h', entryFactor, List.filter_append, List.map_append, List.prod_append]
      by_cases hv : v = v₀
      · subst hv; simp [P]; ring
      · simp [hv, Ne.symm hv]

end TwinnedHadamardBlock

end SymPlGH.Paper
