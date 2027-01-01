module

public import SymPlGH.Paper.Census.AssemblyInterfaces
public import SymPlGH.Paper.Census.LoopPendantParities
public import SymPlGH.Statement.PlaneGraphRelabel
public import SymPlGH.Statement.PlaneGraphEdgewiseReverse

/-!
# Invariants of an isomorphism of multigraphs

Section 50.4. An isomorphism of multigraphs is symmetric and transitive, and keeps a plane
drawing, connectivity, the two parities and the value of `C₈`. Each edge occurrence goes to an
edge occurrence with the image ends, in one of the two orders; every quantity below is
symmetric in the two ends of an edge occurrence.
-/

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.OrderEight SymPlGH.Paper.Example

section Iso

variable {V E W F : Type}

theorem MultiGraph.Iso.symm {G : MultiGraph V E} {H : MultiGraph W F} (hi : MultiGraph.Iso G H) :
    MultiGraph.Iso H G := by
  obtain ⟨v, e, he⟩ := hi
  refine ⟨v.symm, e.symm, fun y => ?_⟩
  have hy := he (e.symm y)
  rw [Equiv.apply_symm_apply] at hy
  rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; rw [h1, h2]; simp
  · right; rw [h1, h2]; simp

theorem MultiGraph.Iso.trans {X D : Type} {G : MultiGraph V E} {H : MultiGraph W F}
    {K : MultiGraph X D} (h₁ : MultiGraph.Iso G H) (h₂ : MultiGraph.Iso H K) :
    MultiGraph.Iso G K := by
  obtain ⟨v, e, he⟩ := h₁
  obtain ⟨v', e', he'⟩ := h₂
  refine ⟨v.trans v', e.trans e', fun x => ?_⟩
  simp only [Equiv.trans_apply]
  rcases he x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he' (e x) with ⟨k1, k2⟩ | ⟨k1, k2⟩
  · left; simp only [k1, k2, h1, h2, and_self]
  · right; simp only [k1, k2, h1, h2, and_self]
  · right; simp only [k1, k2, h1, h2, and_self]
  · left; simp only [k1, k2, h1, h2, and_self]

/-- **A plane drawing along an isomorphism**: relabel the vertices and edge occurrences, then
reverse the edge occurrences whose ends come in the other order. -/
theorem MultiGraph.Iso.is_plane {G : MultiGraph V E} {H : MultiGraph W F}
    (hi : MultiGraph.Iso G H) (hG : G.IsPlane) : H.IsPlane := by
  classical
  obtain ⟨v, e, he⟩ := hi
  cases H with
  | mk src dst =>
  dsimp only at he
  let flip : F → Bool := fun f => !decide (src f = v (G.src (e.symm f)) ∧
    dst f = v (G.dst (e.symm f)))
  have key : ∀ f, (if flip f then v (G.dst (e.symm f)) else v (G.src (e.symm f))) = src f ∧
      (if flip f then v (G.src (e.symm f)) else v (G.dst (e.symm f))) = dst f := by
    intro f
    have hf := he (e.symm f)
    simp only [Equiv.apply_symm_apply] at hf
    by_cases hs : src f = v (G.src (e.symm f)) ∧ dst f = v (G.dst (e.symm f))
    · have hfl : flip f = false := by simp only [flip, hs, and_self, decide_true, Bool.not_true]
      rw [hfl]
      exact ⟨hs.1.symm, hs.2.symm⟩
    · have hfl : flip f = true := by
        simp only [flip, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
        exact hs
      rw [hfl]
      obtain ⟨h1, h2⟩ := hf.resolve_left hs
      exact ⟨h1.symm, h2.symm⟩
  have hH : (MultiGraph.mk src dst : MultiGraph W F) = (G.relabel v e).reorient flip := by
    simp only [MultiGraph.reorient, MultiGraph.relabel]
    congr 1 <;> funext f
    · exact (key f).1.symm
    · exact (key f).2.symm
  rw [hH]
  exact (hG.relabel v e).reorient flip

theorem MultiGraph.Iso.connected {G : MultiGraph V E} {H : MultiGraph W F}
    (hi : MultiGraph.Iso G H) (hG : MultiGraph.Connected G) : MultiGraph.Connected H := by
  obtain ⟨v, e, he⟩ := hi
  refine ⟨hG.1.map v, MultiGraph.preconnected_of_map v (fun a b hab => ?_)
    (fun w => ⟨v.symm w, by rw [Equiv.apply_symm_apply]⟩) hG.2⟩
  obtain ⟨x, hx⟩ := hab
  refine Relation.ReflTransGen.single ⟨e x, ?_⟩
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he x with ⟨k1, k2⟩ | ⟨k1, k2⟩
  · left; simp only [k1, k2, h1, h2, and_self]
  · right; simp only [k1, k2, h1, h2, and_self]
  · right; simp only [k1, k2, h1, h2, and_self]
  · left; simp only [k1, k2, h1, h2, and_self]

end Iso

section Counting

variable {V E W F : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype W] [DecidableEq W]
  [Fintype F]

omit [Fintype V] [Fintype W] in
theorem laplacian_comp_of_iso (G : MultiGraph V E) (H : MultiGraph W F) (v : V ≃ W) (e : E ≃ F)
    (he : ∀ x, (H.src (e x) = v (G.src x) ∧ H.dst (e x) = v (G.dst x)) ∨
      (H.src (e x) = v (G.dst x) ∧ H.dst (e x) = v (G.src x)))
    (y : W → ZMod 2) (u : V) : laplacian G (y ∘ v) u = laplacian H y (v u) := by
  unfold laplacian
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold ends
  rcases he x with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [h1, h2, v.injective.eq_iff, Function.comp_apply]
  · simp only [h1, h2, v.injective.eq_iff, Function.comp_apply]
    ring

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
theorem cutCount_comp_of_iso (G : MultiGraph V E) (H : MultiGraph W F) (v : V ≃ W) (e : E ≃ F)
    (he : ∀ x, (H.src (e x) = v (G.src x) ∧ H.dst (e x) = v (G.dst x)) ∨
      (H.src (e x) = v (G.dst x) ∧ H.dst (e x) = v (G.src x)))
    {k : ℕ} (w : Fin k → W → ZMod 2) : cutCount G (fun j => w j ∘ v) = cutCount H w := by
  unfold cutCount
  refine Finset.card_equiv e fun x => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
  rcases he x with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
    exact forall_congr' fun j => ne_comm

omit [Fintype V] [Fintype W] in
/-- **The two parities are invariants of isomorphism.** -/
theorem parities_iff_of_iso (G : MultiGraph V E) (H : MultiGraph W F) (hi : MultiGraph.Iso G H) :
    (FourCutsEvenAt G ↔ FourCutsEvenAt H) ∧ (ThreeCutsDivisibleAt G ↔ ThreeCutsDivisibleAt H) := by
  obtain ⟨v, e, he⟩ := hi
  have hlap := laplacian_comp_of_iso G H v e he
  refine parities_iff_of_extension G H (fun y => y ∘ v) (fun y => ?_) (fun y _ => ?_)
    (fun k w => cutCount_comp_of_iso G H v e he w)
  · unfold IsHarmonic
    constructor
    · intro h0
      funext w
      have := congrFun h0 (v.symm w)
      rwa [hlap, Equiv.apply_symm_apply] at this
    · intro h0
      funext u
      rw [hlap, h0]
      rfl
  · refine ⟨y ∘ v.symm, ?_⟩
    funext u
    simp

theorem isoParities : IsoParitiesStatement :=
  fun G H hi => parities_iff_of_iso G H hi

/-- **The value of `C₈` is an invariant of isomorphism.** -/
theorem partitionFunction_eq_of_iso (G : MultiGraph V E) (H : MultiGraph W F)
    (hi : MultiGraph.Iso G H) : partitionFunction G orderEight = partitionFunction H orderEight := by
  obtain ⟨v, e, he⟩ := hi
  unfold partitionFunction
  refine Fintype.sum_equiv (v.arrowCongr (Equiv.refl (Fin 8))) _ _ fun σ => ?_
  refine Fintype.prod_equiv e _ _ fun x => ?_
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id]
  rcases he x with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · rw [h1, h2, Equiv.symm_apply_apply, Equiv.symm_apply_apply, orderEight_symm]

theorem isoValue : IsoValueStatement :=
  fun G H hi => partitionFunction_eq_of_iso G H hi

end Counting

end SymPlGH.Paper.Census
