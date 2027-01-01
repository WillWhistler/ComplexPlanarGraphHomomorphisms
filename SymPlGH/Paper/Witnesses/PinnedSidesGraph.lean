module

public import SymPlGH.Paper.Witnesses.PinnedOrientation
public import SymPlGH.Paper.Witnesses.PinnedSorted

/-!
# The bipartite multigraph of a proper shore

For a pinned input with a proper shore `s`, the bipartite multigraph
`sideGraph (leftEnd G s hs) (rightEnd G s hs)` on the left and right vertices
has the edge occurrences of the input with their two ends. Its degrees are the
degrees of the input (`sideGraph_degree_inl`, `sideGraph_degree_inr`), and an
Ising sum with unary weights on it is the Ising sum with the same weights on
the input (`unaryIsingSum_sideGraph`): the edge factor depends only on the
two ends of an edge, not on their order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement
open scoped BigOperators

variable {n m : ℕ} (g : PlanarCounting.Statement.GraphCode) (hg : g.Valid)

/-- The vertices of a graph code split into the two shores. -/
def sidesEquiv (s : Fin g.vertices → Bool) :
    ({v // s v = true} ⊕ {v // s v = false}) ≃ Fin g.vertices :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun v => by simp)).trans
    (Equiv.sumCompl fun v => s v = true)

theorem sidesEquiv_inl (s : Fin g.vertices → Bool) (a : {v // s v = true}) :
    sidesEquiv g s (.inl a) = a.1 := rfl

theorem sidesEquiv_inr (s : Fin g.vertices → Bool) (b : {v // s v = false}) :
    sidesEquiv g s (.inr b) = b.1 := rfl

theorem leftEnd_val (s : Fin g.vertices → Bool) (hs : IsProperShore (codeGraph g hg) s)
    (e : Fin g.edges.length) :
    (leftEnd (codeGraph g hg) s hs e).1 =
      if s ((codeGraph g hg).src e) = true then (codeGraph g hg).src e else
          (codeGraph g hg).dst e := by
  unfold leftEnd
  split_ifs <;> rfl

theorem rightEnd_val (s : Fin g.vertices → Bool) (hs : IsProperShore (codeGraph g hg) s)
    (e : Fin g.edges.length) :
    (rightEnd (codeGraph g hg) s hs e).1 =
      if s ((codeGraph g hg).src e) = true then (codeGraph g hg).dst e else
          (codeGraph g hg).src e := by
  unfold rightEnd
  split_ifs <;> rfl

/-- The left end is the vertex `a` exactly when one of the two ends is `a`. -/
theorem leftEnd_eq_iff (s : Fin g.vertices → Bool) (hs : IsProperShore (codeGraph g hg) s)
    (e : Fin g.edges.length) (a : {v // s v = true}) :
    leftEnd (codeGraph g hg) s hs e = a ↔
      (codeGraph g hg).src e = a.1 ∨ (codeGraph g hg).dst e = a.1 := by
  rw [← Subtype.coe_inj, leftEnd_val]
  have hp := hs e
  by_cases h : s ((codeGraph g hg).src e) = true
  · rw [ite_eq_left h]
    constructor
    · exact Or.inl
    · rintro (h' | h')
      · exact h'
      · exact absurd (h.trans (a.2.symm.trans (congrArg s h').symm)) hp
  · rw [ite_eq_right h]
    constructor
    · exact Or.inr
    · rintro (h' | h')
      · exact absurd (h' ▸ a.2) h
      · exact h'

theorem rightEnd_eq_iff (s : Fin g.vertices → Bool) (hs : IsProperShore (codeGraph g hg) s)
    (e : Fin g.edges.length) (b : {v // s v = false}) :
    rightEnd (codeGraph g hg) s hs e = b ↔
      (codeGraph g hg).src e = b.1 ∨ (codeGraph g hg).dst e = b.1 := by
  rw [← Subtype.coe_inj, rightEnd_val]
  have hp := hs e
  by_cases h : s ((codeGraph g hg).src e) = true
  · rw [ite_eq_left h]
    constructor
    · exact Or.inr
    · rintro (h' | h')
      · exact absurd (h' ▸ b.2) (by simp [h])
      · exact h'
  · rw [ite_eq_right h]
    constructor
    · exact Or.inl
    · rintro (h' | h')
      · exact h'
      · have hsrc : s ((codeGraph g hg).src e) = false := by simpa using h
        exact absurd (hsrc.trans (b.2.symm.trans (congrArg s h').symm)) hp

theorem card_filter_or_of_disjoint {E : Type} [Fintype E] [DecidableEq E] (p p' : E → Prop)
    [DecidablePred p]
    [DecidablePred p'] (h : ∀ e, ¬ (p e ∧ p' e)) :
    (Finset.univ.filter fun e => p e ∨ p' e).card =
      (Finset.univ.filter p).card + (Finset.univ.filter p').card := by
  rw [Finset.filter_or, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter.mpr fun e _ hp hp' => h e ⟨hp, hp'⟩

theorem sideGraph_degree_inl (s : Fin g.vertices → Bool) (hs : IsProperShore (codeGraph g hg) s)
    (a : {v // s v = true}) :
    (sideGraph (leftEnd (codeGraph g hg) s hs) (rightEnd (codeGraph g hg) s hs)).degree (.inl a) =
      (g.toGraph hg).degree a.1 := by
  unfold MultiGraph.degree
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hsrc : ((sideGraph (leftEnd (codeGraph g hg) s hs) (rightEnd (codeGraph g hg) s hs)).src e =
      Sum.inl a) = ((g.toGraph hg).src e = a.1 ∨ (g.toGraph hg).dst e = a.1) :=
    propext ((Sum.inl_injective.eq_iff).trans (leftEnd_eq_iff g hg s hs e a))
  have hdst : ((sideGraph (leftEnd (codeGraph g hg) s hs) (rightEnd (codeGraph g hg) s hs)).dst e =
      Sum.inl a) = False := propext ⟨(fun h => by cases h), False.elim⟩
  have hnot : ¬ ((g.toGraph hg).src e = a.1 ∧ (g.toGraph hg).dst e = a.1) := fun h =>
    hs e (by rw [show (codeGraph g hg).src e = (g.toGraph hg).src e from rfl,
      show (codeGraph g hg).dst e = (g.toGraph hg).dst e from rfl, h.1, h.2])
  simp only [hsrc, hdst, ite_false, add_zero]
  by_cases h₁ : (g.toGraph hg).src e = a.1 <;> by_cases h₂ : (g.toGraph hg).dst e = a.1 <;>
    simp_all

theorem sideGraph_degree_inr (s : Fin g.vertices → Bool) (hs : IsProperShore (codeGraph g hg) s)
    (b : {v // s v = false}) :
    (sideGraph (leftEnd (codeGraph g hg) s hs) (rightEnd (codeGraph g hg) s hs)).degree (.inr b) =
      (g.toGraph hg).degree b.1 := by
  unfold MultiGraph.degree
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hdst : ((sideGraph (leftEnd (codeGraph g hg) s hs) (rightEnd (codeGraph g hg) s hs)).dst e =
      Sum.inr b) = ((g.toGraph hg).src e = b.1 ∨ (g.toGraph hg).dst e = b.1) :=
    propext ((Sum.inr_injective.eq_iff).trans (rightEnd_eq_iff g hg s hs e b))
  have hsrc : ((sideGraph (leftEnd (codeGraph g hg) s hs) (rightEnd (codeGraph g hg) s hs)).src e =
      Sum.inr b) = False := propext ⟨(fun h => by cases h), False.elim⟩
  have hnot : ¬ ((g.toGraph hg).src e = b.1 ∧ (g.toGraph hg).dst e = b.1) := fun h =>
    hs e (by rw [show (codeGraph g hg).src e = (g.toGraph hg).src e from rfl,
      show (codeGraph g hg).dst e = (g.toGraph hg).dst e from rfl, h.1, h.2])
  simp only [hsrc, hdst, ite_false, zero_add]
  by_cases h₁ : (g.toGraph hg).src e = b.1 <;> by_cases h₂ : (g.toGraph hg).dst e = b.1 <;>
    simp_all

/-- The two ends of an edge occurrence in the bipartite multigraph are the two
ends in the input, in some order. -/
theorem sideGraph_ends (s : Fin g.vertices → Bool) (hs : IsProperShore (codeGraph g hg) s)
    (e : Fin g.edges.length) :
    (sidesEquiv g s (.inl (leftEnd (codeGraph g hg) s hs e)) = (g.toGraph hg).src e ∧
      sidesEquiv g s (.inr (rightEnd (codeGraph g hg) s hs e)) = (g.toGraph hg).dst e) ∨
    (sidesEquiv g s (.inl (leftEnd (codeGraph g hg) s hs e)) = (g.toGraph hg).dst e ∧
      sidesEquiv g s (.inr (rightEnd (codeGraph g hg) s hs e)) = (g.toGraph hg).src e) := by
  rw [sidesEquiv_inl, sidesEquiv_inr, leftEnd_val, rightEnd_val]
  by_cases h : s ((codeGraph g hg).src e) = true
  · left
    rw [ite_eq_left h, ite_eq_left h]
    exact ⟨rfl, rfl⟩
  · right
    rw [ite_eq_right h, ite_eq_right h]
    exact ⟨rfl, rfl⟩

/-- **An Ising sum with unary weights on the bipartite multigraph is the Ising
sum on the input.** -/
theorem unaryIsingSum_sideGraph {K : Type} [Field K] (s : Fin g.vertices → Bool)
    (hs : IsProperShore (codeGraph g hg) s) (κ : K) (u : Fin g.vertices → Fin 2 → K) :
    unaryIsingSum (sideGraph (leftEnd (codeGraph g hg) s hs) (rightEnd (codeGraph g hg) s hs)) κ
        (fun v => u (sidesEquiv g s v)) =
      unaryIsingSum (g.toGraph hg) κ u := by
  classical
  unfold unaryIsingSum
  refine Fintype.sum_equiv ((sidesEquiv g s).arrowCongr (Equiv.refl _)) _ _ fun t => ?_
  have het : ∀ w, ((sidesEquiv g s).arrowCongr (Equiv.refl _) t) w = t ((sidesEquiv g s).symm w) :=
    fun w => rfl
  congr 1
  · exact Fintype.prod_equiv (sidesEquiv g s) _ _ fun v => by rw [het, Equiv.symm_apply_apply]
  · refine Finset.prod_congr rfl fun e _ => ?_
    rw [het, het]
    rcases sideGraph_ends g hg s hs e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [← h₁, ← h₂, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rfl
    · rw [← h₁, ← h₂, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact if_congr eq_comm rfl rfl

end SymPlGH.Paper.Witnesses
