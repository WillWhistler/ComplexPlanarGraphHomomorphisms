module

public import SymPlGH.Problem.Ordered.OrderedMomentSplitRead
public import SymPlGH.Problem.VertexWeightedBlockSum

/-!
# Pinned restriction to one supported block

A nonzero summand stays in the block of its pinned colour along
every path of the input graph. When every component reaches an
old terminal, fixing all terminals in a single block restricts
the entire private sum to that block.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph
open scoped Classical BigOperators

variable {n : ℕ} {V E C L K : Type} [Fintype V] [Fintype E] [Fintype C] [Field K]

/-- Reading at original terminal colours in the selected component
sums only colours in that component. -/
theorem weightedPinnedGraphValue_restrict_supportBlock
    (G : MultiGraph (Fin n ⊕ V) E)
    (A : C → C → K) (classOf : C → L) (label : L)
    (offBlock : ∀ a b, classOf a ≠ classOf b → A a b = 0)
    (reaches : ∀ v : V, ∃ i : Fin n, Relation.ReflTransGen
      (⟨G.src,G.dst⟩ : PlanarCounting.Statement.MultiGraph (Fin n ⊕ V) E).EdgeStep (.inr v) (.inl i))
    (pins : Fin n → {c : C // classOf c = label}) :
    weightedPinnedGraphValue G A (fun _ _ => 1) Sum.inl (Subtype.val ∘ pins) =
      weightedPinnedGraphValue G (fun (a b : {c : C // classOf c = label}) => A a.val b.val)
        (fun _ _ => 1) Sum.inl pins := by
  rw [weightedPinnedGraphValue_inl,weightedPinnedGraphValue_inl]
  simp only [Finset.prod_const_one,one_mul]
  let term (f : V → C) :=
    let a := Sum.elim (Subtype.val ∘ pins) f
    ∏ e, A (a (G.src e)) (a (G.dst e))
  let localOnly (f : V → C) : Prop := ∀ v, classOf (f v) = label
  change (∑ f, term f) = _
  have filterRead : (∑ f with localOnly f, term f) = ∑ f, term f := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro f _
    by_cases inside : localOnly f
    · rw [ite_eq_left inside]
    · rw [ite_eq_right inside]
      by_contra live
      apply inside
      intro v
      obtain ⟨i,path⟩ := reaches v
      let a := Sum.elim (Subtype.val ∘ pins) f
      have permitted := GHStatement.vertexWeighted_edgeProduct_forces_block
        (⟨G.src,G.dst⟩ : PlanarCounting.Statement.MultiGraph (Fin n ⊕ V) E) A classOf offBlock a
        (show term f ≠ 0 from Ne.symm live) (.inr v) (.inl i) path
      exact permitted.trans (pins i).property
  rw [← filterRead]
  symm
  refine Finset.sum_bij (fun f _ => Subtype.val ∘ f)
    (fun f _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun v => (f v).property⟩) ?_ ?_ ?_
  · intro f _ g _ same
    funext v
    exact Subtype.ext (congrFun same v)
  · intro f inside
    obtain ⟨_,inside⟩ := Finset.mem_filter.mp inside
    exact ⟨fun v => ⟨f v,inside v⟩,Finset.mem_univ _,rfl⟩
  · intro f _
    unfold term
    have lift : Subtype.val ∘ Sum.elim pins f = Sum.elim (Subtype.val ∘ pins) (Subtype.val ∘ f) := by
      funext v
      cases v <;> rfl
    simp only [← lift,Function.comp_apply]

end SymPlGH
