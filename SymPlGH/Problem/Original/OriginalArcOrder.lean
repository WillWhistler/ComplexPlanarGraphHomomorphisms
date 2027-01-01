module

public import SymPlGH.Problem.Ordered.OrderedRedexDiskGluing
public import SymPlGH.Problem.SimpleCarrierInterval
public import Mathlib.Data.List.Sort

/-!
# A literal oriented arc has one order of its original names

Two parametrisations of the same arc, with the same initial and
terminal points, give the same linear word. The increasing time
change is used only in the proof.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.OrderedRedexBoundaryArc

open Set unitInterval

variable {A : Type} {name : A ↪ Plane}
  {common : Set Plane} {p q : Plane} {left right : List A}

private theorem names_nodup {word : List A}
    (arc : OrderedRedexBoundaryArc common (name ∘ word.get) p q) : word.Nodup := by
  apply List.nodup_iff_injective_get.mpr
  intro i j same
  exact arc.order.injective (arc.simple ((arc.atPort i).trans
    ((congrArg name same).trans (arc.atPort j).symm)))

variable [DecidableEq A]

/-- The ordered names depend on the literal oriented arc and on
its common points, with no dependence on traversal speed. -/
theorem sameRange_names_eq
    (P : OrderedRedexBoundaryArc common (name ∘ left.get) p q)
    (Q : OrderedRedexBoundaryArc common (name ∘ right.get) p q)
    (same : range P.path = range Q.path) : left = right := by
  let part := Q.path.cast P.path.source P.path.target
  have included : range part ⊆ range P.path := same.symm.subset
  obtain ⟨speed,increasing,_,_,reads,_⟩ := SymPlGH.Problem.path_exists_strictMono_parameter_of_subarc
    P.simple (show (0 : I) ≤ 1 from bot_le) part Q.simple included
  have names : range (name ∘ left.get) = range (name ∘ right.get) := by
    rw [← P.exactPorts,← Q.exactPorts,same]
  have membership (a : A) : a ∈ left ↔ a ∈ right := by
    rw [List.mem_iff_get,List.mem_iff_get]
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨j,reads⟩ := mem_range.mp (names ▸ mem_range_self (f := name ∘ left.get) i)
      exact ⟨j,name.injective reads⟩
    · rintro ⟨j,rfl⟩
      obtain ⟨i,reads⟩ := mem_range.mp (names.symm ▸ mem_range_self (f := name ∘ right.get) j)
      exact ⟨i,name.injective reads⟩
  have leftDistinct := names_nodup P
  have rightDistinct := names_nodup Q
  let rank (a : A) := left.idxOf a
  have first_rank (i : Fin left.length) : rank (left.get i) = i.val := leftDistinct.idxOf_getElem _ i.isLt
  have locate (i : Fin right.length) : ∃ j : Fin left.length,
      rank (right.get i) = j.val ∧ P.time j = speed (Q.time i) := by
    obtain ⟨j,atJ⟩ := List.mem_iff_get.mp ((membership (right.get i)).mpr (List.get_mem _ _))
    refine ⟨j,(congrArg rank atJ.symm).trans (first_rank j),?_⟩
    apply P.simple
    exact (P.atPort j).trans ((congrArg name atJ).trans ((Q.atPort i).symm.trans (reads (Q.time i)).symm))
  have sortedLeft : left.Pairwise (fun a b => rank a < rank b) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj prior
    change rank (left.get ⟨i,hi⟩) < rank (left.get ⟨j,hj⟩)
    rw [first_rank,first_rank]
    exact prior
  have sortedRight : right.Pairwise (fun a b => rank a < rank b) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj prior
    obtain ⟨a,atA,clockA⟩ := locate ⟨i,hi⟩
    obtain ⟨b,atB,clockB⟩ := locate ⟨j,hj⟩
    change rank (right.get ⟨i,hi⟩) < rank (right.get ⟨j,hj⟩)
    rw [atA,atB]
    apply P.order.lt_iff_lt.mp
    rw [clockA,clockB]
    exact increasing (Q.order prior)
  exact List.Perm.eq_of_pairwise (fun a b _ _ before after => (lt_asymm before after).elim)
    sortedLeft sortedRight ((List.perm_ext_iff_of_nodup leftDistinct rightDistinct).mpr membership)

end PlanarHom.MultiGraph.OrderedRedexBoundaryArc
