module

public import SymPlGH.Problem.BlackBigon.BlackBigonCornerStack

/-!
# Bound all strip addresses in the opened operands

An original sibling keeps its complete placed tape. Every new
strip address lies in the interval allocated by the original path.
-/

@[expose] public section

namespace SymPlGH.Record

/-- Every strip address of the tree is below `endAt`. -/
def ProjectedHostTree.StripsBelow (tree : ProjectedHostTree) (endAt : ℕ) : Prop :=
  ∀ address hints, (.inr (.inl (address,hints)) : ProjectedHostToken) ∈ tree.postorder → address < endAt

namespace ProjectedHostTree

/-- A bound on the strip addresses of a tree is monotone in the bound. -/
theorem StripsBelow.mono {tree : ProjectedHostTree} {a b : ℕ}
    (bounded : tree.StripsBelow a) (grows : a ≤ b) : tree.StripsBelow b :=
  fun address hints used => (bounded address hints used).trans_le grows

end ProjectedHostTree

namespace ProjectedHostCornerContext

/-- Every source strip reported by the path was already on this
host row before the first new visit address. -/
theorem enclosingStripAddresses_below (context : ProjectedHostCornerContext) (mark : LiveHostProjectorMark)
    (first : ℕ) (old : (context.atMark mark).StripsBelow first) :
    ∀ address ∈ context.enclosingStripAddresses, address < first := by
  intro address followed
  obtain ⟨hints,appears⟩ := context.enclosingStripAddresses_tokens mark address followed
  exact old address hints appears

end ProjectedHostCornerContext

end SymPlGH.Record
