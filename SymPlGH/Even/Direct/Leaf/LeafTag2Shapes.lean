module

public import SymPlGH.Even.Direct.Leaf.LeafTag2Next
public import SymPlGH.Even.Direct.RecipeAnchorsMoves

/-!
# The state after the black leaf petal keeps the shapes of the owners

Lemmas 14.9, 14.11, 14.23 and 14.34. The
non-physical nodes written by the move of tag 2 are the old nodes of the state renamed and grouping junctions on old
words (`ReplayTable.tag2State_oldSteps`), so the owners after the move have the shapes of the route
(`ReplayTable.tag2State_routeOwnerShapes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The state after the black leaf petal keeps the shapes of the owners** (Lemmas 14.9, 14.11 and 14.23): on
written data at a black leaf petal, the owners after the move are old owners of the state, renamed, and grouping
junctions on old words. -/
theorem tag2State_routeOwnerShapes {X : T.FoldedExtraction} {listOne decoder : ℕ → Bool}
    {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {tl : ℕ} (M : LiveMap) (s : MacroState)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hs : RouteOwnerShapes T X listOne decoder tsrc rail tl s) :
    RouteOwnerShapes T X listOne decoder tsrc rail tl (T.tag2State M hostIn legs root stem fringe d s) := by
  obtain ⟨σ, h⟩ := T.tag2State_oldSteps M s hostIn legs physical old root stem fringe W d bl T.matesOn_old
  exact hs.of_oldSteps W.wf.recipes h

end ReplayTable

end SymPlGH.Record.Direct
