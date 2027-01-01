module

public import SymPlGH.Decision.Even.Open.Cycles
public import SymPlGH.Decision.Even.Open.Selector

/-!
# The lists of the vertices and faces of the core

Section 14 (the core is an even plane bipartite multigraph; at every core vertex sits a coordinate COPY tree
of its strand, the root tree, and in every black face sits an ordered host product tree): the open state lists
the vertices and the faces of the core explicitly, so that its root trees, host words and region maps are read
along these lists.

`RecInv S C verts blacks whites outers`: every vertex is listed once by a root dart with a black corner followed by
its other darts in the order of `S.left⁻¹` (an `IsCycleList` of `S.left⁻¹`), every face is listed once by its darts in
the order of the face walk (an `IsCycleList` of `facePerm S`): the black faces, the inner white faces and the outer
faces, the last two white. The vertex lists cover every dart once, and so do the face lists.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Source

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **The vertices and faces of the core, listed**: `verts` lists every vertex as its root dart (with a black corner)
and its other darts in the order of `S.left⁻¹`; `blacks`, `whites` and `outers` list the black faces, the inner white
faces and the outer faces in the order of the face walk; each family of lists covers every dart once. -/
structure RecInv (S : PermutationSystem D) (C : S.CheckerboardColouring) (verts : List (D × List D))
    (blacks whites outers : List (List D)) : Prop where
  vertCycle : ∀ v ∈ verts, IsCycleList S.left⁻¹ (v.1 :: v.2)
  rootBlack : ∀ v ∈ verts, C.faceColour (S.left v.1) = true
  blackCycle : ∀ L ∈ blacks, IsCycleList (facePerm S) L ∧ ∀ d ∈ L, C.faceColour d = true
  whiteCycle : ∀ L ∈ whites, IsCycleList (facePerm S) L ∧ ∀ d ∈ L, C.faceColour d = false
  outerCycle : ∀ L ∈ outers, IsCycleList (facePerm S) L ∧ ∀ d ∈ L, C.faceColour d = false
  vertNodup : (verts.flatMap fun v => v.1 :: v.2).Nodup
  vertCover : ∀ d, d ∈ verts.flatMap fun v => v.1 :: v.2
  faceNodup : (blacks ++ whites ++ outers).flatten.Nodup
  face_cover : ∀ d, d ∈ (blacks ++ whites ++ outers).flatten

/-- The darts of the listed outer faces. -/
def OuterListed (outers : List (List D)) (d : D) : Prop := ∃ L ∈ outers, d ∈ L

end SymPlGH.Decision.Even.Open
