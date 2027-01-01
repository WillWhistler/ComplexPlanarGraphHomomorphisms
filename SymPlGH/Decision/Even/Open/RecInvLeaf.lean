module

public import SymPlGH.Decision.Even.Open.RecordsLeaf
public import SymPlGH.Decision.Even.Open.RecordsInv

/-!
# The records after LP

See Section 14: LP merges and splits no vertex and no
face, so the records after the move are the old lists restricted to the surviving darts, every vertex list rooted at
its first dart with a white face (`LeafAt.recInv`); the outer faces after the move are the restricted outer lists and
the marked vertices those whose new list holds a marked dart (`LeafAt.outerOf_iff`, `LeafAt.markedOf_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Source SymPlGH.Source.PermutationSystem SymPlGH.Source.Permutation Equiv Equiv.Perm

variable {D : Type} [Fintype D] [DecidableEq D]
variable {S : PermutationSystem D} {outer marked : D → Prop} {d : D}

namespace LeafAt

variable (C : S.CheckerboardColouring) (move : LeafAt S outer marked d)
variable {verts : List (D × List D)} {blacks whites outers : List (List D)}

/-- **The records after LP**: the old vertex and face lists restricted to the surviving darts. -/
theorem recInv (R : RecInv S C verts blacks whites outers) :
    RecInv (move.cut C).map (move.cut C).colouring
      ((move.cut C).rootVerts (restrictLists (move.cut C).flag (vertLists verts)))
      (restrictLists (move.cut C).flag blacks) (restrictLists (move.cut C).flag whites)
      (restrictLists (move.cut C).flag outers) :=
  R.restrict _ (move.cut_left_firstReturn_plain C) (move.cut_face_firstReturn_plain C)

/-- **The outer faces after LP** are the restricted outer lists. -/
theorem outerOf_iff (R : RecInv S C verts blacks whites outers) (hout : ∀ x, outer x ↔ OuterListed outers x)
    (e : (move.cut C).Dart) :
    (move.cut C).outerOf outer e ↔ OuterListed (restrictLists (move.cut C).flag outers) e :=
  (move.cut C).outerOf_iff_restrict (move.recInv C R) hout e

/-- **The marked vertices after LP** are those whose new list holds a dart with an original mark. -/
theorem markedOf_iff (R : RecInv S C verts blacks whites outers) (e : (move.cut C).Dart) :
    (move.cut C).MarkedOf marked e ↔
      ∃ v ∈ (move.cut C).rootVerts (restrictLists (move.cut C).flag (vertLists verts)), e ∈ v.1 :: v.2 ∧
        ∃ f ∈ v.1 :: v.2, marked ((move.cut C).flag f) :=
  (move.cut C).markedOf_iff_of_recInv (move.recInv C R) marked e

end LeafAt

end SymPlGH.Decision.Even.Open
