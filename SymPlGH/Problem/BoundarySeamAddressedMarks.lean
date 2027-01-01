module

public import SymPlGH.Problem.BoundarySeamAddressing
public import SymPlGH.Problem.Marked.MarkedSeamWordOrigins

/-!
# Read original mark lists at the addressed seam

At an assigned vertex address, the two marked origins are the
unique local preimages on their respective sides of the seam.
The joined word reads the first contribution before the second.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.BoundarySeamPlacement

open SymPlGH.TwoSorted

variable {a b c : ℕ} {V W X : Type}

/-- The left origin of a vertex of the seam. -/
abbrev leftOrigin (D : BoundarySeamPlacement a b c V W X) (x : X) :=
  seamLeftOrigin (D.vertices.symm x)

/-- The right origin of a vertex of the seam. -/
abbrev rightOrigin (D : BoundarySeamPlacement a b c V W X) (x : X) :=
  seamRightOrigin (D.vertices.symm x)

/-- The left origin of a mark `x` is `v` exactly when the left placement sends `v` to `x`. -/
theorem leftOrigin_eq_some (D : BoundarySeamPlacement a b c V W X) (x : X) (v : Fin a ⊕ (Fin b ⊕ V)) :
    D.leftOrigin x = some v ↔ D.left v = x := by
  rw [leftOrigin,seamLeftOrigin_eq_some,← D.left_at,Equiv.apply_symm_apply]

/-- The right origin of a mark `x` is `v` exactly when the right placement sends `v` to `x`. -/
theorem rightOrigin_eq_some (D : BoundarySeamPlacement a b c V W X) (x : X) (v : Fin c ⊕ (Fin b ⊕ W)) :
    D.rightOrigin x = some v ↔ D.right v = x := by
  rw [rightOrigin,seamRightOrigin_eq_some,← D.right_at,Equiv.apply_symm_apply]

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {u : Fin (a+b) → Bool} {v : Fin (c+b) → Bool}
    (G : ResidueBoundaryGadget R u) (H : ResidueBoundaryGadget R v)
    (D : BoundarySeamPlacement a b c G.PrivateVertex H.PrivateVertex X)

/-- The marked seam left rows at the vertex of `x` are the seam piece left rows of its left origin
    in `G` followed by those of its right origin in `H`, each empty when absent. -/
theorem leftRows_at (x : X) :
    G.markedSeamLeftRows H (D.vertices.symm x) =
      (D.leftOrigin x).elim [] G.seamPieceLeftRows ++ (D.rightOrigin x).elim [] H.seamPieceLeftRows :=
  G.markedSeamLeftRows_origins H _

/-- The marked seam right rows at the vertex of `x` are the seam piece right rows of its left
    origin in `G` followed by those of its right origin in `H`, each empty when absent. -/
theorem rightRows_at (x : X) :
    G.markedSeamRightRows H (D.vertices.symm x) =
      (D.leftOrigin x).elim [] G.seamPieceRightRows ++ (D.rightOrigin x).elim [] H.seamPieceRightRows :=
  G.markedSeamRightRows_origins H _

end SymPlGH.BoundarySeamPlacement
