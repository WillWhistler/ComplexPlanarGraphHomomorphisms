module

public import SymPlGH.Problem.Marked.MarkedJoinOccurrenceChart

/-!
# Place an exact marked join at prescribed addresses

Private names can be transported independently of both port
intervals. The addressed join reads the old shore and keeps the
literal concatenation at each identified vertex.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.BoundarySeamPlacement

open SymPlGH.TwoSorted PlanarHom.MultiGraph

variable {a b c : ℕ} {V W V' W' X : Type}

def preserveCut (e : V' ≃ V) : Fin a ⊕ (Fin b ⊕ V') ≃ Fin a ⊕ (Fin b ⊕ V) :=
  (Equiv.refl _).sumCongr ((Equiv.refl _).sumCongr e)

/-- Transport the private coordinates while fixing every cut index. -/
def rebasePrivate (D : BoundarySeamPlacement a b c V W X) (left : V' ≃ V) (right : W' ≃ W) :
    BoundarySeamPlacement a b c V' W' X where
  left := (preserveCut left).toEmbedding.trans D.left
  right := (preserveCut right).toEmbedding.trans D.right
  meets x y := by
    change D.left (preserveCut left x) = D.right (preserveCut right y) ↔ _
    rw [D.meets]
    constructor <;> rintro ⟨j,xj,yj⟩
    · exact ⟨j,(preserveCut left).injective xj,(preserveCut right).injective yj⟩
    · exact ⟨j,congrArg (preserveCut left) xj,congrArg (preserveCut right) yj⟩
  covers x := by
    rcases D.covers x with ⟨v,h⟩ | ⟨w,h⟩
    · obtain ⟨v',rfl⟩ := (preserveCut (a := a) (b := b) left).surjective v
      exact Or.inl ⟨v',h⟩
    · obtain ⟨w',rfl⟩ := (preserveCut (a := c) (b := b) right).surjective w
      exact Or.inr ⟨w',h⟩

/-- Rebasing the private vertices keeps the exterior vertices of the placement. -/
theorem rebasePrivate_exterior (D : BoundarySeamPlacement a b c V W X)
    (left : V' ≃ V) (right : W' ≃ W) (i : Fin (a+c)) :
    (D.rebasePrivate left right).vertices (.inl i) = D.vertices (.inl i) := by
  change (D.rebasePrivate left right).address (.inl i) = D.address (.inl i)
  refine Fin.addCases (m := a) (n := c) (fun _ => ?_) (fun _ => ?_) i <;>
    simp only [address,Fin.addCases_left,Fin.addCases_right] <;> rfl

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {u : Fin (a+b) → Bool} {v : Fin (c+b) → Bool}
    (G : ResidueBoundaryGadget R u) (H : ResidueBoundaryGadget R v)
    (matched : ∀ j : Fin b, u (Fin.natAdd a j) = v (Fin.natAdd c j))
    (law : G.MarkedSeamLaw H)
    (D : BoundarySeamPlacement a b c G.PrivateVertex H.PrivateVertex X)
    {E : Type} (N : PlanarHom.MultiGraph X E)
    (edges : G.MarkedSeamEdge H ≃ E)
    (src : ∀ e, N.src (edges e) = e.elim (D.left ∘ G.seamPiece.src) (D.right ∘ H.seamPiece.src))
    (dst : ∀ e, N.dst (edges e) = e.elim (D.left ∘ G.seamPiece.dst) (D.right ∘ H.seamPiece.dst))
    (side : X → Bool)
    (tagLeft : ∀ p, side (D.left p) = G.seamPieceSide p)
    (tagRight : ∀ p, side (D.right p) = H.seamPieceSide p)
    (leftWord : X → List (Fin P.leftFields.length)) (rightWord : X → List (Fin P.rightFields.length))
    (marksLeft : ∀ x, leftWord x =
      (D.leftOrigin x).elim [] G.seamPieceLeftRows ++ (D.rightOrigin x).elim [] H.seamPieceLeftRows)
    (marksRight : ∀ x, rightWord x =
      (D.leftOrigin x).elim [] G.seamPieceRightRows ++ (D.rightOrigin x).elim [] H.seamPieceRightRows)

include matched tagLeft tagRight in
theorem placed_tag (p : G.MarkedSeamVertex H) :
    side (D.vertices p) = G.markedSeamSide H p := by
  rcases D.covers (D.vertices p) with ⟨z,yes⟩ | ⟨z,yes⟩
  · have same := (D.left_at z p).mp yes
    rw [← yes,tagLeft,← same]
    exact (boundarySeamSort_left G.seamPieceSide H.seamPieceSide z).symm
  · have same := (D.right_at z p).mp yes
    rw [← yes,tagRight,← same]
    exact (boundarySeamSort_right G.seamPieceSide H.seamPieceSide (G.markedSeam_match H matched) z).symm

include marksLeft in
theorem placed_left (p : G.MarkedSeamVertex H) :
    leftWord (D.vertices p) = G.markedSeamLeftRows H p := by
  have rows := D.leftRows_at G H (D.vertices p)
  rw [Equiv.symm_apply_apply] at rows
  exact (marksLeft _).trans rows.symm

include marksRight in
theorem placed_right (p : G.MarkedSeamVertex H) :
    rightWord (D.vertices p) = G.markedSeamRightRows H p := by
  have rows := D.rightRows_at G H (D.vertices p)
  rw [Equiv.symm_apply_apply] at rows
  exact (marksRight _).trans rows.symm

include tagLeft tagRight marksLeft marksRight in
/-- Read the original graph and marked words at the final names. -/
def placedJoinChart :
    FieldedOccurrenceChart (G.joinMarkedSeam H matched law).input N side leftWord rightWord :=
  (G.markedJoinChart H matched law).move (D.incidence G.seamPiece H.seamPiece N edges src dst)
    (placed_tag G H matched D side tagLeft tagRight)
    (D.placed_left G H leftWord marksLeft) (D.placed_right G H rightWord marksRight)

include tagLeft tagRight marksLeft marksRight in
/-- The placed join chart sends the `i`-th port of the joined seam to the exterior vertex `i` of
    the placement. -/
theorem placedJoinChart_port (i : Fin (a+c)) :
    (D.placedJoinChart G H matched law N edges src dst side tagLeft tagRight
      leftWord rightWord marksLeft marksRight).incidence.vertex ((G.joinMarkedSeam H matched law).ports i) =
      D.vertices (.inl i) := by
  change D.vertices ((G.markedJoinChart H matched law).incidence.vertex _) = _
  rw [G.markedJoinChart_port]

end SymPlGH.BoundarySeamPlacement
