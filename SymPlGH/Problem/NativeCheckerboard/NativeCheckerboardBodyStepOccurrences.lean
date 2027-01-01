module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardBodyPlacement
public import PlanarHom.FisherIncidenceOrdering

/-!
# The four-wire seam retains every body incidence

The split and first head contribute their original edges. The
tail keeps its original local occurrence number at each shifted
coupon. Each endpoint reaches its precise placed vertex.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.CheckerboardSiteCoupon

open SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Record.CheckerboardBodyWire
open PlanarHom.MultiGraph

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
    {grade leaf : R.PortCurrent} (D : CheckerboardSiteCouponMenu R side false grade leaf)

private theorem transported_dart {V E W F : Type} {G : PlanarHom.MultiGraph V E} {H : PlanarHom.MultiGraph W F}
    (C : IncidenceEquiv G H) (e : E) (target : Bool) :
    H.dartVertex (C.edge e,target) = C.vertex (G.dartVertex (e,target)) := by
  cases target
  · exact C.src_eq e
  · exact C.dst_eq e

private theorem named_dart (n : ℕ) (c : BodyCoupon n) (e : (bodyNative D n).LocalEdge c) (target : Bool) :
    (bodyGraph D n).dartVertex (⟨c,e⟩,target) =
      localAddress D n c (((bodyNative D n).localGraph c).dartVertex (e,target)) := by
  cases target <;> rfl

private theorem right_head_dart (n : ℕ) (e : (headAtom D).OldEdge) (target : Bool) :
    (rightGraph D n).dartVertex (.inl e,target) =
      (headAddresses D ((fieldedOccurrenceGraph (headAtom D).input).dartVertex (e,target))).map Sum.inl Sum.inl := by
  have shape (x : HeadWire ⊕ HeadPrivate D) :
      (Equiv.sumSumSumComm HeadWire (HeadPrivate D) (CheckerboardBodyWire n) (BodyPrivate D n)) (.inl x) =
        x.map Sum.inl Sum.inl := by cases x <;> rfl
  cases target <;> exact shape _

private theorem right_tail_dart (n : ℕ) (e : (bodyNative D n).Edge) (target : Bool) :
    (rightGraph D n).dartVertex (.inr e,target) =
      ((bodyGraph D n).dartVertex (e,target)).map Sum.inr Sum.inr := by
  have shape (x : BodyVertex D n) :
      (Equiv.sumSumSumComm HeadWire (HeadPrivate D) (CheckerboardBodyWire n) (BodyPrivate D n)) (.inr x) =
        x.map Sum.inr Sum.inr := by cases x <;> rfl
  cases target <;> exact shape _

private theorem edge_split (n : ℕ) (e : (splitAtom D n).OldEdge) :
    stepOccurrenceEdges D n (.inl e) = ⟨splitCoupon n,(splitCopy D n).incidence.edge e⟩ := rfl

private theorem edge_head (n : ℕ) (e : (headAtom D).OldEdge) :
    stepOccurrenceEdges D n (.inr (.inl e)) = ⟨firstHeadCoupon n,(firstHeadCopy D n).incidence.edge e⟩ := rfl

private theorem edge_tail (n : ℕ) (c : BodyCoupon n) (e : (bodyNative D n).LocalEdge c) :
    stepOccurrenceEdges D n (.inr (.inr ⟨c,e⟩)) = ⟨advanceCoupon c,(advanceLocalIncidence D c).incidence.edge e⟩ := by
  change stepEdges D n (.inr ⟨c,e⟩) = _
  refine (stepEdges_old D n c (show BodyLocalEdge D n c from e)).trans ?_
  apply congrArg (Sigma.mk (advanceCoupon c))
  apply Fin.ext
  exact (stepEdges_old_number D n c e).trans
    (sameLocalInput_edgeNumber (I := (bodyNative D n).input c)
      (J := (bodyNative D (n+1)).input (advanceCoupon c))
      (congrArg Prod.fst (advance_local_read D c).symm) e).symm

/-- Split edge darts of the step are addressed through the split atom. -/
theorem split_step_dart (n : ℕ) (e : (splitAtom D n).OldEdge) (target : Bool) :
    (bodyGraph D (n+1)).dartVertex (stepOccurrenceEdges D n (.inl e),target) =
      splitAddress D n (((splitAtom D n).seamPiece (a := 2) (b := 4)).dartVertex (e,target)) := by
  rw [edge_split,named_dart,splitAddress_local]
  exact congrArg (localAddress D (n+1) (splitCoupon n))
    ((transported_dart (splitCopy D n).incidence e target).trans
      (congrArg (splitCopy D n).incidence.vertex
        (transported_dart ((splitAtom D n).seamPieceIncidence (a := 2) (b := 4)) e target)))

/-- Right edge darts of the step are addressed through the right graph. -/
theorem right_step_dart (n : ℕ) (e : (headAtom D).OldEdge ⊕ (bodyNative D n).Edge) (target : Bool) :
    (bodyGraph D (n+1)).dartVertex (stepOccurrenceEdges D n (.inr e),target) =
      rightAddress D n ((rightGraph D n).dartVertex (e,target)) := by
  rcases e with e | ⟨c,e⟩
  · rw [edge_head,named_dart,right_head_dart]
    change localAddress D (n+1) (firstHeadCoupon n) _ = headAddress D n
      (headAddresses D ((fieldedOccurrenceGraph (headAtom D).input).dartVertex (e,target)))
    rw [headAddress_local]
    exact congrArg (localAddress D (n+1) (firstHeadCoupon n))
      (transported_dart (firstHeadCopy D n).incidence e target)
  · rw [edge_tail,named_dart,right_tail_dart,named_dart]
    change localAddress D (n+1) (advanceCoupon c) _ = tailAddress D n
      (localAddress D n c (((bodyNative D n).localGraph c).dartVertex (e,target)))
    rw [tailAddress_local]
    exact congrArg (localAddress D (n+1) (advanceCoupon c))
      (transported_dart (advanceLocalIncidence D c).incidence e target)

variable {n : ℕ} (C : BodyIncidenceChart D n)
local notation "W" => (3+checkerboardSiteArity n)
abbrev S_nativeCheckerboardBodyStepOccurrences := splitAtom D n
abbrev NativeCheckerboardBodyStepOccurrences.H := rightTurn D n
open NativeCheckerboardBodyStepOccurrences

/-- The edges of the step seam are the edges of the next body. -/
def placedStepEdges :
    (S_nativeCheckerboardBodyStepOccurrences D (n := n)).MarkedSeamEdge (H D (n := n)) ≃ (bodyNative D (n+1)).Edge :=
  ((Equiv.refl _).sumCongr (rightTurnChart D C).incidence.edge).trans (stepOccurrenceEdges D n)

private theorem joined_dart (e : (S_nativeCheckerboardBodyStepOccurrences D (n := n)).MarkedSeamEdge (H D (n := n))) (target : Bool) :
    (bodyGraph D (n+1)).dartVertex (placedStepEdges D C e,target) =
      e.elim (fun v => (placedBodyStep D C).left (((S_nativeCheckerboardBodyStepOccurrences D (n := n)).seamPiece (a := 2) (b := 4)).dartVertex (v,target)))
        (fun v => (placedBodyStep D C).right (((H D (n := n)).seamPiece (a := W) (b := 4)).dartVertex (v,target))) := by
  rcases e with e | e
  · change (bodyGraph D (n+1)).dartVertex (stepOccurrenceEdges D n (.inl e),target) = _
    rw [Sum.elim_inl,split_step_dart,placedBodyStep_left]
  · change (bodyGraph D (n+1)).dartVertex
      (stepOccurrenceEdges D n (.inr ((rightTurnChart D C).incidence.edge e)),target) = _
    rw [Sum.elim_inr,right_step_dart,placedBodyStep_right]
    exact congrArg (rightAddress D n)
      ((transported_dart (rightTurnChart D C).incidence e target).trans
        (congrArg (rightTurnChart D C).incidence.vertex
          (transported_dart ((H D (n := n)).seamPieceIncidence (a := W) (b := 4)) e target)))

private theorem source_read {V Q X E F T : Type} (G : PlanarHom.MultiGraph V E)
    (H : PlanarHom.MultiGraph Q F) (N : PlanarHom.MultiGraph X T) (L : V → X) (R : Q → X)
    (e : E ⊕ F) (new : T)
    (read : N.dartVertex (new,false) =
      e.elim (fun p => L (G.dartVertex (p,false))) (fun q => R (H.dartVertex (q,false)))) :
    N.src new = e.elim (L ∘ G.src) (R ∘ H.src) := read

private theorem targetRead {V Q X E F T : Type} (G : PlanarHom.MultiGraph V E)
    (H : PlanarHom.MultiGraph Q F) (N : PlanarHom.MultiGraph X T) (L : V → X) (R : Q → X)
    (e : E ⊕ F) (new : T)
    (read : N.dartVertex (new,true) =
      e.elim (fun p => L (G.dartVertex (p,true))) (fun q => R (H.dartVertex (q,true)))) :
    N.dst new = e.elim (L ∘ G.dst) (R ∘ H.dst) := read

/-- A placed step edge starts at the placed image of the source of the corresponding seam piece
    edge. -/
theorem placedStepEdges_src (e : (S_nativeCheckerboardBodyStepOccurrences D (n := n)).MarkedSeamEdge (H D (n := n))) :
    (bodyGraph D (n+1)).src (placedStepEdges D C e) =
      e.elim ((placedBodyStep D C).left ∘ ((S_nativeCheckerboardBodyStepOccurrences D (n := n)).seamPiece (a := 2) (b := 4)).src)
        ((placedBodyStep D C).right ∘ ((H D (n := n)).seamPiece (a := W) (b := 4)).src) := by
  exact source_read ((S_nativeCheckerboardBodyStepOccurrences D (n := n)).seamPiece (a := 2) (b := 4))
    ((H D (n := n)).seamPiece (a := W) (b := 4)) (bodyGraph D (n+1))
    (placedBodyStep D C).left (placedBodyStep D C).right e (placedStepEdges D C e) (joined_dart D C e false)

/-- A placed step edge ends at the placed image of the target of the corresponding seam piece edge. -/
theorem placedStepEdges_dst (e : (S_nativeCheckerboardBodyStepOccurrences D (n := n)).MarkedSeamEdge (H D (n := n))) :
    (bodyGraph D (n+1)).dst (placedStepEdges D C e) =
      e.elim ((placedBodyStep D C).left ∘ ((S_nativeCheckerboardBodyStepOccurrences D (n := n)).seamPiece (a := 2) (b := 4)).dst)
        ((placedBodyStep D C).right ∘ ((H D (n := n)).seamPiece (a := W) (b := 4)).dst) := by
  exact targetRead ((S_nativeCheckerboardBodyStepOccurrences D (n := n)).seamPiece (a := 2) (b := 4))
    ((H D (n := n)).seamPiece (a := W) (b := 4)) (bodyGraph D (n+1))
    (placedBodyStep D C).left (placedBodyStep D C).right e (placedStepEdges D C e) (joined_dart D C e true)

end SymPlGH.Record.CheckerboardSiteCoupon
