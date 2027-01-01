module

public import SymPlGH.Problem.Marked.MarkedJoinOccurrenceChart
public import PlanarHom.Tensor

/-!
# Disjoint occurrence chart for the empty seam

The empty seam identifies no vertices. Its original edge and
mark origins lie in the two disjoint summands.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open PlanarHom.MultiGraph
open scoped Classical

variable {l r a c : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {u : Fin (a+0) → Bool} {v : Fin (c+0) → Bool}
    (G : ResidueBoundaryGadget R u) (H : ResidueBoundaryGadget R v)

abbrev matchEmpty : ∀ j : Fin 0, u (Fin.natAdd a j) = v (Fin.natAdd c j) := fun j => j.elim0
abbrev lawEmpty : G.MarkedSeamLaw (a := a) (b := 0) (c := c) H := fun j => j.elim0

abbrev MarkedEmptyJoinChart.joined := G.joinMarkedSeam (a := a) (b := 0) (c := c) H matchEmpty (lawEmpty G H)
open MarkedEmptyJoinChart
abbrev MarkedEmptyJoinChart.target := (fieldedOccurrenceGraph G.input).disjointUnion (fieldedOccurrenceGraph H.input)

def emptyPlacement :
    BoundarySeamPlacement a 0 c G.PrivateVertex H.PrivateVertex (G.OldVertex ⊕ H.OldVertex) where
  left := (G.seamPieceNumber (a := a) (b := 0)).toEmbedding.trans ⟨Sum.inl,Sum.inl_injective⟩
  right := (H.seamPieceNumber (a := c) (b := 0)).toEmbedding.trans ⟨Sum.inr,Sum.inr_injective⟩
  meets := by
    intro p q
    constructor
    · exact fun h => (Sum.inl_ne_inr h).elim
    · rintro ⟨i,_⟩
      exact i.elim0
  covers := by
    rintro (x|x)
    · exact Or.inl ⟨(G.seamPieceNumber (a := a) (b := 0)).symm x,congrArg Sum.inl ((G.seamPieceNumber (a := a) (b := 0)).apply_symm_apply x)⟩
    · exact Or.inr ⟨(H.seamPieceNumber (a := c) (b := 0)).symm x,congrArg Sum.inr ((H.seamPieceNumber (a := c) (b := 0)).apply_symm_apply x)⟩

abbrev MarkedEmptyJoinChart.D := emptyPlacement G H

private theorem left_image (p : G.SeamPieceVertex (a := a) (b := 0)) :
    (D G H).vertices (seamLeft p) = .inl ((G.seamPieceNumber (a := a) (b := 0)) p) :=
  (D G H).address_left p

private theorem rightImage (p : H.SeamPieceVertex (a := c) (b := 0)) :
    (D G H).vertices (seamRight p) = .inr ((H.seamPieceNumber (a := c) (b := 0)) p) :=
  (D G H).address_right p

private theorem origin_cases (x : G.MarkedSeamVertex H (a := a) (b := 0) (c := c)) :
    (∃ p, seamLeft p = x) ∨ (∃ q, seamRight q = x) := by
  rcases (D G H).covers ((D G H).vertices x) with ⟨p,read⟩ | ⟨q,read⟩
  · exact Or.inl ⟨p,((D G H).left_at p x).mp read⟩
  · exact Or.inr ⟨q,((D G H).right_at q x).mp read⟩

theorem exact_tag (x : G.MarkedSeamVertex H (a := a) (b := 0) (c := c)) :
    Sum.elim shoreSide shoreSide ((D G H).vertices x) = G.markedSeamSide (a := a) (b := 0) (c := c) H x := by
  rcases origin_cases G H x with ⟨p,rfl⟩ | ⟨q,rfl⟩
  · rw [left_image,Sum.elim_inl]
    exact (boundarySeamSort_left (G.seamPieceSide (a := a) (b := 0)) (H.seamPieceSide (a := c) (b := 0)) p).symm
  · rw [rightImage,Sum.elim_inr]
    exact (boundarySeamSort_right (G.seamPieceSide (a := a) (b := 0)) (H.seamPieceSide (a := c) (b := 0)) (fun j => j.elim0) q).symm

private theorem absent_right (p : G.SeamPieceVertex (a := a) (b := 0)) :
    seamRightOrigin (seamLeft (c := c) (W := H.PrivateVertex) p) = none := by
  rcases h : seamRightOrigin (seamLeft (c := c) (W := H.PrivateVertex) p) with _ | q
  · rfl
  · have eq := (seamRightOrigin_eq_some _ q).mp h
    obtain ⟨i,_⟩ := (seamLeft_eq_seamRight_iff p q).mp eq.symm
    exact i.elim0

private theorem absent_left (q : H.SeamPieceVertex (a := c) (b := 0)) :
    seamLeftOrigin (seamRight (a := a) (V := G.PrivateVertex) q) = none := by
  rcases h : seamLeftOrigin (seamRight (a := a) (V := G.PrivateVertex) q) with _ | p
  · rfl
  · have eq := (seamLeftOrigin_eq_some _ p).mp h
    obtain ⟨i,_⟩ := (seamLeft_eq_seamRight_iff p q).mp eq
    exact i.elim0

theorem exact_left (x : G.MarkedSeamVertex H (a := a) (b := 0) (c := c)) :
    Sum.elim (leftFieldWord G.input) (leftFieldWord H.input) ((D G H).vertices x) =
      G.markedSeamLeftRows (a := a) (b := 0) (c := c) H x := by
  rw [G.markedSeamLeftRows_origins]
  rcases origin_cases G H x with ⟨p,rfl⟩ | ⟨q,rfl⟩
  · rw [left_image,Sum.elim_inl,(seamLeftOrigin_eq_some _ p).mpr rfl,absent_right]
    exact (List.append_nil _).symm
  · rw [rightImage,Sum.elim_inr,(seamRightOrigin_eq_some _ q).mpr rfl,absent_left]
    rfl

theorem exact_right (x : G.MarkedSeamVertex H (a := a) (b := 0) (c := c)) :
    Sum.elim (rightFieldWord G.input) (rightFieldWord H.input) ((D G H).vertices x) =
      G.markedSeamRightRows (a := a) (b := 0) (c := c) H x := by
  rw [G.markedSeamRightRows_origins]
  rcases origin_cases G H x with ⟨p,rfl⟩ | ⟨q,rfl⟩
  · rw [left_image,Sum.elim_inl,(seamLeftOrigin_eq_some _ p).mpr rfl,absent_right]
    exact (List.append_nil _).symm
  · rw [rightImage,Sum.elim_inr,(seamRightOrigin_eq_some _ q).mpr rfl,absent_left]
    rfl

def emptyIncidence : IncidenceEquiv (G.markedSeamGraph H (a := a) (b := 0) (c := c)) (target G H) :=
  (D G H).incidence (G.seamPiece (a := a) (b := 0)) (H.seamPiece (a := c) (b := 0)) (target G H) (Equiv.refl _)
    (by
      intro e
      cases e with
      | inl e => exact congrArg Sum.inl ((G.seamPieceIncidence (a := a) (b := 0)).src_eq e)
      | inr e => exact congrArg Sum.inr ((H.seamPieceIncidence (a := c) (b := 0)).src_eq e))
    (by
      intro e
      cases e with
      | inl e => exact congrArg Sum.inl ((G.seamPieceIncidence (a := a) (b := 0)).dst_eq e)
      | inr e => exact congrArg Sum.inr ((H.seamPieceIncidence (a := c) (b := 0)).dst_eq e))

/-- Read an empty physical join as the exact marked vertex-disjoint union. -/
def emptyJoinChart :
    FieldedOccurrenceChart (joined G H).input (target G H) (Sum.elim shoreSide shoreSide)
      (Sum.elim (leftFieldWord G.input) (leftFieldWord H.input))
      (Sum.elim (rightFieldWord G.input) (rightFieldWord H.input)) :=
  (G.markedJoinChart (a := a) (b := 0) (c := c) H matchEmpty (lawEmpty G H)).move (emptyIncidence G H)
    (exact_tag G H) (exact_left G H) (exact_right G H)

/-- The empty join chart sends the `i`-th joined port from the first gadget to the `i`-th port of
    the first gadget. -/
theorem emptyJoinChart_port_left (i : Fin a) :
    (emptyJoinChart G H).incidence.vertex ((joined G H).ports (Fin.castAdd c i)) = .inl (G.ports i) := by
  change (D G H).vertices ((G.markedJoinChart (a := a) (b := 0) (c := c) H matchEmpty (lawEmpty G H)).incidence.vertex _) = _
  rw [markedJoinChart_port]
  exact (left_image G H (.inl i)).trans
    (congrArg Sum.inl (G.seamPieceNumber_kept (a := a) (b := 0) i))

/-- The empty join chart sends the `i`-th joined port from the second gadget to the reversed `i`-th
    port of the second gadget. -/
theorem emptyJoinChart_port_right (i : Fin c) :
    (emptyJoinChart G H).incidence.vertex ((joined G H).ports (Fin.natAdd a i)) = .inr (H.ports i.rev) := by
  change (D G H).vertices ((G.markedJoinChart (a := a) (b := 0) (c := c) H matchEmpty (lawEmpty G H)).incidence.vertex _) = _
  rw [markedJoinChart_port]
  have index : (Sum.inl (Fin.natAdd a i) : G.MarkedSeamVertex H (a := a) (b := 0) (c := c)) =
      seamRight (.inl i.rev) := by
    rw [seamRight,Fin.rev_rev]
  rw [index,rightImage,H.seamPieceNumber_kept (a := c) (b := 0)]
  rfl

end SymPlGH.TwoSorted.ResidueBoundaryGadget
