module

public import SymPlGH.Problem.NativeSeam.NativeSeamGlue
public import SymPlGH.Problem.Marked.MarkedBoundarySeamGraph

/-!
# A native seam of two consecutive port intervals

The retained ports of the second piece take the reversed
boundary order. The common suffix is identified in order.
The occurrence graph is the geometric marked seam.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSeamGraph

open PlanarHom PlanarHom.MultiGraph
open scoped Classical

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin (a+b) → Bool} {v : Fin (c+b) → Bool}
  (G : ResidueBoundaryGadget R u) (H : ResidueBoundaryGadget R v)

abbrev CutPort : Bool → Type
  | false => Fin (a+b)
  | true => Fin (c+b)

abbrev CutWire := Fin (a+c) ⊕ Fin b

def firstName (i : Fin (a+b)) : CutWire (a := a) (b := b) (c := c) :=
  Fin.addCases (Sum.inl ∘ Fin.castAdd c) Sum.inr i

def secondName (i : Fin (c+b)) : CutWire (a := a) (b := b) (c := c) :=
  Fin.addCases (Sum.inl ∘ Fin.natAdd a ∘ Fin.rev) Sum.inr i

def wireSide : CutWire (a := a) (b := b) (c := c) → Bool :=
  Sum.elim (boundarySeamWord u v) (u ∘ Fin.natAdd a)

variable (align : ∀ j : Fin b, u (Fin.natAdd a j) = v (Fin.natAdd c j))

abbrev directInput : Bool → FieldedInput P
  | false => G.input
  | true => H.input

include align in
/-- Form the same address sewing as the geometric interval join. -/
def directRailSeam : NativeSeamGraph P (CutPort (a := a) (b := b) (c := c))
    (CutWire (a := a) (b := b) (c := c)) where
  input := directInput G H
  ports
    | false => G.ports
    | true => H.ports
  seam
    | false => firstName
    | true => secondName
  side := wireSide (u := u) (v := v)
  type_agrees
    | false, p => (G.typed p).trans (by
      change u p = wireSide (u := u) (v := v) (firstName p)
      refine Fin.addCases (fun i => ?_) (fun j => ?_) p
      · simp only [firstName,wireSide,Fin.addCases_left,Function.comp_apply,Sum.elim_inl,
          boundarySeamWord,Fin.append_left]
      · simp only [firstName,wireSide,Fin.addCases_right,Sum.elim_inr,Function.comp_apply])
    | true, p => (H.typed p).trans (by
      change v p = wireSide (u := u) (v := v) (secondName p)
      refine Fin.addCases (fun i => ?_) (fun j => ?_) p
      · simp only [secondName,wireSide,Fin.addCases_left,Function.comp_apply,Sum.elim_inl,
          boundarySeamWord,Fin.append_right,Fin.rev_rev]
      · simp only [secondName,wireSide,Fin.addCases_right,Sum.elim_inr,Function.comp_apply]
        exact (align j).symm)

abbrev NativeDirectRailSeam.S := directRailSeam G H align
open NativeDirectRailSeam

def vertexEq : (S G H align).Vertex ≃ G.MarkedSeamVertex H where
  toFun
    | .inl (.inl i) => .inl i
    | .inl (.inr j) => .inr (.inl j)
    | .inr ⟨false,x⟩ => .inr (.inr (.inl x))
    | .inr ⟨true,x⟩ => .inr (.inr (.inr x))
  invFun
    | .inl i => .inl (.inl i)
    | .inr (.inl j) => .inl (.inr j)
    | .inr (.inr (.inl x)) => .inr ⟨false,x⟩
    | .inr (.inr (.inr x)) => .inr ⟨true,x⟩
  left_inv := by rintro ((i | j) | ⟨(_|_),x⟩) <;> rfl
  right_inv := by rintro (i | (j | (x | y))) <;> rfl

def NativeDirectRailSeam.edgeEq : (S G H align).Edge ≃ G.MarkedSeamEdge H where
  toFun
    | ⟨false,e⟩ => .inl e
    | ⟨true,e⟩ => .inr e
  invFun
    | .inl e => ⟨false,e⟩
    | .inr e => ⟨true,e⟩
  left_inv := by rintro ⟨(_|_),e⟩ <;> rfl
  right_inv := by rintro (e|e) <;> rfl

theorem first_vertex (p : G.SeamPieceVertex) :
    vertexEq G H align ((S G H align).vertex false (G.seamPieceNumber p)) = SymPlGH.seamLeft (c := c) (W := H.PrivateVertex) p := by
  rcases p with i | (j | p)
  · rw [ResidueBoundaryGadget.seamPieceNumber_kept]
    have read := (S G H align).vertex_port false (Fin.castAdd b i)
    refine (congrArg (vertexEq G H align) read).trans ?_
    change (vertexEq G H align) (.inl (firstName (Fin.castAdd b i))) = _
    rw [firstName,Fin.addCases_left]
    rfl
  · rw [ResidueBoundaryGadget.seamPieceNumber_shared]
    have read := (S G H align).vertex_port false (Fin.natAdd a j)
    refine (congrArg (vertexEq G H align) read).trans ?_
    change (vertexEq G H align) (.inl (firstName (Fin.natAdd a j))) = _
    rw [firstName,Fin.addCases_right]
    rfl
  · rw [ResidueBoundaryGadget.seamPieceNumber_private]
    have read := (S G H align).vertex_private false p
    exact (congrArg (vertexEq G H align) read).trans (by rfl)

theorem second_vertex (p : H.SeamPieceVertex) :
    vertexEq G H align ((S G H align).vertex true (H.seamPieceNumber p)) = SymPlGH.seamRight (a := a) (V := G.PrivateVertex) p := by
  rcases p with i | (j | p)
  · rw [ResidueBoundaryGadget.seamPieceNumber_kept]
    have read := (S G H align).vertex_port true (Fin.castAdd b i)
    refine (congrArg (vertexEq G H align) read).trans ?_
    change (vertexEq G H align) (.inl (secondName (Fin.castAdd b i))) = _
    rw [secondName,Fin.addCases_left]
    rfl
  · rw [ResidueBoundaryGadget.seamPieceNumber_shared]
    have read := (S G H align).vertex_port true (Fin.natAdd c j)
    refine (congrArg (vertexEq G H align) read).trans ?_
    change (vertexEq G H align) (.inl (secondName (Fin.natAdd c j))) = _
    rw [secondName,Fin.addCases_right]
    rfl
  · rw [ResidueBoundaryGadget.seamPieceNumber_private]
    have read := (S G H align).vertex_private true p
    exact (congrArg (vertexEq G H align) read).trans (by rfl)

/-- The numbered sewing uses the same vertices and edge occurrences
as the physical planar interval join. -/
def directRailSeamIncidence :
    IncidenceEquiv (S G H align).graph (G.markedSeamGraph H) where
  vertex := vertexEq G H align
  edge := edgeEq G H align
  src_eq := by
    rintro ⟨(_|_),e⟩
    · change SymPlGH.seamLeft (c := c) (W := H.PrivateVertex) (G.seamPiece.src e) =
        vertexEq G H align ((S G H align).vertex false (((S G H align).localGraph false).src e))
      rw [show ((S G H align).localGraph false).src e =
        G.seamPieceNumber (G.seamPiece.src e) from G.seamPieceIncidence.src_eq e]
      exact (first_vertex G H align _).symm
    · change SymPlGH.seamRight (a := a) (V := G.PrivateVertex) (H.seamPiece.src e) =
        vertexEq G H align ((S G H align).vertex true (((S G H align).localGraph true).src e))
      rw [show ((S G H align).localGraph true).src e =
        H.seamPieceNumber (H.seamPiece.src e) from H.seamPieceIncidence.src_eq e]
      exact (second_vertex G H align _).symm
  dst_eq := by
    rintro ⟨(_|_),e⟩
    · change SymPlGH.seamLeft (c := c) (W := H.PrivateVertex) (G.seamPiece.dst e) =
        vertexEq G H align ((S G H align).vertex false (((S G H align).localGraph false).dst e))
      rw [show ((S G H align).localGraph false).dst e =
        G.seamPieceNumber (G.seamPiece.dst e) from G.seamPieceIncidence.dst_eq e]
      exact (first_vertex G H align _).symm
    · change SymPlGH.seamRight (a := a) (V := G.PrivateVertex) (H.seamPiece.dst e) =
        vertexEq G H align ((S G H align).vertex true (((S G H align).localGraph true).dst e))
      rw [show ((S G H align).localGraph true).dst e =
        H.seamPieceNumber (H.seamPiece.dst e) from H.seamPieceIncidence.dst_eq e]
      exact (second_vertex G H align _).symm

/-- An old left vertex keeps its exact image under the named seam. -/
theorem directRailSeam_incidence_left (v : G.SeamPieceVertex) :
    (directRailSeamIncidence G H align).vertex ((S G H align).vertex false (G.seamPieceNumber v)) =
      SymPlGH.seamLeft v := first_vertex G H align v

/-- An old right vertex keeps its exact image under the named seam. -/
theorem directRailSeam_incidence_right (v : H.SeamPieceVertex) :
    (directRailSeamIncidence G H align).vertex ((S G H align).vertex true (H.seamPieceNumber v)) =
      SymPlGH.seamRight v := second_vertex G H align v

end SymPlGH.TwoSorted.NativeSeamGraph
