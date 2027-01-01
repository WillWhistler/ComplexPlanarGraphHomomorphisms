module

public import SymPlGH.Problem.NativeSeam.NativeSeamAssignmentChart
public import SymPlGH.Problem.Native.NativeRailPieceFactor

/-!
# The exact local weight at each native coupon

An old vertex reads the shared colour if it is a seam port.
All other colours are private to the coupon. The local weight
uses the original interaction and every original mark occurrence.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSeamGraph

open SymPlGH.TwoSorted.NativeRailPlacement
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {C Wire : Type} {Port : C → Type}
    (A : NativeSeamGraph P Port Wire)

def wireAtLeft (c : C) {v : Fin (A.input c).graph.val.leftVertices}
    {port : Port c} (atLeft : A.ports c port = .inl v) : A.TypedWire false :=
  ⟨A.seam c port,(A.type_agrees c port).symm.trans (congrArg shoreSide atLeft)⟩

def wireAtRight (c : C) {v : Fin (A.input c).graph.val.rightVertices}
    {port : Port c} (atRight : A.ports c port = .inr v) : A.TypedWire true :=
  ⟨A.seam c port,(A.type_agrees c port).symm.trans (congrArg shoreSide atRight)⟩

/-- The left read of a coupon under a colouring. -/
def readLeft (c : C) (shared : A.SharedAssignment) (privateColours : A.PrivateAssignment c)
    (v : Fin (A.input c).graph.val.leftVertices) : Fin l :=
  if port : Sum.inl v ∈ Set.range (A.ports c)
  then shared.1 (wireAtLeft A c (Classical.choose_spec port))
  else privateColours.1 ⟨⟨.inl v,port⟩,rfl⟩

/-- The right read of a coupon under a colouring. -/
def readRight (c : C) (shared : A.SharedAssignment) (privateColours : A.PrivateAssignment c)
    (v : Fin (A.input c).graph.val.rightVertices) : Fin r :=
  if port : Sum.inr v ∈ Set.range (A.ports c)
  then shared.2 (wireAtRight A c (Classical.choose_spec port))
  else privateColours.2 ⟨⟨.inr v,port⟩,rfl⟩

variable [Fintype C] [Fintype Wire]

/-- Reading a left vertex of a coupon under the numbered colour chart gives the colour assigned to
    its left address. -/
theorem readLeft_of_numberedColourChart (a : A.NumberedAssignment)
    (c : C) (v : Fin (A.input c).graph.val.leftVertices) :
    A.readLeft c (A.numberedColourChart a).1 ((A.numberedColourChart a).2 c) v =
      a.1 (A.leftAddress c v) := by
  unfold readLeft leftAddress
  split
  · rename_i port
    rw [A.chart_leftWire]
    apply congrArg (a.1 ∘ A.occurrence.leftNumber)
    apply Subtype.ext
    change Sum.inl (A.seam c (Classical.choose port)) = A.vertex c (.inl v)
    rw [← A.vertex_port,Classical.choose_spec port]
  · rename_i missing
    rw [A.chart_leftPrivate]
    apply congrArg (a.1 ∘ A.occurrence.leftNumber)
    apply Subtype.ext
    exact (A.vertex_private c ⟨.inl v,missing⟩).symm

/-- Reading a right vertex of a coupon under the numbered colour chart gives the colour assigned to
    its right address. -/
theorem readRight_of_numberedColourChart (a : A.NumberedAssignment)
    (c : C) (v : Fin (A.input c).graph.val.rightVertices) :
    A.readRight c (A.numberedColourChart a).1 ((A.numberedColourChart a).2 c) v =
      a.2 (A.rightAddress c v) := by
  unfold readRight rightAddress
  split
  · rename_i port
    rw [A.chart_rightWire]
    apply congrArg (a.2 ∘ A.occurrence.rightNumber)
    apply Subtype.ext
    change Sum.inl (A.seam c (Classical.choose port)) = A.vertex c (.inr v)
    rw [← A.vertex_port,Classical.choose_spec port]
  · rename_i missing
    rw [A.chart_rightPrivate]
    apply congrArg (a.2 ∘ A.occurrence.rightNumber)
    apply Subtype.ext
    exact (A.vertex_private c ⟨.inr v,missing⟩).symm

abbrev originalCode (c : C) := (A.input c).graph.val
omit [Fintype C] [Fintype Wire] in
theorem original_valid (c : C) : (originalCode A c).Valid :=
  Classical.choose (A.input c).graph.property

/-- The literal input of one coupon evaluated at its assigned
left and right colours, before summing any private colours. -/
def localWeight (c : C) (left : Fin (originalCode A c).leftVertices → Fin l)
    (right : Fin (originalCode A c).rightVertices → Fin r) : P.field.K :=
  (∏ e : A.LocalEdge c, P.block (left ⟨((originalCode A c).edges.get e).1,(original_valid A c e).1⟩)
    (right ⟨((originalCode A c).edges.get e).2,(original_valid A c e).2⟩)) *
  (∏ v, ((A.input c).leftMarks v |>.map (fun i => P.leftFields.get i (left v))).prod) *
  (∏ v, ((A.input c).rightMarks v |>.map (fun i => P.rightFields.get i (right v))).prod)

private theorem read_addressed_word {n : ℕ} {X : Type} (fields : List (X → P.field.K))
    (assignment : Fin n → X) (v : Fin n) (word : List (Fin fields.length)) :
    addressedWordWeight fields assignment (v.val,word.map Fin.val) =
      (word.map (fun i => fields.get i (assignment v))).prod := by
  unfold addressedWordWeight
  rw [dite_eq_left v.isLt,List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  exact dite_eq_left i.isLt

omit [Fintype C] [Fintype Wire] in
/-- Readdressing a literal coupon reads the original edge and mark
factors at the corresponding colours of the assembly. -/
theorem pieceWeight_ofFielded (c : C) (layout : NativeRailPlacement)
    (left : Fin layout.graph.leftVertices → Fin l) (right : Fin layout.graph.rightVertices → Fin r)
    (laddr : Fin (originalCode A c).leftVertices → Fin layout.graph.leftVertices)
    (raddr : Fin (originalCode A c).rightVertices → Fin layout.graph.rightVertices) :
    pieceWeight (P := P) layout left right
      (NativeRailPiece.ofFielded P ((List.ofFn (Fin.val ∘ laddr),List.ofFn (Fin.val ∘ raddr)),A.input c)) =
      A.localWeight c (left ∘ laddr) (right ∘ raddr) := by
  let piece := NativeRailPiece.ofFielded P ((List.ofFn (Fin.val ∘ laddr),List.ofFn (Fin.val ∘ raddr)),A.input c)
  change pieceWeight (P := P) layout left right piece = _
  unfold pieceWeight localWeight
  have edgeProduct :
      (piece.edgeRows.map (edgeFactor (P := P) left right)).prod =
        ∏ e : A.LocalEdge c, P.block
          ((left ∘ laddr) ⟨((originalCode A c).edges.get e).1,(original_valid A c e).1⟩)
          ((right ∘ raddr) ⟨((originalCode A c).edges.get e).2,(original_valid A c e).2⟩) := by
    rw [show piece.edgeRows = _ from NativeRailPiece.edgeRows_ofFielded P (A.input c)
      (Fin.val ∘ laddr) (Fin.val ∘ raddr),List.map_ofFn,List.prod_ofFn]
    apply Finset.prod_congr rfl
    intro e _
    let lv : Fin (originalCode A c).leftVertices :=
      ⟨((originalCode A c).edges.get e).1,(original_valid A c e).1⟩
    let rv : Fin (originalCode A c).rightVertices :=
      ⟨((originalCode A c).edges.get e).2,(original_valid A c e).2⟩
    change edgeFactor (P := P) left right ((laddr lv).val,(raddr rv).val) =
      P.block (left (laddr lv)) (right (raddr rv))
    exact (dite_eq_left (laddr lv).isLt).trans (dite_eq_left (raddr rv).isLt)
  rw [edgeProduct]
  have leftMarks :
      ((NativeRailPiece.markAddresses piece.1.1 piece.2.2.1).map (addressedWordWeight P.leftFields left)).prod =
        ∏ v, ((A.input c).leftMarks v |>.map (fun i => P.leftFields.get i ((left ∘ laddr) v))).prod := by
    rw [show NativeRailPiece.markAddresses piece.1.1 piece.2.2.1 = _ from
      NativeRailPiece.markAddresses_left_ofFielded P (A.input c) (Fin.val ∘ laddr) (Fin.val ∘ raddr),
      List.map_ofFn,List.prod_ofFn]
    exact Finset.prod_congr rfl fun v _ => read_addressed_word (P := P) P.leftFields left (laddr v) _
  have rightMarks :
      ((NativeRailPiece.markAddresses piece.1.2 piece.2.2.2).map (addressedWordWeight P.rightFields right)).prod =
        ∏ v, ((A.input c).rightMarks v |>.map (fun i => P.rightFields.get i ((right ∘ raddr) v))).prod := by
    rw [show NativeRailPiece.markAddresses piece.1.2 piece.2.2.2 = _ from
      NativeRailPiece.markAddresses_right_ofFielded P (A.input c) (Fin.val ∘ laddr) (Fin.val ∘ raddr),
      List.map_ofFn,List.prod_ofFn]
    exact Finset.prod_congr rfl fun v _ => read_addressed_word (P := P) P.rightFields right (raddr v) _
  exact congrArg₂ (fun x y => _ * x * y) leftMarks rightMarks

/-- The exact local factor of a shared assignment and the private
colours of one real marked piece. -/
def localFactor (shared : A.SharedAssignment) (c : C) (privateColours : A.PrivateAssignment c) : P.field.K :=
  A.localWeight c (A.readLeft c shared privateColours) (A.readRight c shared privateColours)

end SymPlGH.TwoSorted.NativeSeamGraph
