module

public import SymPlGH.Problem.NativeSeam.NativeSeamRosterCurrent

/-!
# Literal mark words at the addresses of a native roster

The local word of each old vertex is retained in its original
order. Words of identified vertices concatenate in coupon order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSeamRosterNames

open SymPlGH.TwoSorted.NativeRailPiece SymPlGH.TwoSorted.NativeRailPlacement
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {C Wire : Type} {Port : C → Type}
    {seam : ∀ c, Port c → Wire} {side : Wire → Bool}
    {pieces : ∀ c, NativeOrderedRailPiece R (Port c) (side ∘ seam c)}
    (D : NativeSeamRosterNames seam side pieces)

local notation "A" => NativeSeamGraph.ofOrderedPieces seam side pieces

/-- The old left mark occurrences of a given piece at one seam. -/
def leftPieceWord (v : (A).Vertex) (c : C) : List (Fin P.leftFields.length) :=
  ((List.finRange ((A).input c).graph.val.leftVertices).filter
    (fun i => decide ((A).vertex c (.inl i) = v))).flatMap ((A).input c).leftMarks

/-- The old right mark occurrences of a given piece at one seam. -/
def rightPieceWord (v : (A).Vertex) (c : C) : List (Fin P.rightFields.length) :=
  ((List.finRange ((A).input c).graph.val.rightVertices).filter
    (fun i => decide ((A).vertex c (.inr i) = v))).flatMap ((A).input c).rightMarks

/-- The left mark word of a vertex. -/
def leftMarkWord (v : (A).Vertex) : List (Fin P.leftFields.length) :=
  (List.ofFn (leftPieceWord (pieces := pieces) v ∘ D.rowCoupon)).flatten

/-- The right mark word of a vertex. -/
def rightMarkWord (v : (A).Vertex) : List (Fin P.rightFields.length) :=
  (List.ofFn (rightPieceWord (pieces := pieces) v ∘ D.rowCoupon)).flatten

private theorem pieceWord_encode {n k : ℕ} (address : Fin n → ℕ) (word : Fin n → List (Fin k))
    (chosen : Fin n → Prop) [DecidablePred chosen] (key : ℕ)
    (select : ∀ i, address i = key ↔ chosen i) :
    ((List.ofFn fun i => (address i,(word i).map Fin.val)).filter (fun row => row.1 == key)).flatMap Prod.snd =
      (((List.finRange n).filter (fun i => decide (chosen i))).flatMap word).map Fin.val := by
  rw [List.ofFn_eq_map,List.filter_map,List.flatMap_map,List.map_flatMap]
  have test : ((fun row : ℕ × List ℕ => row.1 == key) ∘ fun i => (address i,(word i).map Fin.val)) =
      fun i => decide (chosen i) := by
    funext i
    by_cases hit : address i = key
    · simp [hit,(select i).mp hit]
    · simp [hit,mt (select i).mpr hit]
  rw [test]

private theorem leftAddress_iff (v : {x : (A).Vertex // (A).vertexSide x = false}) (c : C)
    (i : Fin ((A).input c).graph.val.leftVertices) :
    D.localAddress c (.inl i) = (D.leftNumber v).val ↔ (A).vertex c (.inl i) = v.val := by
  let old : {x : (A).Vertex // (A).vertexSide x = false} :=
    ⟨(A).vertex c (.inl i),(A).vertex_side c (.inl i)⟩
  change (D.leftNumber old).val = (D.leftNumber v).val ↔ old.val = v.val
  exact ⟨fun h => congrArg Subtype.val (D.leftNumber.injective (Fin.ext h)),
    fun h => congrArg (fun a => (D.leftNumber a).val) (Subtype.ext h)⟩

private theorem rightAddress_iff (v : {x : (A).Vertex // (A).vertexSide x = true}) (c : C)
    (i : Fin ((A).input c).graph.val.rightVertices) :
    D.localAddress c (.inr i) = (D.rightNumber v).val ↔ (A).vertex c (.inr i) = v.val := by
  let old : {x : (A).Vertex // (A).vertexSide x = true} :=
    ⟨(A).vertex c (.inr i),(A).vertex_side c (.inr i)⟩
  change (D.rightNumber old).val = (D.rightNumber v).val ↔ old.val = v.val
  exact ⟨fun h => congrArg Subtype.val (D.rightNumber.injective (Fin.ext h)),
    fun h => congrArg (fun a => (D.rightNumber a).val) (Subtype.ext h)⟩

private theorem leftPieceWord_written (v : {x : (A).Vertex // (A).vertexSide x = false}) (c : C) :
    ((markAddresses (D.numberedPiece c).1.1 (D.numberedPiece c).2.2.1).filter
      (fun row => row.1 == (D.leftNumber v).val)).flatMap Prod.snd = (leftPieceWord v.val c).map Fin.val := by
  rw [numberedPiece,markAddresses_left_ofFielded]
  exact pieceWord_encode (D.localAddress c ∘ Sum.inl) ((A).input c).leftMarks
    (fun i => (A).vertex c (.inl i) = v.val) _ (D.leftAddress_iff v c)

private theorem rightPieceWord_written (v : {x : (A).Vertex // (A).vertexSide x = true}) (c : C) :
    ((markAddresses (D.numberedPiece c).1.2 (D.numberedPiece c).2.2.2).filter
      (fun row => row.1 == (D.rightNumber v).val)).flatMap Prod.snd = (rightPieceWord v.val c).map Fin.val := by
  rw [numberedPiece,markAddresses_right_ofFielded]
  exact pieceWord_encode (D.localAddress c ∘ Sum.inr) ((A).input c).rightMarks
    (fun i => (A).vertex c (.inr i) = v.val) _ (D.rightAddress_iff v c)

/-- The fielded roster layout gives each left vertex the roster's left mark word at that vertex. -/
theorem layoutFielded_leftMarkWord (plane : (A).graph.Planar)
    (v : {x : (A).Vertex // (A).vertexSide x = false}) :
    (fielded P (D.layoutFielded plane)).leftMarks (D.leftNumber v) = D.leftMarkWord v.val := by
  apply (List.map_injective_iff.mpr Fin.val_injective)
  refine (fielded_leftWord P (D.layoutFielded plane) (D.leftNumber v)).trans ?_
  change D.layout.marksAt false (D.leftNumber v).val = _
  simp only [marksAt,markRows,D.layout_numberedPieces,
    List.ofFn_eq_map,List.flatMap_map,List.filter_flatMap,List.flatMap_assoc]
  simp only [leftMarkWord,List.flatten_eq_flatMap,List.ofFn_eq_map,List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro i _
  exact D.leftPieceWord_written v (D.rowCoupon i)

/-- The fielded roster layout gives each right vertex the roster's right mark word at that vertex. -/
theorem layoutFielded_rightMarkWord (plane : (A).graph.Planar)
    (v : {x : (A).Vertex // (A).vertexSide x = true}) :
    (fielded P (D.layoutFielded plane)).rightMarks (D.rightNumber v) = D.rightMarkWord v.val := by
  apply (List.map_injective_iff.mpr Fin.val_injective)
  refine (fielded_rightWord P (D.layoutFielded plane) (D.rightNumber v)).trans ?_
  change D.layout.marksAt true (D.rightNumber v).val = _
  simp only [marksAt,markRows,D.layout_numberedPieces,ite_true,
    List.ofFn_eq_map,List.flatMap_map,List.filter_flatMap,List.flatMap_assoc]
  simp only [rightMarkWord,List.flatten_eq_flatMap,List.ofFn_eq_map,List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro i _
  exact D.rightPieceWord_written v (D.rowCoupon i)

end SymPlGH.TwoSorted.NativeSeamRosterNames
