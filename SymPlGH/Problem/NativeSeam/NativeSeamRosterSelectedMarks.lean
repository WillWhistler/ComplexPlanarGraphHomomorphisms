module

public import SymPlGH.Problem.NativeSeam.NativeSeamRosterMarkWords

/-!
# Read the selected original mark word at a seam address

If a piece contributes a vertex at a given address, its complete
literal word is read. A piece without such a vertex contributes
the empty word on both shores.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSeamRosterNames

open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {C Wire : Type} {Port : C → Type}
    {seam : ∀ c, Port c → Wire} {side : Wire → Bool}
    {pieces : ∀ c, NativeOrderedRailPiece R (Port c) (side ∘ seam c)}

local notation "A" => NativeSeamGraph.ofOrderedPieces seam side pieces

private theorem select_fin_word {n : ℕ} {X : Type} (selected : Option (Fin n))
    (words : Fin n → List X) :
    ((List.finRange n).filter (fun i => decide (some i = selected))).flatMap words =
      selected.elim [] words := by
  cases selected with
  | none => simp
  | some j =>
    have unique := (List.nodup_finRange n).filter (fun i => decide (some i = some j))
    have selection : (List.finRange n).filter (fun i => decide (some i = some j)) = [j] := by
      apply List.Perm.eq_singleton
      apply (List.perm_ext_iff_of_nodup unique (List.nodup_singleton j)).mpr
      intro i
      simp
    rw [selection]
    simp

/-- The left piece word of a vertex reads the selected marks. -/
theorem leftPieceWord_selected (v : (A).Vertex) (c : C) (source : Option ((A).Local c))
    (selected : ∀ x, (A).vertex c x = v ↔ some x = source) :
    leftPieceWord (pieces := pieces) v c =
      source.elim [] (Sum.elim ((A).input c).leftMarks (fun _ => [])) := by
  let index := source.bind (Sum.elim some (fun _ => none))
  have test (i : Fin ((A).input c).graph.val.leftVertices) :
      (A).vertex c (.inl i) = v ↔ some i = index := by
    rw [selected]
    cases source with
    | none => simp [index]
    | some x =>
      cases x <;> simp [index]
  unfold leftPieceWord
  have filters : (fun i : Fin ((A).input c).graph.val.leftVertices => decide ((A).vertex c (.inl i) = v)) =
      fun i => decide (some i = index) := by
    funext i
    by_cases hit : (A).vertex c (.inl i) = v
    · simp [hit,(test i).mp hit]
    · simp [hit,mt (test i).mpr hit]
  rw [filters,select_fin_word]
  cases source with
  | none => rfl
  | some x => cases x <;> rfl

/-- The right piece word of a vertex reads the selected marks. -/
theorem rightPieceWord_selected (v : (A).Vertex) (c : C) (source : Option ((A).Local c))
    (selected : ∀ x, (A).vertex c x = v ↔ some x = source) :
    rightPieceWord (pieces := pieces) v c =
      source.elim [] (Sum.elim (fun _ => []) ((A).input c).rightMarks) := by
  let index := source.bind (Sum.elim (fun _ => none) some)
  have test (i : Fin ((A).input c).graph.val.rightVertices) :
      (A).vertex c (.inr i) = v ↔ some i = index := by
    rw [selected]
    cases source with
    | none => simp [index]
    | some x =>
      cases x <;> simp [index]
  unfold rightPieceWord
  have filters : (fun i : Fin ((A).input c).graph.val.rightVertices => decide ((A).vertex c (.inr i) = v)) =
      fun i => decide (some i = index) := by
    funext i
    by_cases hit : (A).vertex c (.inr i) = v
    · simp [hit,(test i).mp hit]
    · simp [hit,mt (test i).mpr hit]
  rw [filters,select_fin_word]
  cases source with
  | none => rfl
  | some x => cases x <;> rfl

end SymPlGH.TwoSorted.NativeSeamRosterNames
