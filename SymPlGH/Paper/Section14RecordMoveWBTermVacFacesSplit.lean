module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacContentRecord

/-!
# The unshaded bigon on records: the reading of the face beyond the stem (Theorem 14.10, `The content`)

The reading of the face beyond the stem after `Record.vacTrees` is its old reading with the far side of the joined
crossing in place of the far side of the old crossing (`vacSplit_cross`) or inserted at its place (`vacSplit_none`).
`Record.vacSplit` cuts the reading there: the old reading is `Y₁ Y₂` (with the old far side first in `Y₂` when there is
an old crossing).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

theorem modify_at_length {α : Type} (f : α → α) (l : α) (Q : List α) :
    ∀ P : List α, (P ++ l :: Q).modify P.length f = P ++ f l :: Q
  | [] => by simp
  | a :: P => by simp [modify_at_length f l Q P]

/-- **Inserting an item into an entry** inserts it into the reading. -/
theorem faceReading_modify_ins (E : List (List RItem)) (j m : ℕ) (x : RItem) (hj : j < E.length) :
    ∃ A B, E.reverse.flatten = A ++ B ∧
      (E.modify j (fun l => l.take m ++ x :: l.drop m)).reverse.flatten = A ++ x :: B := by
  obtain ⟨P, l, Q, hE, hP⟩ : ∃ P l Q, E = P ++ l :: Q ∧ P.length = j :=
    ⟨E.take j, E[j], E.drop (j + 1), by simp, by simp; omega⟩
  subst hE
  have hm : (P ++ l :: Q).modify P.length (fun l => l.take m ++ x :: l.drop m) =
      P ++ (l.take m ++ x :: l.drop m) :: Q := by
    exact modify_at_length _ l Q P
  rw [← hP, hm]
  refine ⟨Q.reverse.flatten ++ l.take m, l.drop m ++ P.reverse.flatten, ?_, ?_⟩
  · simp only [List.reverse_append, List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.append_assoc]
    conv_lhs => rw [← List.take_append_drop m l]
    simp only [List.append_assoc]
  · simp only [List.reverse_append, List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.append_assoc, List.cons_append, List.nil_append]

/-- `findIdx` of the first item satisfying `p`, after items that do not. -/
theorem findIdx_append_cons {α : Type} (p : α → Bool) (A B : List α) (x : α) (hA : ∀ a ∈ A, p a = false)
    (hx : p x = true) : (A ++ x :: B).findIdx p = A.length := by
  induction A with
  | nil => simp [List.findIdx_cons, hx]
  | cons a A ih =>
    simp only [List.cons_append, List.findIdx_cons, hA a List.mem_cons_self, cond_false, List.length_cons]
    rw [ih fun b hb => hA b (List.mem_cons_of_mem _ hb)]
    simp

theorem faceReading_mapItems (f : List ℕ × List (List RItem) × ℕ) (g : RItem → RItem) (c : ℕ) :
    Record.faceReading (f.1, f.2.1.map (List.map g), c) = (Record.faceReading f).map g := by
  simp [Record.faceReading, List.map_flatten, List.map_reverse]

section Split

variable {r : Record} {i : ℕ} {M : Letter}

/-- **The reading of the face beyond, with a crossing above the leaf**: the far side of the old crossing is renamed,
and `vacSplit` cuts there. -/
theorem vacSplit_cross {κ p : ℕ} {inv : Bool} (hc : r.vacCross i = some (κ, p, inv))
    {A B : List RItem}
    (hrd : Record.faceReading (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)) =
      A ++ ⟨κ, some true, p⟩ :: B)
    (hA : ∀ it ∈ A, it.key ≠ κ ∧ it.key ≠ r.vacFreshKey) (hB : ∀ it ∈ B, it.key ≠ κ) :
    r.vacSplit i M = (A, ⟨κ, some true, p⟩ :: B) ∧
      Record.faceReading ((r.vacTrees i M).faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)) =
        A ++ ⟨r.vacFreshKey, some true, vacNode r.program.length (r.vacCross i)⟩ :: B := by
  have hfaces : (r.vacTrees i M).faces = r.faces.map fun f =>
      (f.1, f.2.1.map (List.map (RItem.vacRename κ r.vacFreshKey (vacNode r.program.length (r.vacCross i)))), f.2.2) := by
    simp only [Record.vacTrees, hc]
  have hrd' : Record.faceReading ((r.vacTrees i M).faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)) =
      A ++ ⟨r.vacFreshKey, some true, vacNode r.program.length (r.vacCross i)⟩ :: B := by
    rw [hfaces, List.getD_eq_getElem?_getD, List.getElem?_map]
    rcases h : r.faces[r.vacFaceIdx (r.graph.vacKb i)]? with _ | f
    · rw [List.getD_eq_getElem?_getD, h] at hrd
      simp [Record.faceReading] at hrd
    · rw [List.getD_eq_getElem?_getD, h] at hrd
      simp only [Option.map_some, Option.getD_some] at hrd ⊢
      rw [faceReading_mapItems, hrd]
      simp only [List.map_append, List.map_cons]
      have e₁ : A.map (RItem.vacRename κ r.vacFreshKey (vacNode r.program.length (r.vacCross i))) = A :=
        (List.map_congr_left (g := id) fun it hit => by simp [RItem.vacRename, (hA it hit).1]).trans (List.map_id _)
      have e₂ : B.map (RItem.vacRename κ r.vacFreshKey (vacNode r.program.length (r.vacCross i))) = B :=
        (List.map_congr_left (g := id) fun it hit => by simp [RItem.vacRename, hB it hit]).trans (List.map_id _)
      rw [e₁, e₂]
      simp [RItem.vacRename]
  refine ⟨?_, hrd'⟩
  simp only [Record.vacSplit]
  rw [hrd', findIdx_append_cons _ A B _ (fun a ha => by simp [(hA a ha).2]) (by simp)]
  simp [hc]

/-- **The reading of the face beyond, without a crossing above the leaf**: the far side of the new crossing is
inserted, and `vacSplit` cuts there. -/
theorem vacSplit_none (hc : r.vacCross i = none) (hfj : r.vacFaceIdx (r.graph.vacKb i) < r.faces.length)
    (hφ : r.graph.vacPhi i ∉ (r.faces[r.vacFaceIdx (r.graph.vacKb i)]).1)
    (hvb : r.graph.vacBeyond i ∈ (r.faces[r.vacFaceIdx (r.graph.vacKb i)]).1)
    (hlen : (r.faces[r.vacFaceIdx (r.graph.vacKb i)]).2.1.length = (r.faces[r.vacFaceIdx (r.graph.vacKb i)]).1.length)
    (hold : ∀ it ∈ Record.faceReading (r.faces[r.vacFaceIdx (r.graph.vacKb i)]), it.key ≠ r.vacFreshKey) :
    ∃ A B, Record.faceReading (r.faces[r.vacFaceIdx (r.graph.vacKb i)]) = A ++ B ∧
      r.vacSplit i M = (A, B) ∧
      Record.faceReading ((r.vacTrees i M).faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)) =
        A ++ ⟨r.vacFreshKey, some true, vacNode r.program.length (r.vacCross i)⟩ :: B := by
  set f := r.faces[r.vacFaceIdx (r.graph.vacKb i)] with hf
  have hfaces : (r.vacTrees i M).faces = r.faces.map (vacInsert r i r.vacFreshKey (vacNode r.program.length (r.vacCross i))) := by
    simp only [Record.vacTrees, hc]
  have hget : (r.vacTrees i M).faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0) =
      vacInsert r i r.vacFreshKey (vacNode r.program.length (r.vacCross i)) f := by
    rw [hfaces, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hfj]; rfl
  have hidx : f.1.idxOf (nextIn f.1 (r.graph.vacBeyond i)) < f.2.1.length := by
    rw [hlen]
    unfold nextIn
    have hpos : 0 < f.1.length := List.length_pos_of_mem hvb
    have hm : (f.1.idxOf (r.graph.vacBeyond i) + 1) % f.1.length < f.1.length := Nat.mod_lt _ hpos
    rw [List.getD_eq_getElem _ _ hm]
    exact List.idxOf_lt_length_of_mem (List.getElem_mem _)
  obtain ⟨A, B, h₁, h₂⟩ := faceReading_modify_ins f.2.1 (f.1.idxOf (nextIn f.1 (r.graph.vacBeyond i)))
    (r.stretchItems (r.graph.R (nextIn f.1 (r.graph.vacBeyond i)))).length
    ⟨r.vacFreshKey, some true, vacNode r.program.length (r.vacCross i)⟩ hidx
  have hrd' : Record.faceReading ((r.vacTrees i M).faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)) =
      A ++ ⟨r.vacFreshKey, some true, vacNode r.program.length (r.vacCross i)⟩ :: B := by
    rw [hget]
    unfold vacInsert
    simp only [hφ, ↓reduceIte, hvb]
    exact h₂
  refine ⟨A, B, h₁, ?_, hrd'⟩
  have hA : ∀ a ∈ A, a.key ≠ r.vacFreshKey := fun a ha => hold a (by
    show a ∈ f.2.1.reverse.flatten; rw [h₁]; exact List.mem_append_left _ ha)
  simp only [Record.vacSplit]
  rw [hrd', findIdx_append_cons _ A B _ (fun a ha => by simp [hA a ha]) (by simp)]
  simp [hc]

end Split

end SymPlGH.Paper.Section14Record
