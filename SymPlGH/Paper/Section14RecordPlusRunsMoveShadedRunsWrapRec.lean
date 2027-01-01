module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsCups
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsRot

/-!
# The record of a placed cup with its crossing (Lemma 14.39(d))

A cup of a string placed in the content of the face `fa`, with the items of the string moved from the face `fW` and
joined to their old places by a new crossing `K₀` by the node `Y` (`Record.cupWrap`): the record `r` with a tree of
its own for the crossing (the direct passage), the face `fa` reading `Ra` and holding the new content `c'`, and the
face `fW` reading `Rw`, with its content. The program, the expressions and the other faces stay. This file gives the
crossings, readout leaves, passages, faces and readings of the new record.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **A cup of a string placed in the face `fa`, the string moved from the face `fW`**, with the new crossing `K₀`
by `Y` as a tree of its own. -/
def Record.cupWrap (r : Record) (fa fW : ℕ) (Ra Rw : List RItem) (c' K₀ Y : ℕ) : Record :=
  { r with
    vertexTrees := r.vertexTrees ++ [(0, .crossing K₀ Y false (.equality .nil))]
    faces := (r.faces.set fa ((r.faces.getD fa ([], [], 0)).1, [Ra], c')).set fW
      ((r.faces.getD fW ([], [], 0)).1, [Rw], (r.faces.getD fW ([], [], 0)).2.2) }

theorem faceReading_single (ds : List ℕ) (R : List RItem) (c : ℕ) : Record.faceReading (ds, [R], c) = R := by
  simp [Record.faceReading]

/-- A lookup past an entry of another key. -/
theorem lookup_mid_ne {β : Type} {κ K₀ : ℕ} (h : κ ≠ K₀) (v : β) :
    ∀ (A B : List (ℕ × β)), (A ++ (K₀, v) :: B).lookup κ = (A ++ B).lookup κ
  | [], B => by
    have e : (κ == K₀) = false := by simpa using h
    simp [List.lookup, e]
  | (k, w) :: A, B => by
    simp only [List.cons_append, List.lookup]
    split
    · rfl
    · exact lookup_mid_ne h v A B

/-- A lookup of a key that the list before does not hold. -/
theorem lookup_mid_self {β : Type} {K₀ : ℕ} (v : β) :
    ∀ (A B : List (ℕ × β)), K₀ ∉ A.map Prod.fst → (A ++ (K₀, v) :: B).lookup K₀ = some v
  | [], B, _ => by simp [List.lookup]
  | (k, w) :: A, B, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.cons_append, List.lookup]
    have : (K₀ == k) = false := by simpa using fun e => h.1 e
    rw [this]
    exact lookup_mid_self v A B h.2

theorem reduceOption_map_none {α β : Type} {g : α → Option β} :
    ∀ {l : List α}, (∀ t ∈ l, g t = none) → (l.map g).reduceOption = []
  | [], _ => rfl
  | a :: l, h => by
    rw [List.map_cons, h a List.mem_cons_self, List.reduceOption_cons_of_none]
    exact reduceOption_map_none fun t ht => h t (List.mem_cons_of_mem _ ht)

namespace Record

variable (r : Record) (fa fW : ℕ) (Ra Rw : List RItem) (c' K₀ Y : ℕ)

theorem cupWrap_program : (r.cupWrap fa fW Ra Rw c' K₀ Y).program = r.program := rfl
theorem cupWrap_exprs : (r.cupWrap fa fW Ra Rw c' K₀ Y).exprs = r.exprs := rfl
theorem cupWrap_stretches : (r.cupWrap fa fW Ra Rw c' K₀ Y).stretches = r.stretches := rfl
theorem cupWrap_forms : (r.cupWrap fa fW Ra Rw c' K₀ Y).forms = r.forms := rfl

theorem cupWrap_trees : (r.cupWrap fa fW Ra Rw c' K₀ Y).trees =
    r.vertexTrees.map Prod.snd ++ RTree.crossing K₀ Y false (.equality .nil) ::
      r.stretches.flatMap fun s => s.2.map Prod.snd := by
  simp [Record.cupWrap, Record.trees]

theorem cupWrap_rtrees : (r.cupWrap fa fW Ra Rw c' K₀ Y).rtrees =
    r.vertexTrees.map Prod.snd ++ RTree.crossing K₀ Y false (.equality .nil) ::
      r.stretches.flatMap fun s => s.2.map Prod.snd := by
  simp [Record.cupWrap, Record.rtrees]

theorem cupWrap_cross (x : ℕ × ℕ) :
    x ∈ Record.crossingItems (r.cupWrap fa fW Ra Rw c' K₀ Y) ↔ x = (K₀, Y) ∨ x ∈ Record.crossingItems r := by
  unfold Record.crossingItems
  rw [cupWrap_trees, Record.trees_split]; unfold Record.stretchTrees
  simp only [List.flatMap_append, List.flatMap_cons, List.mem_append, RTree.crossingsKN, RForest.crossingsKN,
    List.mem_cons, List.not_mem_nil, or_false]
  tauto

theorem cupWrap_reads : Record.readoutItems (r.cupWrap fa fW Ra Rw c' K₀ Y) = Record.readoutItems r := by
  unfold Record.readoutItems
  rw [cupWrap_trees, Record.trees_split]; unfold Record.stretchTrees
  simp [RTree.readoutsKND, RForest.readoutsKND]

theorem cupWrap_invs : Record.crossingInvs (r.cupWrap fa fW Ra Rw c' K₀ Y) =
    (r.vertexTrees.map Prod.snd).flatMap RTree.crossingsKI ++ (K₀, false) ::
      (r.stretches.flatMap fun s => s.2.map Prod.snd).flatMap RTree.crossingsKI := by
  unfold Record.crossingInvs
  rw [cupWrap_trees]
  simp [RTree.crossingsKI, RForest.crossingsKI]

theorem crossingInvs_split : Record.crossingInvs r =
    (r.vertexTrees.map Prod.snd).flatMap RTree.crossingsKI ++
      (r.stretches.flatMap fun s => s.2.map Prod.snd).flatMap RTree.crossingsKI := by
  unfold Record.crossingInvs; rw [Record.trees_split, List.flatMap_append]; rfl

theorem cupWrap_lookup_ne {κ : ℕ} (h : κ ≠ K₀) :
    (Record.crossingInvs (r.cupWrap fa fW Ra Rw c' K₀ Y)).lookup κ = (Record.crossingInvs r).lookup κ := by
  rw [cupWrap_invs, crossingInvs_split, lookup_mid_ne h]

theorem cupWrap_lookup_self (h : K₀ ∉ (Record.crossingInvs r).map Prod.fst) :
    (Record.crossingInvs (r.cupWrap fa fW Ra Rw c' K₀ Y)).lookup K₀ = some false := by
  rw [cupWrap_invs]
  refine lookup_mid_self false _ _ fun hm => h ?_
  rw [crossingInvs_split, List.map_append]
  exact List.mem_append_left _ hm

theorem cupWrap_sideDual_ne {κ : ℕ} (h : κ ≠ K₀) (c : ℕ) :
    Record.sideDual (r.cupWrap fa fW Ra Rw c' K₀ Y) κ c = Record.sideDual r κ c := by
  unfold Record.sideDual; rw [cupWrap_lookup_ne r fa fW Ra Rw c' K₀ Y h]

theorem cupWrap_itemLen : Record.itemLen Cat (r.cupWrap fa fW Ra Rw c' K₀ Y) = Record.itemLen Cat r := rfl

theorem cupWrap_invOf_ne {κ : ℕ} (h : κ ≠ K₀) :
    ((r.cupWrap fa fW Ra Rw c' K₀ Y).rtrees.map (RTree.invOf κ)).reduceOption =
      (r.rtrees.map (RTree.invOf κ)).reduceOption := by
  rw [cupWrap_rtrees]
  unfold Record.rtrees
  have e : RTree.invOf κ (RTree.crossing K₀ Y false (.equality .nil)) = none := by
    simp [RTree.invOf, RForest.invOf, Ne.symm h]
  simp [List.map_append, List.reduceOption_append, e, List.reduceOption_cons_of_none]

theorem cupWrap_itemWord_ne {it : RItem} (h : it.key ≠ K₀) :
    (r.cupWrap fa fW Ra Rw c' K₀ Y).itemWord it = r.itemWord it := by
  unfold Record.itemWord
  rw [cupWrap_invOf_ne r fa fW Ra Rw c' K₀ Y h, cupWrap_program]

theorem cupWrap_itemOf_ne {it : RItem} (h : it.key ≠ K₀) :
    (r.cupWrap fa fW Ra Rw c' K₀ Y).itemOf it = r.itemOf it := by
  unfold Record.itemOf
  rw [cupWrap_invOf_ne r fa fW Ra Rw c' K₀ Y h]

theorem cupWrap_invOf_self (h : ∀ t ∈ r.rtrees, RTree.invOf K₀ t = none) :
    ((r.cupWrap fa fW Ra Rw c' K₀ Y).rtrees.map (RTree.invOf K₀)).reduceOption = [false] := by
  rw [cupWrap_rtrees]
  have e : RTree.invOf K₀ (RTree.crossing K₀ Y false (.equality .nil)) = some false := by simp [RTree.invOf]
  have h₁ : ∀ t ∈ r.vertexTrees.map Prod.snd, RTree.invOf K₀ t = none := fun t ht =>
    h t (List.mem_append_left _ ht)
  have h₂ : ∀ t ∈ r.stretches.flatMap (fun s => s.2.map Prod.snd), RTree.invOf K₀ t = none := fun t ht =>
    h t (List.mem_append_right _ ht)
  rw [List.map_append, List.map_cons, e, List.reduceOption_append, List.reduceOption_cons_of_some,
    reduceOption_map_none h₁, reduceOption_map_none h₂]
  rfl

theorem cupWrap_faces_length (hfa : fa < r.faces.length) (hfW : fW < r.faces.length) :
    (r.cupWrap fa fW Ra Rw c' K₀ Y).faces.length = r.faces.length := by
  simp [Record.cupWrap]

theorem cupWrap_getD_W (hfa : fa < r.faces.length) (hfW : fW < r.faces.length) :
    (r.cupWrap fa fW Ra Rw c' K₀ Y).faces.getD fW ([], [], 0) =
      ((r.faces.getD fW ([], [], 0)).1, [Rw], (r.faces.getD fW ([], [], 0)).2.2) := by
  show ((r.faces.set fa _).set fW _).getD fW ([], [], 0) = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simpa using hfW)]; rfl

theorem cupWrap_getD_A (hne : fa ≠ fW) (hfa : fa < r.faces.length) :
    (r.cupWrap fa fW Ra Rw c' K₀ Y).faces.getD fa ([], [], 0) =
      ((r.faces.getD fa ([], [], 0)).1, [Ra], c') := by
  show ((r.faces.set fa _).set fW _).getD fa ([], [], 0) = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne), List.getElem?_set_self hfa]; rfl

theorem cupWrap_getD_O {f : ℕ} (h₁ : f ≠ fa) (h₂ : f ≠ fW) :
    (r.cupWrap fa fW Ra Rw c' K₀ Y).faces.getD f ([], [], 0) = r.faces.getD f ([], [], 0) := by
  show ((r.faces.set fa _).set fW _).getD f ([], [], 0) = _
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_set_ne (Ne.symm h₂), List.getElem?_set_ne (Ne.symm h₁)]

theorem cupWrap_content_W (hfa : fa < r.faces.length) (hfW : fW < r.faces.length) :
    Record.faceContent (r.cupWrap fa fW Ra Rw c' K₀ Y) fW = Record.faceContent r fW := by
  unfold Record.faceContent; rw [cupWrap_getD_W r fa fW Ra Rw c' K₀ Y hfa hfW]

theorem cupWrap_content_A (hne : fa ≠ fW) (hfa : fa < r.faces.length) :
    Record.faceContent (r.cupWrap fa fW Ra Rw c' K₀ Y) fa = c' := by
  unfold Record.faceContent; rw [cupWrap_getD_A r fa fW Ra Rw c' K₀ Y hne hfa]

theorem cupWrap_content_O {f : ℕ} (h₁ : f ≠ fa) (h₂ : f ≠ fW) :
    Record.faceContent (r.cupWrap fa fW Ra Rw c' K₀ Y) f = Record.faceContent r f := by
  unfold Record.faceContent; rw [cupWrap_getD_O r fa fW Ra Rw c' K₀ Y h₁ h₂]

theorem cupWrap_slots_W (hfa : fa < r.faces.length) (hfW : fW < r.faces.length) :
    Record.readingSlots Cat (r.cupWrap fa fW Ra Rw c' K₀ Y) fW = Record.itemSlots Cat r Rw := by
  rw [readingSlots_eq_itemSlots, cupWrap_getD_W r fa fW Ra Rw c' K₀ Y hfa hfW, faceReading_single]; rfl

theorem cupWrap_slots_A (hne : fa ≠ fW) (hfa : fa < r.faces.length) :
    Record.readingSlots Cat (r.cupWrap fa fW Ra Rw c' K₀ Y) fa = Record.itemSlots Cat r Ra := by
  rw [readingSlots_eq_itemSlots, cupWrap_getD_A r fa fW Ra Rw c' K₀ Y hne hfa, faceReading_single]; rfl

theorem cupWrap_slots_O {f : ℕ} (h₁ : f ≠ fa) (h₂ : f ≠ fW) :
    Record.readingSlots Cat (r.cupWrap fa fW Ra Rw c' K₀ Y) f = Record.readingSlots Cat r f := by
  rw [readingSlots_eq_itemSlots, readingSlots_eq_itemSlots, cupWrap_getD_O r fa fW Ra Rw c' K₀ Y h₁ h₂]; rfl

end Record

end SymPlGH.Paper.Section14Record
