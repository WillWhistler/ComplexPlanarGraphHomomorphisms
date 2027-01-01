module

public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvStage
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvRotTyped
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitRot
public import SymPlGH.Paper.Section14RecordMoveWBClearRotate

/-!
# A face of a record listed from another dart, its content rotated (proof of Theorem 14.10, `Clearing`)

Before the pass of a deleted corner whose darts `a`, `b` are listed with `b` first and `a` last, the face is listed
from another dart (`Record.relistPlain`): its darts and their items are rotated by `j`, and its content becomes a new
node, the old content rotated by the letters of the items that move to the end of the reading. The stored form of the
old content is set aside (the rotated content gets its form after the pass, across the string of the moved
stretch).

* `relistPlain_split`: the items of the old content split at the items read first.
* `relistPlain_newLegs`, `relistPlain_newValue`: the items and the value of the new content.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Letters of items -/

theorem relist_length_itemWord (r : Record) (it : RItem) :
    (r.itemWord it).length = (r.program.word it.node).length := by
  unfold Record.itemWord
  split <;> simp [crossWord, length_dualWord'] <;> split <;> simp [length_dualWord']

theorem relist_sum_itemsWord (ws : WordProgram) :
    ∀ {A : List RItem} {L : List (List Item)},
      List.Forall₂ (fun (it : RItem) (l : List Item) => (itemsWord ws l).length = (ws.word it.node).length) A L →
      (itemsWord ws L.flatten).length = (A.map fun it => (ws.word it.node).length).sum
  | [], [], .nil => rfl
  | it :: A, l :: L, .cons h hr => by
    rw [List.flatten_cons, itemsWord, List.flatMap_append, ← itemsWord, ← itemsWord, List.length_append, h,
      relist_sum_itemsWord ws hr]
    simp

theorem relist_length_flatMap_itemWord (r : Record) (l : List RItem) :
    (l.flatMap r.itemWord).length = (l.map fun it => (r.program.word it.node).length).sum := by
  induction l with
  | nil => rfl
  | cons it l ih => simp [List.flatMap_cons, relist_length_itemWord, ih]

theorem relist_item_word_ne {ws : WordProgram} (hne : ∀ p < ws.length, ws.word p ≠ []) {it : Item}
    (h : it.InProgram ws) : it.word ws ≠ [] := by
  rcases it with ⟨i, _ | _⟩ | a
  · exact hne i h
  · simp only [Item.word, WordNode.dualWord, ne_eq, List.map_eq_nil_iff, List.reverse_eq_nil_iff]
    exact hne i h
  · simp [Item.word]

/-- **A list with one entry replaced, mapped to lists**, up to order. -/
theorem relist_flatMap_set_perm {α β : Type} (f : α → List β) (L : List α) {i : ℕ} (hi : i < L.length) (y : α) :
    ((L.set i y).flatMap f ++ f L[i]).Perm (L.flatMap f ++ f y) := by
  classical
  have hL : L = L.take i ++ L[i] :: L.drop (i + 1) := by simp
  have hS : L.set i y = L.take i ++ y :: L.drop (i + 1) := by rw [List.set_eq_take_append_cons_drop, if_pos hi]
  rw [hS]
  conv_rhs => rw [hL]
  rw [List.perm_iff_count]
  intro c
  simp only [List.flatMap_append, List.flatMap_cons, List.count_append]
  omega

theorem relist_flatMap_congr {α β : Type} {f g : α → List β} : ∀ {L : List α}, (∀ x ∈ L, f x = g x) →
    L.flatMap f = L.flatMap g
  | [], _ => rfl
  | x :: L, h => by
    simp only [List.flatMap_cons]
    rw [h x List.mem_cons_self, relist_flatMap_congr fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem relist_below_getD {r : Record} {F i : ℕ} {e : ENode} (h : r.exprs[i]? = some e) :
    r.below (F + 1) i = i :: e.refs.flatMap (r.below F) := by
  rw [below_succ']
  congr 2
  rw [List.getD_eq_getElem?_getD, h]; rfl

namespace Record

variable (r : Record) (fi j : ℕ)

/-- The face at an index. -/
def faceGet : List ℕ × List (List RItem) × ℕ := r.faces.getD fi ([], [], 0)

/-- The items read first in the face `fi`, which move to the end of the reading when it is listed from its `j`-th
dart. -/
def relistFront : List RItem := ((r.faceGet fi).2.1.drop j).reverse.flatten

/-- The items read last in the face `fi`, which come first when it is listed from its `j`-th dart. -/
def relistBack : List RItem := ((r.faceGet fi).2.1.take j).reverse.flatten

/-- The letters of the items read first. -/
def relistLetters : ℕ := ((r.relistFront fi j).flatMap r.itemWord).length

/-- The node of the rotated content. -/
def relistNode : ENode := .rotate (r.faceGet fi).2.2 (r.relistLetters fi j)

/-- The face `fi` listed from its `j`-th dart, with the content `n`. -/
def relistFace (n : ℕ) : List ℕ × List (List RItem) × ℕ :=
  ((r.faceGet fi).1.rotate j, (r.faceGet fi).2.1.rotate j, n)

/-- **The face `fi` listed from its `j`-th dart**: its darts and items rotated by `j`, its content the old content
rotated by the letters of the items read first (a new node), the form of the old content set aside. -/
def relistPlain : Record :=
  { r with
    faces := r.faces.set fi (r.relistFace fi j r.exprs.length)
    exprs := r.exprs ++ [r.relistNode fi j]
    forms := r.forms.filter fun fm => fm.node ≠ (r.faceGet fi).2.2 }

end Record

section Basic

variable {r : Record} {fi j : ℕ}

@[simp] theorem relistPlain_program : (r.relistPlain fi j).program = r.program := rfl
@[simp] theorem relistPlain_graph : (r.relistPlain fi j).graph = r.graph := rfl
@[simp] theorem relistPlain_vertexTrees : (r.relistPlain fi j).vertexTrees = r.vertexTrees := rfl
@[simp] theorem relistPlain_stretches : (r.relistPlain fi j).stretches = r.stretches := rfl
@[simp] theorem relistPlain_q : (r.relistPlain fi j).q = r.q := rfl
theorem relistPlain_exprs : (r.relistPlain fi j).exprs = r.exprs ++ [r.relistNode fi j] := rfl
theorem relistPlain_faces : (r.relistPlain fi j).faces = r.faces.set fi (r.relistFace fi j r.exprs.length) := rfl
theorem relistPlain_forms : (r.relistPlain fi j).forms = r.forms.filter fun fm => fm.node ≠ (r.faceGet fi).2.2 := rfl

theorem relistPlain_trees : (r.relistPlain fi j).trees = r.trees := rfl
theorem relistPlain_rtrees : (r.relistPlain fi j).rtrees = r.rtrees := rfl

theorem relistPlain_length : (r.relistPlain fi j).exprs.length = r.exprs.length + 1 := by
  simp [relistPlain_exprs]

theorem relistPlain_extends : r.Extends (r.relistPlain fi j) := ⟨⟨[], by simp⟩, ⟨_, relistPlain_exprs⟩⟩

theorem relistPlain_eq_push : (r.relistPlain fi j).exprs = (r.pushExprs [r.relistNode fi j]).exprs := by
  rw [Record.pushExprs_exprs]; rfl

theorem relistPlain_nodeValue (K : RecordKit) (i : ℕ) :
    nodeValue K (r.relistPlain fi j) i = nodeValue K (r.pushExprs [r.relistNode fi j]) i :=
  nodeValue_eq_of K (by rw [Record.pushExprs_program]; rfl) relistPlain_eq_push i

theorem relistPlain_exprLegs (K : RecordKit) (i : ℕ) :
    (r.relistPlain fi j).exprLegs K i = (r.pushExprs [r.relistNode fi j]).exprLegs K i :=
  exprLegs_eq_of K (by rw [Record.pushExprs_program]; rfl) relistPlain_eq_push i

theorem faceGet_eq (hfi : fi < r.faces.length) : r.faceGet fi = r.faces[fi] := List.getD_eq_getElem _ _ hfi

theorem faceGet_mem (hfi : fi < r.faces.length) : r.faceGet fi ∈ r.faces := by
  rw [faceGet_eq hfi]; exact List.getElem_mem hfi

/-- The reading of the face splits into the items read first and those read last. -/
theorem relist_reading (hj : j ≤ (r.faceGet fi).2.1.length) :
    Record.faceReading (r.faceGet fi) = r.relistFront fi j ++ r.relistBack fi j := by
  unfold Record.faceReading Record.relistFront Record.relistBack
  rw [(reverse_rotate_split _ j hj).2, List.flatten_append]

/-- The reading of the face listed from its `j`-th dart. -/
theorem relist_reading' (hj : j ≤ (r.faceGet fi).2.1.length) (n : ℕ) :
    Record.faceReading (r.relistFace fi j n) = r.relistBack fi j ++ r.relistFront fi j := by
  unfold Record.faceReading Record.relistFront Record.relistBack Record.relistFace
  simp only
  rw [(reverse_rotate_split _ j hj).1, List.flatten_append]

/-- The faces of the relisted record: the face `fi` listed from its `j`-th dart, the others kept. -/
theorem mem_relistPlain_faces {f : List ℕ × List (List RItem) × ℕ} (h : f ∈ (r.relistPlain fi j).faces) :
    f = r.relistFace fi j r.exprs.length ∨ ∃ i, ∃ hi : i < r.faces.length, i ≠ fi ∧ r.faces[i] = f := by
  rw [relistPlain_faces] at h
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem h
  rw [List.getElem_set] at e
  split at e
  · exact Or.inl e.symm
  · rename_i hne
    exact Or.inr ⟨i, by simpa using hi, Ne.symm hne, e⟩

end Basic

section Content

variable {K : RecordKit} {letters : List ℕ} {r : Record} {fi j : ℕ}
  (hS : StageInv K letters r) (hfi : fi < r.faces.length) (hj : j ≤ (r.faceGet fi).2.1.length)
include hS hfi hj

/-- **The items of the old content split at the items read first**: the items of the items read first, with as many
letters as they have, then the others; the items are nonempty nodes of the program. -/
theorem relistPlain_split :
    ∃ TA TB : List Item, r.exprLegs K (r.faceGet fi).2.2 = some ([], TA ++ TB) ∧
      (itemsWord r.program TA).length = r.relistLetters fi j ∧ (∀ it ∈ TA, it.word r.program ≠ []) ∧
      (∀ it ∈ TA ++ TB, it.InProgram r.program) ∧
      itemsWord r.program TA = (r.relistFront fi j).flatMap r.itemWord ∧
      itemsWord r.program TB = (r.relistBack fi j).flatMap r.itemWord ∧
      (∃ itsA itsB : List (List Item), TA = itsA.flatten ∧ TB = itsB.flatten ∧
        List.Forall₂ (fun (it : RItem) (l : List Item) =>
          (itemsWord r.program l).length = (r.program.word it.node).length) (r.relistFront fi j) itsA ∧
        List.Forall₂ (fun (it : RItem) (l : List Item) =>
          (itemsWord r.program l).length = (r.program.word it.node).length) (r.relistBack fi j) itsB) := by
  have hm := faceGet_mem hfi
  obtain ⟨its, hl, hF⟩ := hS.contentItems _ hm
  rw [relist_reading hj] at hF
  have hc : (r.faceGet fi).2.2 < r.exprs.length := lt_of_exprLegs_some hl
  obtain ⟨src, tgt, he, -, ht, hon⟩ := hS.typed _ hc
  rw [hl] at he
  cases he
  have hW := hS.contentWord _ hm
  rw [relist_reading hj, List.flatMap_append] at hW
  set A := r.relistFront fi j
  set n := A.length
  have hF₁ := List.forall₂_take n hF
  rw [List.take_left' rfl] at hF₁
  have hF₂ := List.forall₂_drop n hF
  rw [List.drop_left' rfl] at hF₂
  have hsplit : its.flatten = (its.take n).flatten ++ (its.drop n).flatten := by
    rw [← List.flatten_append, List.take_append_drop]
  have e : itemsWord r.program (its.take n).flatten ++ itemsWord r.program (its.drop n).flatten =
      A.flatMap r.itemWord ++ (r.relistBack fi j).flatMap r.itemWord := by
    rw [← hW, ← ht, hsplit]; simp [itemsWord, List.flatMap_append]
  have hlen : (itemsWord r.program (its.take n).flatten).length = (A.flatMap r.itemWord).length := by
    rw [relist_sum_itemsWord r.program hF₁, relist_length_flatMap_itemWord]
  have e' := List.append_inj e hlen
  refine ⟨(its.take n).flatten, (its.drop n).flatten, by rw [hl, hsplit], hlen, ?_, ?_, e'.1, e'.2,
    its.take n, its.drop n, rfl, rfl, hF₁, hF₂⟩
  · intro it hit
    exact relist_item_word_ne hS.wordsNonempty (hon it (List.mem_append_right _ (hsplit ▸ List.mem_append_left _ hit)))
  · intro it hit
    rw [← hsplit] at hit
    exact hon it (List.mem_append_right _ hit)

omit hfi hj in
/-- **The items of the new content**: the items read last, then those read first. -/
theorem relistPlain_newLegs (hK : K.DetachedLocal) {TA TB : List Item} (hl : r.exprLegs K (r.faceGet fi).2.2 = some ([], TA ++ TB))
    (hlen : (itemsWord r.program TA).length = r.relistLetters fi j) (hne : ∀ it ∈ TA, it.word r.program ≠ []) :
    (r.relistPlain fi j).exprLegs K r.exprs.length = some ([], TB ++ TA) := by
  have hc : (r.faceGet fi).2.2 < r.exprs.length := lt_of_exprLegs_some hl
  have hold : (r.pushExprs [r.relistNode fi j]).exprLegs K (r.faceGet fi).2.2 = some ([], TA ++ TB) := by
    rw [← relistPlain_exprLegs, exprLegs_extend hK relistPlain_extends hS.backward
      hS.exprsBelow (itemsOn_of_wellTyped hS.typed) _ hc, hl]
  rw [relistPlain_exprLegs, show r.exprs.length = r.exprs.length + 0 from rfl,
    exprLegs_pushExprs_at K r [r.relistNode fi j] 0 (by simp)]
  simp only [Record.relistNode] at hold
  simp only [List.getElem_cons_zero, Record.relistNode, ENode.legs, Nat.add_zero, if_pos hc]
  rw [hold]
  simp only [Option.bind_some, if_true]
  rw [← hlen, splitItems_of_append _ _ _ hne]
  rfl

end Content

end SymPlGH.Paper.Section14Record
