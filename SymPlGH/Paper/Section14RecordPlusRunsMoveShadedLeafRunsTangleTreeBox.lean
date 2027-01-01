module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleSlotsConverse
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBoxFace
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCloseDiagram

/-!
# A tree put into a box (Lemma 14.39(d), Lemma 14.40, Lemma 14.22)

A tree `t` of a record `r` is put into a box (`Record.TreeBox`): in the record `r'` with the same program and
expressions, `t` is replaced by standalone crossings, one for each item `i` of `t` with a fresh key `kf i` and the
node of the item; every face of `r` reads, where it read the item `i`, the near side of its crossing; and a new last
face reads the far sides of these crossings, the items backwards, and holds a box: a tangle with no source whose places
are paired as the map of `t` pairs them.

Read backwards, the `j`-th letter of the new face is the far letter `k` of the crossing of an item `i` exactly where
the `j`-th letter of the items of `t` read backwards is the letter `L - 1 - k` of the item `i`
(`boxSlots_treeSlots`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- **Two lists of blocks of equal lengths**: a place of the first concatenation and the same place of the second lie in
the same block at the same place. -/
theorem flatMap_getD_blocks {α β : Type} (A : ℕ → List α) (B : ℕ → List β) (hAB : ∀ i, (A i).length = (B i).length)
    (x : α) (y : β) : ∀ (l : List ℕ) (j : ℕ), j < (l.flatMap A).length →
      ∃ i ∈ l, ∃ k, k < (A i).length ∧ (l.flatMap A).getD j x = (A i).getD k x ∧
        (l.flatMap B).getD j y = (B i).getD k y
  | [], j, h => by simp at h
  | i :: l, j, h => by
    simp only [List.flatMap_cons, List.length_append] at h ⊢
    by_cases hj : j < (A i).length
    · refine ⟨i, List.mem_cons_self, j, hj, ?_, ?_⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hj, ← List.getD_eq_getElem?_getD]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [← hAB]; exact hj),
          ← List.getD_eq_getElem?_getD]
    · obtain ⟨i', hi', k, hk, h1, h2⟩ := flatMap_getD_blocks A B hAB x y l (j - (A i).length) (by omega)
      refine ⟨i', List.mem_cons_of_mem _ hi', k, hk, ?_, ?_⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD, h1]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [← hAB]; omega), ← hAB,
          ← List.getD_eq_getElem?_getD, h2]

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- The item `i` of a tree. -/
def tItem (t : RTree) (i : ℕ) : RItem := t.ritems.getD i ⟨0, none, 0⟩

/-- The index of the item of a tree with the key `κ` and the side code `c`. -/
def tIdx (t : RTree) (κ c : ℕ) : ℕ := t.ritems.findIdx fun it => decide (it.key = κ ∧ it.sideCode = c)

/-- **The letters of the new face**: the far letters of the crossings of the items, the items backwards. -/
def boxSlots (r : Record) (t : RTree) (kf : ℕ → ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range t.ritems.length).reverse.flatMap fun i =>
    (List.range (Record.itemLen Cat r (tItem t i).node)).map fun k => (kf i, 1, k)

/-- The letter at which a face of `r'` reads a letter of a face of `r`: the near side of the crossing of an item of
`t`, the letter itself otherwise. -/
def nearSlot (t : RTree) (kf : ℕ → ℕ) (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if s.1 ∈ t.keys then (kf (tIdx t s.1 s.2.1), 0, s.2.2) else s

/-- **A tree put into a box** (see the head of the file). -/
structure Record.TreeBox (r r' : Record) (t : RTree) (kf : ℕ → ℕ) (π : TPt → TPt) : Prop where
  prog : r'.program = r.program
  exprs : r'.exprs = r.exprs
  flen : r'.faces.length = r.faces.length + 1
  content : ∀ f, f < r.faces.length → Record.faceContent r' f = Record.faceContent r f
  tmem : t ∈ r.trees
  tkeys : t.keys.Nodup
  slotOK : SlotOK r t
  back : Backward r.program
  ownC : ∀ κ p, (κ, p) ∈ Record.crossingItems r → κ ∈ t.keys → (κ, p) ∈ t.crossingsKN
  ownR : ∀ κ p d, (κ, p, d) ∈ Record.readoutItems r → κ ∈ t.keys → (κ, p, d) ∈ t.readoutsKND
  crossNew : ∀ κ p, (κ, p) ∈ Record.crossingItems r' ↔ ((κ, p) ∈ Record.crossingItems r ∧ κ ∉ t.keys) ∨
    ∃ i, i < t.ritems.length ∧ κ = kf i ∧ p = (tItem t i).node
  readNew : ∀ κ p d, (κ, p, d) ∈ Record.readoutItems r' ↔ (κ, p, d) ∈ Record.readoutItems r ∧ κ ∉ t.keys
  freshInj : ∀ i j, i < t.ritems.length → j < t.ritems.length → kf i = kf j → i = j
  freshC : ∀ i p, i < t.ritems.length → (kf i, p) ∉ Record.crossingItems r
  freshR : ∀ i p d, i < t.ritems.length → (kf i, p, d) ∉ Record.readoutItems r
  readT : ∀ f, f < r.faces.length → ∀ s ∈ Record.readingSlots Cat r f, s.1 ∈ t.keys →
    ∃ i, i < t.ritems.length ∧ (tItem t i).key = s.1 ∧ (tItem t i).sideCode = s.2.1
  readFresh : ∀ f, f < r.faces.length → ∀ s ∈ Record.readingSlots Cat r f, ∀ i, i < t.ritems.length → s.1 ≠ kf i
  slotsOld : ∀ f, f < r.faces.length → Record.readingSlots Cat r' f = (Record.readingSlots Cat r f).map (nearSlot t kf)
  slotsBox : Record.readingSlots Cat r' r.faces.length = boxSlots Cat r t kf
  tangle : Tangle (Cat.plusProgram r'.program) (Record.nodeTagged Cat K r' (Record.faceContent r' r.faces.length)) 0 π
  src : (runSrc (Cat.plusProgram r'.program)
    (Record.nodeTagged Cat K r' (Record.faceContent r' r.faces.length)) 0).length = 0
  tgt : (runTgt (Cat.plusProgram r'.program)
    (Record.nodeTagged Cat K r' (Record.faceContent r' r.faces.length)) 0).length = mapTreeLen Cat r.program t
  pair : ∀ j, j < mapTreeLen Cat r.program t → (match mapTreePart Cat r.program t j with
    | some j' => π (.t j) = .t j'
    | none => ∃ x, π (.t j) = .e x)

variable {Cat}

theorem treeSlots_eq_range (r : Record) (t : RTree) :
    treeSlots Cat r t = (List.range t.ritems.length).flatMap fun i =>
      (List.range (Record.itemLen Cat r (tItem t i).node)).map fun k => ((tItem t i).key, (tItem t i).sideCode, k) := by
  unfold treeSlots tItem
  generalize t.ritems = l
  induction l with
  | nil => rfl
  | cons it l ih =>
    rw [List.flatMap_cons, ih, List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp

/-- **The `j`-th letter of the new face and the `j`-th letter of the items of `t` read backwards.** -/
theorem boxSlots_treeSlots (r : Record) (t : RTree) (kf : ℕ → ℕ) {j : ℕ}
    (hj : j < (boxSlots Cat r t kf).length) :
    ∃ i, i < t.ritems.length ∧ ∃ k, k < Record.itemLen Cat r (tItem t i).node ∧
      (boxSlots Cat r t kf).getD j (0, 0, 0) = (kf i, 1, k) ∧
      (treeSlots Cat r t).reverse.getD j (0, 0, 0) =
        ((tItem t i).key, (tItem t i).sideCode, Record.itemLen Cat r (tItem t i).node - 1 - k) := by
  rw [treeSlots_eq_range, List.reverse_flatMap]
  obtain ⟨i, hi, k, hk, h1, h2⟩ := flatMap_getD_blocks
    (fun i => (List.range (Record.itemLen Cat r (tItem t i).node)).map fun k => (kf i, 1, k))
    (List.reverse ∘ fun i => (List.range (Record.itemLen Cat r (tItem t i).node)).map
      fun k => ((tItem t i).key, (tItem t i).sideCode, k))
    (fun i => by simp) (0, 0, 0) (0, 0, 0) _ j hj
  simp only [List.length_map, List.length_range] at hk
  refine ⟨i, List.mem_range.mp (List.mem_reverse.mp hi), k, hk, ?_, ?_⟩
  · rw [boxSlots, h1, List.getD_eq_getElem?_getD]; simp [hk]
  · rw [h2, Function.comp_apply, getD_rev_range _ _ _ _ hk]

theorem length_boxSlots (r : Record) (t : RTree) (kf : ℕ → ℕ) :
    (boxSlots Cat r t kf).length = (treeSlots Cat r t).length := by
  rw [treeSlots_eq_range, boxSlots, List.length_flatMap, List.length_flatMap, List.map_reverse, List.sum_reverse]
  simp

end SymPlGH.Paper.Section14Record
