module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitRec
public import SymPlGH.Paper.Section14RecordMoveWBTermStages

/-!
# The unshaded bigon on records: the host visit as an operation on records (Theorem 14.10, `The diagram`)

The data of the visit at the dart number `i` are read from the record (`Record.wbVisitKeys`): the key and the node of
the crossing on the stem of the deleted `Q` (the root of the tree of the vertex of `φ i`, or its first further leg when
that tree is an equality tensor), and the base of the new keys, one above every key of the trees. The visit on
records (`Record.visitRec`) carries the string of `Q` across `F₁` when a stack stands on that stem (`Record.hasQ`),
with given operations of the kit on forms; otherwise it keeps the record.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- One above every key of the trees of a record. -/
def Record.visitKeyBound (r : Record) : ℕ := (r.rtrees.flatMap RTree.keys).foldr max 0 + 1

/-- The tree on the stem of the deleted `Q` at the dart number `i`: the tree of the vertex of `φ i`, or its first
further leg when it is an equality tensor. -/
def Record.stemQ (r : Record) (i : ℕ) : RTree :=
  match r.wbTreeAt (r.graph.F i) with
  | .equality (.cons T _) => T
  | T => T

/-- **The data of the visit at the dart number `i`**, read from the record: the key and the node of the crossing on
the stem of the deleted `Q`, and the base of the new keys. -/
def Record.wbVisitKeys (r : Record) (i : ℕ) : WBVisitKeys :=
  match r.stemQ i with
  | .crossing k p _ _ => ⟨i, k, p, r.visitKeyBound⟩
  | _ => ⟨i, 0, 0, r.visitKeyBound⟩

/-- **The host visit on records** at the dart number `i`: the string of `Q` carried across `F₁` when a stack stands on
the stem of the deleted `Q`, with the operations `ops` of the kit on forms (the record is kept when there is no
stack). -/
def Record.visitRec {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)) (r : Record)
    (i : ℕ) : Record :=
  if r.hasQ i then (r.wbVisitKeys i).visitRecord r ops else r

theorem Record.lt_visitKeyBound (r : Record) : ∀ κ ∈ r.rtrees.flatMap RTree.keys, κ < r.visitKeyBound := by
  intro κ hκ
  unfold Record.visitKeyBound
  have : ∀ l : List ℕ, κ ∈ l → κ ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => intro h; simp at h
    | cons a l ih =>
      intro h
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | h
      · exact le_max_left _ _
      · exact le_trans (ih h) (le_max_right _ _)
  have := this _ hκ
  omega

theorem Record.hasQ_eq (r : Record) (i : ℕ) :
    r.hasQ i = match r.stemQ i with
      | .crossing _ _ _ _ => true
      | _ => false := rfl

theorem Record.wbVisitKeys_of_crossing {r : Record} {i k p : ℕ} {b : Bool} {T : RTree}
    (h : r.stemQ i = .crossing k p b T) : r.wbVisitKeys i = ⟨i, k, p, r.visitKeyBound⟩ := by
  unfold Record.wbVisitKeys; rw [h]

theorem Record.visitRec_of_hasQ {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)) {r : Record}
    {i : ℕ} (hq : r.hasQ i = true) : Record.visitRec ops r i = (r.wbVisitKeys i).visitRecord r ops := by
  simp [Record.visitRec, hq]

theorem Record.visitRec_of_not_hasQ {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)) {r : Record}
    {i : ℕ} (hq : r.hasQ i = false) : Record.visitRec ops r i = r := by
  simp [Record.visitRec, hq]

end SymPlGH.Paper.Section14Record
