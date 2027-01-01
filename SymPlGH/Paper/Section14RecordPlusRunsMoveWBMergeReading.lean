module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeContent
public import SymPlGH.Paper.Section14RecordPlusRunsMoveFaceErase
public import SymPlGH.Paper.Section14RecordMoveM2RotAgreeStage
public import SymPlGH.Paper.Section14RecordMoveShadedLeafFields

/-!
# The readings of the merge (Theorem 14.10, `The diagram`; proof of Lemma 14.23)

The merge of the unshaded bigon writes the content of the merged face (`Record.mgContent`), which changes the
program, the expressions, the contents and the forms only, and then removes the disk and merges the entry of the
dart of the deleted `P` (`Record.mgBase`). On the readings:

* the face beyond reads `U S V` (`faceReading_mgFB`), and the merged face reads `U a V` (`faceReading_mgFaceB`), `a`
  the near side of the root crossing of the visit;
* after the merge, the face `f` is the face `skipIdx fD f` of the record before it, `fD` the disk: its content
  (`faceContent_mgBase`) and, away from the face beyond, its reading (`faceReading_mgBase_other`) stay; the face
  beyond becomes the merged face (`faceReading_mgBase_merged`);
* the parts `U`, `S`, `V` and the items of the disk depend only on the drawing, the trees, the stretches and the
  readings (`M2RotAgree`), which the content of the merged face keeps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-! ## Readings of lists of entries -/

theorem flatten_reverse_split_at {α : Type} (e : List (List α)) (j : ℕ) :
    e.reverse.flatten = (e.drop (j + 1)).reverse.flatten ++ e.getD j [] ++ (e.take j).reverse.flatten := by
  by_cases h : j < e.length
  · have e1 : e = e.take j ++ e[j] :: e.drop (j + 1) := by
      rw [← List.drop_eq_getElem_cons h, List.take_append_drop]
    conv_lhs => rw [e1]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    simp only [List.reverse_append, List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_assoc, List.append_nil, Option.getD_some]
  · have h' : e.length ≤ j := by omega
    simp [List.drop_eq_nil_of_le (by omega : e.length ≤ j + 1), List.take_of_length_le h',
      List.getElem?_eq_none h']

theorem flatten_reverse_modify_at {α : Type} (e : List (List α)) {j : ℕ} (g : List α → List α) (h : j < e.length) :
    (e.modify j g).reverse.flatten =
      (e.drop (j + 1)).reverse.flatten ++ g (e.getD j []) ++ (e.take j).reverse.flatten := by
  rw [List.modify_eq_take_cons_drop h]
  simp [List.getElem?_eq_getElem h]

namespace Record

variable (r : Record) (i : ℕ)

/-- **The face beyond reads `U S V`.** -/
theorem faceReading_mgFB (vis : Bool) : Record.faceReading (r.mgFB i) = r.mgU i ++ r.mgS i vis ++ r.mgV i vis := by
  unfold Record.faceReading Record.mgU Record.mgS Record.mgV
  rw [flatten_reverse_split_at _ (r.mgJ i)]
  have hE : (r.mgFB i).2.1.getD (r.mgJ i) [] = r.mgEntry i := rfl
  rw [hE]
  conv_lhs => rw [← List.take_append_drop (r.mgN₀ i) (r.mgEntry i),
    ← List.take_append_drop (if r.mgHasP i vis then 1 else 0) ((r.mgEntry i).drop (r.mgN₀ i))]
  simp only [List.append_assoc]

/-- **The merged face reads `U a V`**, `a` the near side of the root crossing of the visit. -/
theorem faceReading_mgFaceB (vis : Bool) (hj : r.mgJ i < (r.mgFB i).2.1.length) :
    Record.faceReading (r.mgFaceB i (r.mgRoot i vis) (r.mgFB i)) =
      r.mgU i ++ rootItems (r.mgRoot i vis) ++ r.mgV i vis := by
  unfold Record.faceReading Record.mgFaceB
  simp only
  rw [show List.idxOf (r.graph.mgKz i) (r.mgFB i).1 = r.mgJ i from rfl, flatten_reverse_modify_at _ _ hj]
  unfold Record.mgU Record.mgV mergeEntry
  have hE : (r.mgFB i).2.1.getD (r.mgJ i) [] = r.mgEntry i := rfl
  rw [hE]
  simp only [List.append_assoc]
  rfl

/-! ## The faces after the merge -/

variable (ρ : Option (ℕ × ℕ × Bool))

theorem mgFaceB_content (f : List ℕ × List (List RItem) × ℕ) : (r.mgFaceB i ρ f).2.2 = f.2.2 := rfl

theorem mgBase_program : (r.mgBase i ρ).program = r.program := rfl

theorem mgBase_exprs : (r.mgBase i ρ).exprs = r.exprs := rfl

theorem mgBase_forms : (r.mgBase i ρ).forms = r.forms := rfl

/-- After the merge one face fewer. -/
theorem faces_length_mgBase (hD : r.faceIdx i < r.faces.length) :
    (r.mgBase i ρ).faces.length + 1 = r.faces.length := by
  unfold Record.mgBase
  simp only
  rw [length_eraseIdx_map _ (by rw [List.length_modify]; exact hD), List.length_modify]

theorem getD_modify_face (fs : List (List ℕ × List (List RItem) × ℕ)) (n m : ℕ)
    (g : List ℕ × List (List RItem) × ℕ → List ℕ × List (List RItem) × ℕ) :
    (fs.modify n g).getD m ([], [], 0) =
      if n = m ∧ m < fs.length then g (fs.getD m ([], [], 0)) else fs.getD m ([], [], 0) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_modify]
  by_cases hm : m < fs.length
  · rw [List.getElem?_eq_getElem hm]
    by_cases hn : n = m <;> simp [hn, hm]
  · rw [List.getElem?_eq_none (by omega)]
    simp [hm]

/-- **After the merge the face `f` keeps the content of the face `skipIdx fD f`.** -/
theorem faceContent_mgBase (f : ℕ) :
    Record.faceContent (r.mgBase i ρ) f = Record.faceContent r (skipIdx (r.faceIdx i) f) := by
  unfold Record.faceContent Record.mgBase
  simp only
  rw [faceContent_eraseIdx, getD_modify_face]
  split <;> rfl

/-- **After the merge the face `f`, away from the face beyond, keeps the reading of the face `skipIdx fD f`.** -/
theorem faceReading_mgBase_other (f : ℕ) (hf : skipIdx (r.faceIdx i) f ≠ r.faceIdx (r.graph.mgKz i)) :
    Record.faceReading ((r.mgBase i ρ).faces.getD f ([], [], 0)) =
      Record.faceReading (r.faces.getD (skipIdx (r.faceIdx i) f) ([], [], 0)) := by
  unfold Record.mgBase
  simp only
  rw [faceReading_eraseIdx, getD_modify_face]
  split
  · rename_i h; exact absurd h.1.symm hf
  · rfl

/-- **After the merge the face `f` with `skipIdx fD f = fB` reads as the merged entry of the face beyond.** -/
theorem faceReading_mgBase_merged (f : ℕ) (hf : skipIdx (r.faceIdx i) f = r.faceIdx (r.graph.mgKz i))
    (hB : r.faceIdx (r.graph.mgKz i) < r.faces.length) :
    Record.faceReading ((r.mgBase i ρ).faces.getD f ([], [], 0)) = Record.faceReading (r.mgFaceB i ρ (r.mgFB i)) := by
  unfold Record.mgBase
  simp only
  rw [faceReading_eraseIdx, getD_modify_face]
  split
  · rw [hf]; rfl
  · rename_i h; exact absurd ⟨hf.symm, hf ▸ hB⟩ h

/-- The number of the merged face after the merge: `skipIdx fD (mgFaceIdx) = fB`. -/
def mgFaceIdx : ℕ :=
  if r.faceIdx i < r.faceIdx (r.graph.mgKz i) then r.faceIdx (r.graph.mgKz i) - 1 else r.faceIdx (r.graph.mgKz i)

theorem skipIdx_mgFaceIdx (hne : r.faceIdx (r.graph.mgKz i) ≠ r.faceIdx i) :
    skipIdx (r.faceIdx i) (r.mgFaceIdx i) = r.faceIdx (r.graph.mgKz i) := by
  unfold mgFaceIdx skipIdx
  split <;> split <;> omega

theorem skipIdx_eq_fB_iff (hne : r.faceIdx (r.graph.mgKz i) ≠ r.faceIdx i) (f : ℕ) :
    skipIdx (r.faceIdx i) f = r.faceIdx (r.graph.mgKz i) ↔ f = r.mgFaceIdx i := by
  constructor
  · intro h
    apply skipIdx_injective (r.faceIdx i)
    rw [h, skipIdx_mgFaceIdx r i hne]
  · rintro rfl; exact skipIdx_mgFaceIdx r i hne

end Record

/-! ## The letters of the readings -/

section Slots

variable {P : PlusData} (Cat : PlusCatalogue P)

/-- **The letters of a list of items**, in order: the key, the side code and the letter of each letter of the datum
of the string of each item (as `Record.readingSlots`). -/
def Record.itemSlots (r : Record) (l : List RItem) : List (ℕ × ℕ × ℕ) :=
  l.flatMap fun it => (List.range (Record.itemLen Cat r it.node)).map fun k => (it.key, it.sideCode, k)

theorem readingSlots_eq_itemSlots (r : Record) (f : ℕ) :
    Record.readingSlots Cat r f = Record.itemSlots Cat r (Record.faceReading (r.faces.getD f ([], [], 0))) := rfl

theorem itemSlots_append (r : Record) (l l' : List RItem) :
    Record.itemSlots Cat r (l ++ l') = Record.itemSlots Cat r l ++ Record.itemSlots Cat r l' := by
  simp [Record.itemSlots]

theorem itemSlots_congr {r r' : Record} {l : List RItem}
    (h : ∀ it ∈ l, Record.itemLen Cat r' it.node = Record.itemLen Cat r it.node) :
    Record.itemSlots Cat r' l = Record.itemSlots Cat r l := by
  unfold Record.itemSlots
  exact List.flatMap_congr fun it hit => by rw [h it hit]

theorem itemLen_append {r r' : Record} {more : WordProgram} (hm : r'.program = r.program ++ more) {q : ℕ}
    (hq : q < r.program.length) : Record.itemLen Cat r' q = Record.itemLen Cat r q := by
  unfold Record.itemLen; rw [hm, WordProgram.word_append _ _ hq]

end Slots

/-! ## Records with the same drawing, trees, stretches and readings -/

namespace M2RotAgree

variable {r s : Record} (h : M2RotAgree r s)
include h

theorem faces_length : s.faces.length = r.faces.length := by
  have := congrArg List.length h.faces; simpa using this

theorem face_items (f : ℕ) : ((s.faces.getD f ([], [], 0)).1, (s.faces.getD f ([], [], 0)).2.1) =
    ((r.faces.getD f ([], [], 0)).1, (r.faces.getD f ([], [], 0)).2.1) := by
  have e := congrArg (fun l => l.getD f (([] : List ℕ), ([] : List (List RItem)))) h.faces
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map] at e ⊢
  cases hs : s.faces[f]? <;> cases hr : r.faces[f]? <;> simp_all

theorem face_darts (f : ℕ) : (s.faces.getD f ([], [], 0)).1 = (r.faces.getD f ([], [], 0)).1 :=
  (Prod.mk.inj (h.face_items f)).1

theorem face_entries (f : ℕ) : (s.faces.getD f ([], [], 0)).2.1 = (r.faces.getD f ([], [], 0)).2.1 :=
  (Prod.mk.inj (h.face_items f)).2

theorem faceReading (f : ℕ) : Record.faceReading (s.faces.getD f ([], [], 0)) =
    Record.faceReading (r.faces.getD f ([], [], 0)) := by
  unfold Record.faceReading; rw [h.face_entries f]

theorem faceIdx (j : ℕ) : s.faceIdx j = r.faceIdx j := by
  have e : ∀ t : Record, t.faceIdx j =
      (t.faces.map (fun f => (f.1, f.2.1))).findIdx (fun f => decide (j ∈ f.1)) := by
    intro t; unfold Record.faceIdx; rw [List.findIdx_map]; rfl
  rw [e s, e r, h.faces]

theorem mgTreeX (i : ℕ) : s.mgTreeX i = r.mgTreeX i := by
  unfold Record.mgTreeX; rw [h.vertexTrees]

theorem mgKzN (i : ℕ) : s.mgKzN i = r.mgKzN i := by
  unfold Record.mgKzN; rw [h.graph]

theorem mgKbN (i : ℕ) : s.mgKbN i = r.mgKbN i := by
  unfold Record.mgKbN; rw [h.graph]

theorem mgRoot (i : ℕ) (vis : Bool) : s.mgRoot i vis = r.mgRoot i vis := by
  unfold Record.mgRoot; rw [h.mgTreeX]

theorem mgPKey (i : ℕ) (vis : Bool) : s.mgPKey i vis = r.mgPKey i vis := by
  unfold Record.mgPKey; rw [h.mgTreeX, h.mgRoot, h.mgKzN]

theorem mgHasP (i : ℕ) (vis : Bool) : s.mgHasP i vis = r.mgHasP i vis := by
  unfold Record.mgHasP; rw [h.mgPKey]

theorem mgFB_items (i : ℕ) : ((s.mgFB i).1, (s.mgFB i).2.1) = ((r.mgFB i).1, (r.mgFB i).2.1) := by
  unfold Record.mgFB; rw [h.faceIdx, h.graph, h.face_items]

theorem mgJ (i : ℕ) : s.mgJ i = r.mgJ i := by
  unfold Record.mgJ; rw [(Prod.mk.inj (h.mgFB_items i)).1, h.graph]

theorem mgEntry (i : ℕ) : s.mgEntry i = r.mgEntry i := by
  unfold Record.mgEntry; rw [(Prod.mk.inj (h.mgFB_items i)).2, h.mgJ]

theorem mgN₀ (i : ℕ) : s.mgN₀ i = r.mgN₀ i := by
  unfold Record.mgN₀; rw [h.stretchItems, h.graph]

theorem mgU (i : ℕ) : s.mgU i = r.mgU i := by
  unfold Record.mgU; rw [(Prod.mk.inj (h.mgFB_items i)).2, h.mgJ, h.mgEntry, h.mgN₀]

theorem mgS (i : ℕ) (vis : Bool) : s.mgS i vis = r.mgS i vis := by
  unfold Record.mgS; rw [h.mgEntry, h.mgN₀, h.mgHasP]

theorem mgV (i : ℕ) (vis : Bool) : s.mgV i vis = r.mgV i vis := by
  unfold Record.mgV; rw [(Prod.mk.inj (h.mgFB_items i)).2, h.mgJ, h.mgEntry, h.mgN₀, h.mgHasP]

theorem mgFD_reading (i : ℕ) : Record.faceReading (s.mgFD i) = Record.faceReading (r.mgFD i) := by
  unfold Record.mgFD; rw [h.faceIdx, h.faceReading]

theorem mgDiskPre (i : ℕ) (vis : Bool) : s.mgDiskPre i vis = r.mgDiskPre i vis := by
  unfold Record.mgDiskPre; rw [h.mgPKey, h.mgFD_reading]

theorem mgFaceB_reading (i : ℕ) (ρ : Option (ℕ × ℕ × Bool)) :
    Record.faceReading (s.mgFaceB i ρ (s.mgFB i)) = Record.faceReading (r.mgFaceB i ρ (r.mgFB i)) := by
  unfold Record.faceReading Record.mgFaceB
  simp only
  rw [(Prod.mk.inj (h.mgFB_items i)).1, (Prod.mk.inj (h.mgFB_items i)).2, h.graph, h.stretchItems,
    h.mgTreeX, h.mgKzN]

end M2RotAgree


/-! ## The content of the merged face keeps the drawing, the trees and the readings -/

section Content

variable {K : RecordKit} {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
  {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)

theorem rotBy_agree (s : Record) (fi : ℕ) (l : List (ℕ × Bool)) : M2RotAgree s (s.rotBy ops fi l) := by
  unfold Record.rotBy
  split
  · rename_i p ws heq
    obtain ⟨more, hm⟩ := pushAll_grow s.program (Record.dualPairs l)
    rw [heq] at hm
    have h₀ : M2RotAgree s ({ s with program := ws } : Record) := ⟨rfl, rfl, rfl, rfl, ⟨more, hm⟩, rfl⟩
    exact h₀.trans (rotFace_agree ops _ _ _ _)
  · exact M2RotAgree.refl s

theorem pushExprs_modify_agree (t : Record) (es : List ENode) (fi c : ℕ) (F : List BVForm) :
    M2RotAgree t ({ t.pushExprs es with
      faces := (t.pushExprs es).faces.modify fi (fun f => (f.1, f.2.1, c)), forms := F } : Record) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := pushExprs_fields_m2r t es
  refine ⟨h₁, h₂, h₃, ?_, ⟨[], by simp [h₅]⟩, h₆⟩
  simp only [h₄]
  exact map_modify_m2r (fun f : List ℕ × List (List RItem) × ℕ => (f.1, f.2.1))
    (fun f : List ℕ × List (List RItem) × ℕ => (f.1, f.2.1, c)) (fun _ => rfl) _ _

theorem mgJuxt_agree (s : Record) (fB fD : ℕ) : M2RotAgree s (s.mgJuxt ops fB fD) := by
  unfold Record.mgJuxt
  split
  · exact (⟨rfl, rfl, rfl, rfl, ⟨_, rfl⟩, rfl⟩ : M2RotAgree s ({ s with program := s.program ++ _ } : Record)).trans
      (pushExprs_modify_agree _ _ _ _ _)
  · exact M2RotAgree.refl s

theorem mgClose_agree (s : Record) (fi pos p : ℕ) (inv : Bool) : M2RotAgree s (s.mgClose fi pos p inv) := by
  have h₀ : M2RotAgree s (if inv then ({ s with program := s.program ++ [.dual p] } : Record) else s) := by
    split
    · exact ⟨rfl, rfl, rfl, rfl, ⟨_, rfl⟩, rfl⟩
    · exact M2RotAgree.refl s
  unfold Record.mgClose
  simp only
  split
  · exact h₀.trans (pushExprs_modify_agree _ _ _ _ _)
  · exact h₀

/-- **The content of the merged face keeps the drawing, the trees, the stretches and the readings**, and extends
the program. -/
theorem mgContent_agree (r : Record) (i : ℕ) (vis : Bool) : M2RotAgree r (r.mgContent i vis ops) := by
  unfold Record.mgContent
  simp only
  refine M2RotAgree.trans ?_ (rotBy_agree ops _ _ _)
  split
  · exact (((rotBy_agree ops _ _ _).trans (rotBy_agree ops _ _ _)).trans (mgJuxt_agree ops _ _ _)).trans
      (mgClose_agree _ _ _ _ _)
  · exact ((rotBy_agree ops _ _ _).trans (rotBy_agree ops _ _ _)).trans (mgJuxt_agree ops _ _ _)

end Content


/-! ## The readings of the merge against the record before it -/

section MergeOp

variable {P : PlusData} (Cat : PlusCatalogue P) {K : RecordKit} {Kt : SymPlGH.Decision.Even.Open.OpenKit}
  {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)
  (r : Record) (i : ℕ) (vis : Bool)

theorem mergeOp_eq : r.mergeOp i vis ops = (r.mgContent i vis ops).mgBase i (r.mgRoot i vis) := rfl

theorem mergeOp_program : (r.mergeOp i vis ops).program = (r.mgContent i vis ops).program := rfl

theorem mergeOp_exprs : (r.mergeOp i vis ops).exprs = (r.mgContent i vis ops).exprs := rfl

theorem mergeOp_forms : (r.mergeOp i vis ops).forms = (r.mgContent i vis ops).forms := rfl

/-- After the merge one face fewer. -/
theorem faces_length_mergeOp (hD : r.faceIdx i < r.faces.length) :
    (r.mergeOp i vis ops).faces.length + 1 = r.faces.length := by
  have hA := mgContent_agree ops r i vis
  rw [mergeOp_eq, Record.faces_length_mgBase _ _ _ (by rw [hA.faceIdx, hA.faces_length]; exact hD), hA.faces_length]

/-- **After the merge the face `f` has the content of the face `skipIdx fD f` of the merged content.** -/
theorem faceContent_mergeOp (f : ℕ) :
    Record.faceContent (r.mergeOp i vis ops) f = Record.faceContent (r.mgContent i vis ops) (skipIdx (r.faceIdx i) f) := by
  rw [mergeOp_eq, Record.faceContent_mgBase, (mgContent_agree ops r i vis).faceIdx]

/-- **After the merge the face `f`, away from the face beyond, reads as the face `skipIdx fD f` before it.** -/
theorem faceReading_mergeOp_other (f : ℕ) (hf : skipIdx (r.faceIdx i) f ≠ r.faceIdx (r.graph.mgKz i)) :
    Record.faceReading ((r.mergeOp i vis ops).faces.getD f ([], [], 0)) =
      Record.faceReading (r.faces.getD (skipIdx (r.faceIdx i) f) ([], [], 0)) := by
  have hA := mgContent_agree ops r i vis
  rw [mergeOp_eq, Record.faceReading_mgBase_other _ _ _ _ (by rw [hA.faceIdx, hA.graph, hA.faceIdx]; exact hf),
    hA.faceIdx, hA.faceReading]

/-- **After the merge the merged face reads `U a V`.** -/
theorem faceReading_mergeOp_merged (hne : r.faceIdx (r.graph.mgKz i) ≠ r.faceIdx i)
    (hB : r.faceIdx (r.graph.mgKz i) < r.faces.length) (hj : r.mgJ i < (r.mgFB i).2.1.length) :
    Record.faceReading ((r.mergeOp i vis ops).faces.getD (r.mgFaceIdx i) ([], [], 0)) =
      r.mgU i ++ rootItems (r.mgRoot i vis) ++ r.mgV i vis := by
  have hA := mgContent_agree ops r i vis
  rw [mergeOp_eq, Record.faceReading_mgBase_merged _ _ _ _
      (by rw [hA.faceIdx, hA.graph, hA.faceIdx]; exact Record.skipIdx_mgFaceIdx r i hne)
      (by rw [hA.faceIdx, hA.graph, hA.faces_length]; exact hB),
    hA.mgFaceB_reading, Record.faceReading_mgFaceB r i vis hj]

theorem mem_allItems_of_faceReading {r : Record} {g : ℕ} {it : RItem}
    (h : it ∈ Record.faceReading (r.faces.getD g ([], [], 0))) : it ∈ r.allItems := by
  unfold Record.allItems
  rw [List.getD_eq_getElem?_getD] at h
  cases hg : r.faces[g]? with
  | none => rw [hg] at h; simp [Record.faceReading] at h
  | some fc =>
    rw [hg] at h
    simp only [Option.getD_some, Record.faceReading, List.mem_flatten, List.mem_reverse] at h
    obtain ⟨l, hl, hit⟩ := h
    exact List.mem_flatMap.mpr ⟨fc, List.mem_of_getElem? hg, List.mem_flatten.mpr ⟨l, hl, hit⟩⟩

theorem itemSlots_mergeOp {l : List RItem} (hl : ∀ it ∈ l, it.node < r.program.length) :
    Record.itemSlots Cat (r.mergeOp i vis ops) l = Record.itemSlots Cat r l := by
  obtain ⟨more, hm⟩ := (mgContent_agree ops r i vis).program
  exact itemSlots_congr Cat fun it hit => itemLen_append Cat hm (hl it hit)

/-- **The letters of the readings away from the merged face stay** (the face `f` after the merge reads as the face
`skipIdx fD f` before it), when the items of the readings refer to the program. -/
theorem readingSlots_mergeOp_other (hI : ∀ it ∈ r.allItems, it.node < r.program.length) (f : ℕ)
    (hf : skipIdx (r.faceIdx i) f ≠ r.faceIdx (r.graph.mgKz i)) :
    Record.readingSlots Cat (r.mergeOp i vis ops) f = Record.readingSlots Cat r (skipIdx (r.faceIdx i) f) := by
  rw [readingSlots_eq_itemSlots, readingSlots_eq_itemSlots, faceReading_mergeOp_other ops r i vis f hf]
  exact itemSlots_mergeOp Cat ops r i vis fun it hit => hI it (mem_allItems_of_faceReading hit)

/-- **The letters of the merged face: those of `U`, of the near side `a` of the root crossing, and of `V`.** -/
theorem readingSlots_mergeOp_merged (hI : ∀ it ∈ r.allItems, it.node < r.program.length)
    (hρ : ∀ x ∈ r.mgRoot i vis, x.2.1 < r.program.length) (hne : r.faceIdx (r.graph.mgKz i) ≠ r.faceIdx i)
    (hB : r.faceIdx (r.graph.mgKz i) < r.faces.length) (hj : r.mgJ i < (r.mgFB i).2.1.length) :
    Record.readingSlots Cat (r.mergeOp i vis ops) (r.mgFaceIdx i) =
      Record.itemSlots Cat r (r.mgU i) ++ Record.itemSlots Cat r (rootItems (r.mgRoot i vis)) ++
        Record.itemSlots Cat r (r.mgV i vis) := by
  have hU : ∀ it ∈ r.mgU i ++ r.mgS i vis ++ r.mgV i vis, it.node < r.program.length := by
    intro it hit
    rw [← Record.faceReading_mgFB] at hit
    exact hI it (mem_allItems_of_faceReading hit)
  rw [readingSlots_eq_itemSlots, faceReading_mergeOp_merged ops r i vis hne hB hj, itemSlots_mergeOp Cat ops r i vis,
    itemSlots_append, itemSlots_append]
  intro it hit
  simp only [List.mem_append] at hit
  rcases hit with (h | h) | h
  · exact hU it (by simp [h])
  · unfold rootItems at h
    simp only [List.mem_map, Option.mem_toList] at h
    obtain ⟨x, hx, rfl⟩ := h
    exact hρ x hx
  · exact hU it (by simp [h])

/-- **The letters of the face beyond: those of `U`, of the far side `S` of the crossing of `P`, and of `V`.** -/
theorem readingSlots_fB :
    Record.readingSlots Cat r (r.faceIdx (r.graph.mgKz i)) =
      Record.itemSlots Cat r (r.mgU i) ++ Record.itemSlots Cat r (r.mgS i vis) ++ Record.itemSlots Cat r (r.mgV i vis) := by
  rw [readingSlots_eq_itemSlots, show r.faces.getD (r.faceIdx (r.graph.mgKz i)) ([], [], 0) = r.mgFB i from rfl,
    Record.faceReading_mgFB r i vis, itemSlots_append, itemSlots_append]

/-- **The letters of the disk: those of the items before the near side of the crossing of `P`, then the rest.** -/
theorem readingSlots_fD :
    Record.readingSlots Cat r (r.faceIdx i) = Record.itemSlots Cat r (r.mgDiskPre i vis) ++
      Record.itemSlots Cat r ((Record.faceReading (r.mgFD i)).drop (r.mgDiskPre i vis).length) := by
  have hp : r.mgDiskPre i vis <+: Record.faceReading (r.mgFD i) := by
    unfold Record.mgDiskPre
    split
    · exact List.takeWhile_prefix _
    · exact List.nil_prefix
  obtain ⟨t, ht⟩ := hp
  rw [readingSlots_eq_itemSlots, show r.faces.getD (r.faceIdx i) ([], [], 0) = r.mgFD i from rfl, ← ht, List.drop_left,
    itemSlots_append]

end MergeOp

end SymPlGH.Paper.Section14Record
