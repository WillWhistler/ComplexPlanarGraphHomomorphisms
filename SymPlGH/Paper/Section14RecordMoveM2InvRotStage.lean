module

public import SymPlGH.Paper.Section14RecordMoveM2InvReplace
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvRotTyped
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitRot
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvBase
public import SymPlGH.Paper.Section14RecordMoveM2InvWords

/-!
# The rotation of the content of the white face around `z` (Lemma 14.8 on records, proof of Lemma 14.23)

Before the contraction, when the list of darts of the white face around `z` starts at `z` or at `L b`, its content is
rotated by the letters of the items of the darts from `R (L z)` on (`m2RotStage`), across a node of the program for
the dual of their string (`Record.m2RotDual`). The rotated record keeps the shape of the old one
(`m2RotStage_shapeKept`), its forms are sound (`m2RotStage_formsSound`) and it keeps the invariants of the run but
those of the contents (`m2RotStage_runInvCore`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {r : Record} {d : ℕ}

/-! ## The node for the dual of the items read first -/

theorem itemsString_dual (ws : WordProgram) :
    ∀ l : List (ℕ × Bool), itemsString ws (l.reverse.map fun x => (x.1, !x.2)) =
      WordNode.dualWord (itemsString ws l)
  | [] => rfl
  | x :: l => by
    rw [List.reverse_cons, List.map_append, itemsString, List.flatMap_append, ← itemsString, itemsString_dual ws l]
    simp only [itemsString, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil]
    rw [crossWord_not', dualWord_append']

mutual
theorem RTree.node_lt_of_ritems_m2r {b : ℕ} : ∀ (t : RTree), t.NodesBelow b → ∀ it ∈ t.ritems, it.node < b
  | .equality cs, h, it, hit => RForest.node_lt_of_ritems_m2r cs h it hit
  | .crossing key p inv c, h, it, hit => by
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | hit | rfl
    · exact h.1
    · exact RTree.node_lt_of_ritems_m2r c h.2 it hit
    · exact h.1
  | .readout key k p dd, h, it, hit => by
    simp only [RTree.ritems, List.mem_singleton] at hit
    subst hit; exact h
  | .corner _, _, it, hit => by simp [RTree.ritems] at hit

theorem RForest.node_lt_of_ritems_m2r {b : ℕ} : ∀ (cs : RForest), cs.NodesBelow b → ∀ it ∈ cs.ritems, it.node < b
  | .nil, _, it, hit => by simp [RForest.ritems] at hit
  | .cons t rest, h, it, hit => by
    simp only [RForest.ritems, List.mem_append] at hit
    rcases hit with hit | hit
    · exact RTree.node_lt_of_ritems_m2r t h.1 it hit
    · exact RForest.node_lt_of_ritems_m2r rest h.2 it hit
end

/-- **The node for the dual of the items read first**: the program extends the old one, refers backwards, and the
node reads the dual of the string of the items. -/
theorem m2RotDual_spec (hB : Backward r.program) (hne : r.m2RotItems d ≠ [])
    (hl : ∀ x ∈ r.m2RotItems d, x.1 < r.program.length) :
    Backward (r.m2RotDual d).2 ∧ (∃ more, (r.m2RotDual d).2 = r.program ++ more) ∧
      (r.m2RotDual d).1 < (r.m2RotDual d).2.length ∧
      (r.m2RotDual d).2.word (r.m2RotDual d).1 = WordNode.dualWord (itemsString r.program (r.m2RotItems d)) := by
  set l := (r.m2RotItems d).reverse.map fun x => (x.1, !x.2) with hl'
  have hlb : ∀ x ∈ l, x.1 < r.program.length := fun x hx => by
    simp only [hl', List.mem_map, List.mem_reverse] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hl y hy
  obtain ⟨⟨m, hm⟩, hB', hP, hw, -⟩ := pushAll_spec hB l hlb
  have hsome : ∃ p, (pushAll r.program l).1 = some p := by
    have hne' : l ≠ [] := by simp [hl', hne]
    obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil hne'
    rw [hy]
    exact ⟨_, rfl⟩
  obtain ⟨p, hp⟩ := hsome
  have e1 : (r.m2RotDual d).1 = p := by
    show (pushAll r.program l).1.getD 0 = p
    rw [hp]; rfl
  have e2 : (r.m2RotDual d).2 = (pushAll r.program l).2 := rfl
  rw [e1, e2]
  refine ⟨hB', ⟨m, hm⟩, hP p hp, ?_⟩
  rw [hp] at hw
  show accWordS _ (some p) = _
  rw [hw, hl', itemsString_dual]

/-- A node appended to a program with non-empty strings, itself of a non-empty string. -/
theorem words_ne_snoc {ws : WordProgram} (h : ∀ p < ws.length, ws.word p ≠ []) {n : WordNode ℕ ℕ}
    (hn : n.read ws.word ≠ []) : ∀ p < (ws ++ [n]).length, (ws ++ [n]).word p ≠ [] := by
  intro p hp
  simp only [List.length_append, List.length_singleton] at hp
  rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hp | rfl
  · rw [WordProgram.word_append _ _ hp]; exact h p hp
  · rw [word_snoc_read]; exact hn

theorem words_ne_pushNodeS {ws : WordProgram} (h : ∀ p < ws.length, ws.word p ≠ []) (acc : Option ℕ) {p : ℕ}
    (inv : Bool) (hp : p < ws.length) (hacc : ∀ Q, acc = some Q → Q < ws.length) :
    ∀ q < (pushNodeS ws acc p inv).2.length, (pushNodeS ws acc p inv).2.word q ≠ [] := by
  have hd : ∀ W : Word, W ≠ [] → WordNode.dualWord W ≠ [] := fun W hW => by simpa [WordNode.dualWord] using hW
  rcases acc with _ | Q <;> cases inv
  · exact h
  · exact words_ne_snoc h (hd _ (h p hp))
  · exact words_ne_snoc h (by simp [WordNode.read, h p hp])
  · have hQ : Q < ws.length := hacc Q rfl
    have h₁ := words_ne_snoc h (n := .dual p) (hd _ (h p hp))
    have h₂ := words_ne_snoc h₁ (n := .cat ws.length Q) (by
      show (ws ++ [WordNode.dual p]).word ws.length ++ (ws ++ [WordNode.dual p]).word Q ≠ []
      have l₁ : ws.length < (ws ++ [WordNode.dual p]).length := by simp
      simp [h₁ _ l₁])
    simpa [pushNodeS] using h₂

/-- **Writing a string keeps the strings of the program non-empty.** -/
theorem words_ne_pushAll {ws : WordProgram} (hB : Backward ws) (h : ∀ p < ws.length, ws.word p ≠ []) :
    ∀ l : List (ℕ × Bool), (∀ x ∈ l, x.1 < ws.length) →
      ∀ q < (pushAll ws l).2.length, (pushAll ws l).2.word q ≠ []
  | [], _ => h
  | x :: xs, hl => by
    have ih := words_ne_pushAll hB h xs fun y hy => hl y (List.mem_cons_of_mem _ hy)
    obtain ⟨⟨more, hm⟩, -, hacc, -, -⟩ := pushAll_spec hB xs fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have hx : x.1 < (pushAll ws xs).2.length := by
      rw [hm, List.length_append]; have := hl x List.mem_cons_self; omega
    exact words_ne_pushNodeS ih _ x.2 hx hacc

/-! ## The white face and the split of its content -/

namespace Record

variable (r : Record) (d : ℕ)

/-- The items read first in the white face around `z`: those of the darts from `R (L z)` on. -/
def m2RotPre : List RItem :=
  ((r.m2White d).2.1.drop ((r.m2White d).1.idxOf (r.graph.R (r.graph.L (r.m2z d))))).reverse.flatten

/-- The items read after them. -/
def m2RotPost : List RItem :=
  ((r.m2White d).2.1.take ((r.m2White d).1.idxOf (r.graph.R (r.graph.L (r.m2z d))))).reverse.flatten

end Record

theorem m2RotItems_eq : r.m2RotItems d = (r.m2RotPre d).map r.wlpItemPair := rfl

theorem m2White_reading : Record.faceReading (r.m2White d) = r.m2RotPre d ++ r.m2RotPost d := by
  unfold Record.faceReading Record.m2RotPre Record.m2RotPost
  conv_lhs => rw [← List.take_append_drop ((r.m2White d).1.idxOf (r.graph.R (r.graph.L (r.m2z d))))
    (r.m2White d).2.1]
  rw [List.reverse_append, List.flatten_append]

/-- **The white face around `z` is a face of the record** when its list of darts starts at `z` or `L b`. -/
theorem m2White_get (hw : r.m2Wrap d = true) :
    r.m2WhiteIdx d < r.faces.length ∧ r.faces[r.m2WhiteIdx d]? = some (r.m2White d) := by
  have hLb : r.graph.L (r.graph.R (r.m2z d)) ∈ (r.m2White d).1 := by
    simp only [Record.m2Wrap, decide_eq_true_eq] at hw; exact hw.1
  by_cases hi : r.m2WhiteIdx d < r.faces.length
  · refine ⟨hi, ?_⟩
    simp only [Record.m2White, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  · exfalso
    have e : r.m2White d = ([], [], 0) := by
      simp only [Record.m2White, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by omega)]; rfl
    rw [e] at hLb
    simp at hLb

theorem m2White_mem (hw : r.m2Wrap d = true) : r.m2White d ∈ r.faces := by
  obtain ⟨hi, he⟩ := m2White_get hw
  exact List.mem_of_getElem? he

theorem m2RotItems_ne (hw : r.m2Wrap d = true) : r.m2RotItems d ≠ [] := by
  simp only [Record.m2Wrap, decide_eq_true_eq] at hw; exact hw.2.2.2

/-- The string of an item of a reading is the string of its node and orientation. -/
theorem itemWord_eq_wlpItemPair (it : RItem) :
    r.itemWord it = crossWord r.program (r.wlpItemPair it).1 (r.wlpItemPair it).2 := by
  rcases it with ⟨k, s, n⟩
  rcases s with _ | b
  · rfl
  · cases b
    · show WordNode.dualWord (crossWord r.program n _) = crossWord r.program n (!_)
      rw [crossWord_not']
    · rfl

theorem length_itemWord_m2r (it : RItem) : (r.itemWord it).length = (r.program.word it.node).length := by
  rw [itemWord_eq_wlpItemPair]
  show (crossWord r.program it.node (r.wlpItemPair it).2).length = _
  cases (r.wlpItemPair it).2 <;> simp [crossWord, length_dualWord']

theorem flatMap_itemWord (l : List RItem) : l.flatMap r.itemWord = itemsString r.program (l.map r.wlpItemPair) := by
  unfold itemsString
  rw [List.flatMap_map]
  exact List.flatMap_congr fun it _ => itemWord_eq_wlpItemPair it

theorem sum_itemsWord_of_forall₂ (ws : WordProgram) :
    ∀ {A : List RItem} {L : List (List Item)},
      List.Forall₂ (fun (it : RItem) (l : List Item) => (itemsWord ws l).length = (ws.word it.node).length) A L →
      (itemsWord ws L.flatten).length = (A.map fun it => (ws.word it.node).length).sum
  | [], [], .nil => rfl
  | it :: A, l :: L, .cons h hr => by
    rw [List.flatten_cons, itemsWord, List.flatMap_append, ← itemsWord, ← itemsWord, List.length_append, h,
      sum_itemsWord_of_forall₂ ws hr]
    simp

theorem length_flatMap_itemWord_m2r (l : List RItem) :
    (l.flatMap r.itemWord).length = (l.map fun it => (r.program.word it.node).length).sum := by
  induction l with
  | nil => rfl
  | cons it l ih => simp [List.flatMap_cons, length_itemWord_m2r, ih]

theorem item_word_ne_m2r {ws : WordProgram} (hne : ∀ p < ws.length, ws.word p ≠ []) {it : Item} (h : it.InProgram ws) :
    it.word ws ≠ [] := by
  rcases it with ⟨i, _ | _⟩ | a
  · exact hne i h
  · simp only [Item.word, WordNode.dualWord, ne_eq, List.map_eq_nil_iff, List.reverse_eq_nil_iff]
    exact hne i h
  · simp [Item.word]

/-- **The content of the white face splits at the items read first**: its items are those of the items read first,
which read their string, then the others. -/
theorem m2White_split (hI : RunInv K r) (hw : r.m2Wrap d = true) :
    ∃ T₁ T₂, r.exprLegs K (r.m2White d).2.2 = some ([], T₁ ++ T₂) ∧
      itemsWord r.program T₁ = itemsString r.program (r.m2RotItems d) ∧ (∀ it ∈ T₁, it.word r.program ≠ []) ∧
      ∀ it ∈ T₁ ++ T₂, it.InProgram r.program := by
  have hm := m2White_mem hw
  obtain ⟨its, hl, hF⟩ := hI.contentItems _ hm
  rw [m2White_reading] at hF
  have hc : (r.m2White d).2.2 < r.exprs.length := by
    by_contra hc
    unfold Record.exprLegs at hl
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [legsFrom_eq, length_foldApp]; omega)] at hl
    cases hl
  obtain ⟨src, tgt, he, hs, ht, hon⟩ := hI.typed _ hc
  rw [hl] at he
  cases he
  have hW := hI.contentWord _ hm
  rw [m2White_reading, List.flatMap_append] at hW
  set A := r.m2RotPre d
  set n := A.length
  have hF₁ := List.forall₂_take n hF
  rw [List.take_left' rfl] at hF₁
  have hsplit : its.flatten = (its.take n).flatten ++ (its.drop n).flatten := by
    rw [← List.flatten_append, List.take_append_drop]
  refine ⟨(its.take n).flatten, (its.drop n).flatten, by rw [hl, hsplit], ?_, ?_, ?_⟩
  · rw [m2RotItems_eq, ← flatMap_itemWord]
    have e : itemsWord r.program (its.take n).flatten ++ itemsWord r.program (its.drop n).flatten =
        A.flatMap r.itemWord ++ (r.m2RotPost d).flatMap r.itemWord := by
      rw [← hW, ← ht, hsplit]; simp [itemsWord, List.flatMap_append]
    have hlen : (itemsWord r.program (its.take n).flatten).length = (A.flatMap r.itemWord).length := by
      rw [sum_itemsWord_of_forall₂ r.program hF₁, length_flatMap_itemWord_m2r]
    exact (List.append_inj e hlen).1
  · intro it hit
    exact item_word_ne_m2r hI.wordsNonempty (hon it (List.mem_append_right _ (hsplit ▸ List.mem_append_left _ hit)))
  · intro it hit
    rw [← hsplit] at hit
    exact hon it (List.mem_append_right _ hit)

/-! ## The rotated record -/

/-- **Changing the content of the face at an index** is replacing that content, when the contents are distinct. -/
theorem modify_eq_map_ite {faces : List (List ℕ × List (List RItem) × ℕ)} (hnd : (faces.map fun f => f.2.2).Nodup)
    {fi : ℕ} (hfi : fi < faces.length) (c' : ℕ) :
    faces.modify fi (fun f => (f.1, f.2.1, c')) =
      faces.map fun f => if f.2.2 = (faces[fi]).2.2 then (f.1, f.2.1, c') else f := by
  refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
  rw [List.getElem_map, List.getElem_modify]
  by_cases hj : fi = j
  · subst hj; simp
  · rw [if_neg hj, if_neg]
    intro e
    have hj' : j < faces.length := by simpa using h₂
    have := (List.Nodup.getElem_inj_iff hnd (i := j) (j := fi) (hi := by simpa using hj')
      (hj := by simpa using hfi)).mp (by rw [List.getElem_map, List.getElem_map]; exact e)
    exact hj this.symm

theorem below_rotate_side (R : Record) {i : ℕ} {e : ENode} (he : R.exprs[i]? = some e) (hr : e.refs = []) (f : ℕ) :
    R.below (f + 1) i = [i] := by
  rw [Record.below.eq_2, List.getD_eq_getElem?_getD, he, Option.getD_some, hr]; rfl

theorem rotSideNode_argRefs_m2r {K' : RecordKit} {Kt' : OpenKit} {letters' : List ℕ} {bank' : Bool → ℕ → Prop}
    {Gen' : NVal → Prop} (ops : KitFormOps K' Kt' letters' bank' Gen') (b : Bool) (Q : Word) (p : ℕ) (o : Option ℕ) :
    (rotSideNode ops b Q p o).argRefs = [] := by
  cases o <;> rfl

theorem rotSideNode_mapRefs_m2r {K' : RecordKit} {Kt' : OpenKit} {letters' : List ℕ} {bank' : Bool → ℕ → Prop}
    {Gen' : NVal → Prop} (ops : KitFormOps K' Kt' letters' bank' Gen') (b : Bool) (Q : Word) (p : ℕ) (o : Option ℕ) :
    (rotSideNode ops b Q p o).mapRefs = [] := by
  cases o <;> rfl

theorem rotSideNode_refs_m2r {K' : RecordKit} {Kt' : OpenKit} {letters' : List ℕ} {bank' : Bool → ℕ → Prop}
    {Gen' : NVal → Prop} (ops : KitFormOps K' Kt' letters' bank' Gen') (b : Bool) (Q : Word) (p : ℕ) (o : Option ℕ) :
    (rotSideNode ops b Q p o).refs = [] := by
  cases o <;> rfl

section Stage

variable {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

theorem m2RotStage_of_not (hw : r.m2Wrap d = false) : m2RotStage ops r d = r := by
  simp [m2RotStage, hw]

/-- **The record after the rotation keeps the invariants of the run but those of the contents**, and its forms are
sound. -/
theorem m2RotStage_runInvCore (hrot : ops.rotInv = true) (hI : RunInv K r) (hFS : r.FormsSound K Kt)
    (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (MC : MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f))
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hon : ∀ p < (m2RotStage ops r d).program.length,
      MagicBlocks.OnWord letters ((m2RotStage ops r d).program.word p)) :
    RunInvCore K (m2RotStage ops r d) ∧ (m2RotStage ops r d).FormsSound K Kt := by
  cases hw : r.m2Wrap d
  · rw [m2RotStage_of_not ops hw]; exact ⟨hI.toCore, hFS⟩
  have hC := hI.toCore
  -- the node for the dual string
  have hitems_lt : ∀ x ∈ r.m2RotItems d, x.1 < r.program.length := by
    intro x hx
    rw [m2RotItems_eq, List.mem_map] at hx
    obtain ⟨it, hit, rfl⟩ := hx
    have hm := m2White_mem hw
    have hit' : it ∈ r.allItems := by
      have : it ∈ Record.faceReading (r.m2White d) := by rw [m2White_reading]; exact List.mem_append_left _ hit
      unfold Record.faceReading at this
      exact List.mem_flatMap.mpr ⟨_, hm, (List.reverse_perm _).flatten.subset this⟩
    obtain ⟨t, ht, hit''⟩ := List.mem_flatMap.mp (hI.itemsOfTrees it hit')
    exact RTree.node_lt_of_ritems_m2r t (hI.treesBelow t ht) it hit''
  obtain ⟨hB', ⟨more, hmore⟩, hp, hwp⟩ := m2RotDual_spec (d := d) hI.backward (m2RotItems_ne hw) hitems_lt
  set P' := (r.m2RotDual d).2
  set p := (r.m2RotDual d).1
  set s : Record := { r with program := P' } with hs
  have hsp : s.program = r.program ++ more := hmore
  have hEs : r.Extends s := ⟨⟨more, hsp⟩, ⟨[], by simp [hs]⟩⟩
  have hOs : OldExprs K s := by
    refine ⟨hB', fun e he => ENode.nodesBelow_mono (by rw [hsp, List.length_append]; omega) e (hI.exprsBelow e he),
      wellTyped_extend ⟨hI.backward, hI.exprsBelow, hI.typed, hK⟩ hEs fun i h₁ h₂ => by simp [hs] at h₂; omega, hK⟩
  have hvs : ∀ j < r.exprs.length, nodeValue K s j = nodeValue K r j := fun j hj =>
    nodeValue_extend hK hEs hI.backward hI.exprsBelow j hj
  have hls : ∀ j < r.exprs.length, s.exprLegs K j = r.exprLegs K j := fun j hj =>
    exprLegs_extend hK hEs hI.backward hI.exprsBelow (itemsOn_of_wellTyped hI.typed) j hj
  -- the white face, its content and its form
  obtain ⟨hfi, hget⟩ := m2White_get hw
  have hm := m2White_mem hw
  set W := r.m2White d
  set fi := r.m2WhiteIdx d
  have hWfi : r.faces[fi] = W := by
    have := List.getElem?_eq_getElem hfi; rw [hget] at this; exact (Option.some.inj this).symm
  obtain ⟨fm₀, hfm₀, hfn₀⟩ := hFS.2 W hm
  have hfo : s.formOfNode (s.contentOf fi) = some ((r.forms.find? fun fm => decide (fm.node = W.2.2)).getD fm₀) := by
    have hsm : (r.forms.find? fun fm => decide (fm.node = W.2.2)).isSome := by
      rw [List.find?_isSome]; exact ⟨fm₀, hfm₀, by simpa using hfn₀⟩
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hsm
    show r.forms.find? (fun fm => decide (fm.node = (r.faces.getD fi ([], [], 0)).2.2)) = _
    rw [List.getD_eq_getElem _ _ hfi, hWfi, hg]; rfl
  set fm := (r.forms.find? fun fm => decide (fm.node = W.2.2)).getD fm₀
  have hfmm : fm ∈ r.forms ∧ fm.node = W.2.2 := by
    have hsm : (r.forms.find? fun fm => decide (fm.node = W.2.2)).isSome := by
      rw [List.find?_isSome]; exact ⟨fm₀, hfm₀, by simpa using hfn₀⟩
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hsm
    have e : fm = g := by simp only [fm, hg, Option.getD_some]
    rw [e]
    exact ⟨List.mem_of_find?_eq_some hg, by simpa using List.find?_some hg⟩
  obtain ⟨hfm, hfn⟩ := hfmm
  have hFSr := (formsSound_iff K Kt r).mp hFS
  have hfs : s.FormSoundAt K Kt fm := by
    obtain ⟨h1, h2, h3, h4⟩ := hFSr.1 fm hfm
    exact ⟨h1, h2, by rw [hvs _ h2]; exact h3, by rw [hvs _ h1, hvs _ h2]; exact h4⟩
  obtain ⟨hfnl, hfml⟩ := form_lt hC hfm
  -- the split of the content
  obtain ⟨T₁, T₂, hlegc, hwT, hneT, honT⟩ := m2White_split hI hw
  obtain ⟨S, tgt, hl1, hl2⟩ := hI.formItems fm hfm
  rw [hfn, hlegc] at hl1
  cases hl1
  have hcS : s.exprLegs K fm.node = some ([], T₁ ++ T₂) := by rw [hls _ hfnl, hfn, hlegc]
  have hmS : s.exprLegs K fm.map = some (S, T₁ ++ T₂) := by rw [hls _ hfml, hl2]
  have hT₁s : itemsWord s.program T₁ = itemsWord r.program T₁ := by
    rw [hsp]; exact itemsWord_append_prog _ _ _ fun it hit => honT it (List.mem_append_left _ hit)
  have hw' : itemsWord s.program T₁ = WordNode.dualWord (s.program.word p) := by
    rw [hT₁s, hwT]; show _ = WordNode.dualWord (P'.word p); rw [hwp, dualWord_dualWord]
  have hneT' : ∀ it ∈ T₁, it.word s.program ≠ [] := by
    intro it hit
    rw [hsp, Item.word_append _ _ _ (honT it (List.mem_append_left _ hit))]
    exact hneT it hit
  have hne' : ∀ q < P'.length, P'.word q ≠ [] :=
    words_ne_pushAll hI.backward hI.wordsNonempty _ (fun x hx => by
      simp only [List.mem_map, List.mem_reverse] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact hitems_lt y hy)
  have hpne : s.program.word p ≠ [] := hne' p hp
  have hr₁ : m2RotStage ops r d = s.rotFace ops fi p (s.program.word p).length := by
    simp only [m2RotStage, hw, ↓reduceIte]; rfl
  have hpon : MagicBlocks.OnWord letters (s.program.word p) := by
    have := hon p (by rw [hr₁]; unfold Record.rotFace; rw [hfo]; exact hp)
    rw [hr₁] at this; unfold Record.rotFace at this; rw [hfo] at this; exact this
  have hR : OptBank (fun s b => K.bank s (K.wire b)) true fm.right := fun b hb => (hI.formsInBanks fm hfm).1 b hb
  have hL : OptBank (fun s b => K.bank s (K.wire b)) false fm.left := fun b hb => (hI.formsInBanks fm hfm).2 b hb
  obtain ⟨hty, hlc, ⟨S', hlm⟩, hETf⟩ := rotFace_typed ops hrot MC hOs hfo hfs hR hL hp hpne hpon hcS hmS hw' hneT'
  -- the values
  have htc : (nodeValue K s fm.node).tgt = itemsWord s.program T₁ ++ itemsWord s.program T₂ := by
    obtain ⟨src, tgt', he, -, ht, -⟩ := hOs.typed fm.node hfnl
    rw [hcS] at he; cases he
    rw [← ht, itemsWord, List.flatMap_append]; rfl
  have htm : (nodeValue K s fm.map).tgt = itemsWord s.program T₁ ++ itemsWord s.program T₂ := by
    obtain ⟨src, tgt', he, -, ht, -⟩ := hOs.typed fm.map hfml
    rw [hmS] at he; cases he
    rw [← ht, itemsWord, List.flatMap_append]; rfl
  have hk : (s.program.word p).length = (itemsWord s.program T₁).length := by rw [hw', length_dualWord']
  have hwp' : s.program.word p = WordNode.dualWord (itemsWord s.program T₁) := by rw [hw', dualWord_dualWord]
  have hnodes : ∀ h ∈ s.forms, h.node < s.exprs.length := fun h hh => (form_lt hC hh).1
  have hfo' : s.formOfNode (s.contentOf fi) = some fm := hfo
  have spec := Record.rotFace_spec hdim PL ops MC (r := s) (by simpa [hs] using hfi) hfo' hfm hnodes hfs hR hL hwp'
    (hwp' ▸ hpon) htc (htm.trans htc.symm ▸ htm)
  rw [← hk] at spec
  obtain ⟨-, -, hsound, -, -, hexs, hprs, hforms, hfaces, hgen⟩ := spec
  rw [hr₁]
  have hETs : s.ExprTyped K := exprTyped_extend ⟨hI.backward, hI.exprsBelow, hI.typed, hK⟩ hEs hI.exprTyped
    hI.exprBackward fun i h₁ h₂ => by simp [hs] at h₁; omega
  have hBks : s.ExprsBackward := exprsBackward_extend hEs hI.exprBackward fun i h₁ h₂ => by simp [hs] at h₁; omega
  -- the new nodes
  set E := rotateNodes ops s fm p (s.program.word p).length with hE
  set fm' := rotateForm ops s fm p with hfm'
  have hEl : E.length = 5 := rfl
  have hsn : s.exprs.length = r.exprs.length := rfl
  have hbkE : ∀ i (hi : i < E.length), ∀ x ∈ (E[i]).refs, x < r.exprs.length + i := by
    intro i hi x hx
    rw [hEl] at hi
    interval_cases i
    · simp [hE, rotateNodes, rotSideNode_refs_m2r] at hx
    · simp [hE, rotateNodes, rotSideNode_refs_m2r] at hx
    · simp only [hE, rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero, ENode.refs, List.mem_cons,
        List.mem_singleton, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega
    · simp only [hE, rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero, ENode.refs, List.mem_cons,
        List.mem_singleton, List.not_mem_nil, or_false] at hx
      subst hx; omega
    · simp only [hE, rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero, ENode.refs, List.mem_cons,
        List.mem_singleton, List.not_mem_nil, or_false] at hx
      subst hx; omega
  set R1 := s.rotFace ops fi p (s.program.word p).length with hR1
  have hexs' : R1.exprs = r.exprs ++ E := hexs
  have hlen1 : R1.exprs.length = r.exprs.length + 5 := by rw [hexs', List.length_append, hEl]
  have hBk1 : R1.ExprsBackward := exprsBackward_extend ⟨⟨more, by rw [hprs]; exact hsp⟩, ⟨E, hexs'⟩⟩
    hI.exprBackward fun i hi hold c hc => by
      have hi' : i - r.exprs.length < E.length := by rw [hEl]; omega
      have e : R1.exprs[i] = E[i - r.exprs.length] := by simp only [hexs']; rw [List.getElem_append_right (by omega)]
      rw [e] at hc
      have := hbkE (i - r.exprs.length) hi' c hc
      omega
  have hstab : ∀ j < r.exprs.length, ∀ G, j < G → R1.below G j = r.below (r.exprs.length + 1) j := fun j hj G hG => by
    rw [below_stable R1 hBk1 j G (r.exprs.length + 1) hG (by omega)]
    exact below_extend_eq hexs' hI.exprBackward _ j hj
  have hget : ∀ j (hj : j < 5), R1.exprs.getD (r.exprs.length + j) (.cup 0) = E[j]'(by rw [hEl]; exact hj) := fun j hj => by
    rw [List.getD_eq_getElem _ _ (by rw [hlen1]; omega)]
    simp only [hexs']
    rw [List.getElem_append_right (by omega)]
    congr 1; omega
  have hbel : ∃ X Y, R1.below (R1.exprs.length + 1) fm'.node = X ++ r.below (r.exprs.length + 1) fm.node ∧
      R1.below (R1.exprs.length + 1) fm'.map = Y ++ r.below (r.exprs.length + 1) fm.map ∧
      X.Nodup ∧ Y.Nodup ∧ (∀ x ∈ X, r.exprs.length ≤ x) ∧ (∀ y ∈ Y, r.exprs.length ≤ y) ∧ ∀ x ∈ X, x ∉ Y := by
    refine ⟨[r.exprs.length + 4], [r.exprs.length + 3, r.exprs.length + 2, r.exprs.length, r.exprs.length + 1], ?_, ?_,
      by simp, ?_, by simp, ?_, ?_⟩
    · rw [hlen1]
      show R1.below (r.exprs.length + 5 + 1) (r.exprs.length + 4) = _
      rw [Record.below.eq_2, hget 4 (by omega)]
      simp only [hE, rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero, ENode.refs, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      rw [hstab _ hfnl _ (by omega)]; rfl
    · rw [hlen1]
      show R1.below (r.exprs.length + 5 + 1) (r.exprs.length + 3) = _
      rw [Record.below.eq_2, hget 3 (by omega)]
      simp only [hE, rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero, ENode.refs, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      rw [show r.exprs.length + 5 = (r.exprs.length + 4) + 1 from rfl, Record.below.eq_2, show s.exprs.length + 2 = r.exprs.length + 2 from rfl,
        hget 2 (by omega)]
      simp only [hE, rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero, ENode.refs, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      rw [show s.exprs.length = r.exprs.length + 0 from rfl, show r.exprs.length + 4 = (r.exprs.length + 3) + 1 from rfl, Record.below.eq_2,
        Record.below.eq_2, hget 0 (by omega), show r.exprs.length + 0 + 1 = r.exprs.length + 1 from rfl, hget 1 (by omega)]
      simp only [hE, rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero, rotSideNode_refs_m2r,
        List.flatMap_nil, Nat.add_zero]
      rw [hstab _ hfml _ (by omega)]; rfl
    · simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true]
      repeat' constructor
      all_goals (first | omega | simp)
    · intro y hy; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> omega
    · intro x hx; simp only [List.mem_singleton] at hx
      subst hx
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, not_or]
      repeat' constructor
      all_goals omega
  refine runInvCore_replace (new := E) (fm := fm) (fm' := fm') hC hFS hK hfm ⟨W, hm, hfn.symm⟩
    ⟨more, by rw [hprs]; exact hsp⟩ (by rw [hprs]; exact hB') (by rw [hprs]; exact hne') (by rw [hexs]) ?_ ?_ ?_
    ?_ (by rw [hforms]) ?_ ?_ ?_ ?_ ?_ ?_ (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    (by show s.exprs.length + 4 ≠ s.exprs.length + 3; omega) ?_ ?_ ?_ hty (hETf hETs hBks) ⟨S', _, hlc, hlm⟩ hsound
    ?_ (hgen (fun s b hb => hbank s b hb) (by rw [hvs _ hfml]; exact hI.formsGen fm hfm))
  · exact (Record.shapeKept_rotFace s ops fi p _).graph
  · exact (Record.shapeKept_rotFace s ops fi p _).vertexTrees
  · exact (Record.shapeKept_rotFace s ops fi p _).stretches
  · rw [hfaces]
    show r.faces.modify fi _ = _
    rw [modify_eq_map_ite hC.contentsFree.1 hfi, hWfi, ← hfn]; rfl
  · intro e he; rw [hprs]; exact rotateNodes_below ops s fm hp e he
  · exact hbkE
  · have e : E.flatMap ENode.argRefs = [r.exprs.length, r.exprs.length + 1, fm.map, r.exprs.length + 2, fm.node] := by
      simp only [hE, rotateNodes, List.flatMap_cons, List.flatMap_nil, rotSideNode_argRefs_m2r, List.nil_append,
        List.append_nil]; rfl
    rw [e]
    have hmn : fm.map ≠ fm.node := fun h => (hI.mapsFree fm hfm).2.2 W hm (h.trans hfn)
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    repeat' constructor
    all_goals (first | omega | simp)
  · intro x hx hlt
    have e : E.flatMap ENode.argRefs = [r.exprs.length, r.exprs.length + 1, fm.map, r.exprs.length + 2, fm.node] := by
      simp only [hE, rotateNodes, List.flatMap_cons, List.flatMap_nil, rotSideNode_argRefs_m2r, List.nil_append,
        List.append_nil]; rfl
    rw [e] at hx
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact Or.inr rfl
    · omega
    · exact Or.inl rfl
  · simp only [hE, rotateNodes, List.flatMap_cons, List.flatMap_nil, rotSideNode_mapRefs_m2r, List.nil_append,
      List.append_nil]; rfl
  · intro e he
    simp only [hE, rotateNodes, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · rcases h : fm.right with _ | b <;> simp only [rotSideNode] <;> trivial
    · rcases h : fm.left with _ | b <;> simp only [rotSideNode] <;> trivial
    · trivial
    · trivial
    · trivial
  · show r.exprs.length + 4 ∉ _
    simp only [hE, rotateNodes, List.flatMap_cons, List.flatMap_nil, rotSideNode_refs_m2r, List.nil_append,
      List.append_nil]
    simp [ENode.refs]
    omega
  · show r.exprs.length + 3 ∉ _
    have e : E.flatMap ENode.argRefs = [r.exprs.length, r.exprs.length + 1, fm.map, r.exprs.length + 2, fm.node] := by
      simp only [hE, rotateNodes, List.flatMap_cons, List.flatMap_nil, rotSideNode_argRefs_m2r, List.nil_append,
        List.append_nil]; rfl
    rw [e]
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, not_or]
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  · exact hbel
  · constructor
    · intro N hN
      simp only [hfm', rotateForm, Option.map_eq_some_iff] at hN
      obtain ⟨b, hb, rfl⟩ := hN
      exact ops.rotWire_bank true _ b ((hI.formsInBanks fm hfm).1 b hb) hpon
    · intro N hN
      simp only [hfm', rotateForm, Option.map_eq_some_iff] at hN
      obtain ⟨b, hb, rfl⟩ := hN
      exact ops.rotWire_bank false _ b ((hI.formsInBanks fm hfm).2 b hb) hpon

end Stage


end SymPlGH.Paper.Section14Record
