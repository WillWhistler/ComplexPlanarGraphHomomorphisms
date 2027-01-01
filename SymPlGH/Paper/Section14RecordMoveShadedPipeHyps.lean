module

public import SymPlGH.Paper.Section14RecordMoveShadedFormsChain
public import SymPlGH.Paper.Section14RecordMoveShadedWords
public import SymPlGH.Paper.Section14RecordMoveShadedDenotesFaces
public import SymPlGH.Paper.Section14RecordMoveM2FacesMoved
public import SymPlGH.Paper.Section14RecordExprsRefs

/-!
# What the merged content needs of the record (proof of Lemma 14.23, `Boxes`)

The nodes that the merged content reads lie on the program of the move: the strings `pL` and `pI`
(`Record.sb_pL_lt`, `Record.sb_pI_lt`), the nodes of the removed crossings (`Record.sb_stub_lt`), and the items of the
faces past which the contents are rotated, which are items of the trees (`Record.sb_pipeItems`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ)
include hI

theorem Record.sb_program_grow_nx : ∃ more, (r.sb d).program = (r.sbParts d).nx.2.1.1 ++ more := by
  obtain ⟨m, e⟩ := (Record.sb_norm_y hI d shadedKit₀ false).grow
  exact ⟨m, e⟩

/-- The string of the trees of the left side lies on the program of the move. -/
theorem Record.sb_pL_lt : ∀ p, (r.sbParts d).sLL.1 = some p → p < (r.sb d).program.length := by
  intro p hp
  obtain ⟨-, hBL, hLn⟩ := Record.sb_sL_spec hI d
  obtain ⟨-, -, h₃, -, -⟩ := pushAll_spec hBL (((r.sbParts d).sL.1.filterMap id).map fun p => (p, false)) (by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨o, ho, ho'⟩ := List.mem_filterMap.mp hp
    simp only [id] at ho'
    subst ho'
    exact hLn p ho)
  have := h₃ p hp
  obtain ⟨m, e⟩ := Record.sb_program_grow_sLL hI d
  rw [e, List.length_append]
  have e' : (r.sbParts d).sLL.2 = (pushAll (r.sbParts d).sL.2 (((r.sbParts d).sL.1.filterMap id).map
    fun p => (p, false))).2 := rfl
  rw [e']; omega

/-- The string of `I` lies on the program of the move. -/
theorem Record.sb_pI_lt : ∀ p, (r.sbParts d).sI.1 = some p → p < (r.sb d).program.length := by
  intro p hp
  obtain ⟨-, -, h₃⟩ := Record.sb_sI_spec hI d
  obtain ⟨-, -, ⟨m, e⟩, -⟩ := Record.sb_sLL_spec hI d
  obtain ⟨m', e'⟩ := Record.sb_program_grow_sLL hI d
  have := h₃ p hp
  rw [e', e]; simp; omega

/-- **The nodes of the removed crossings lie on the program of the move.** -/
theorem Record.sb_stub_lt : ∀ x ∈ NormStep.stubs (r.sbParts d).steps, x.2.1 < (r.sb d).program.length := by
  intro x hx
  unfold NormStep.stubs at hx
  obtain ⟨st, hst, hx⟩ := List.mem_filterMap.mp hx
  cases st with
  | stub key p inv =>
    simp only [Option.some.injEq] at hx
    subst hx
    show p < _
    rcases List.mem_append.mp hst with h | h
    · have hpx := Record.sb_pre_x hI d
      have := RTree.norm_legs shadedKit₀ _ _ (Record.sb_sLL_spec hI d).2.1 hpx.1 hpx.2.1 hpx.2.2 (fun _ _ _ => 0) _ h
      obtain ⟨m, e⟩ := Record.sb_program_grow_nx hI d
      rw [e, List.length_append]
      exact lt_of_lt_of_le this.2 (Nat.le_add_right _ _)
    · have hpy := Record.sb_pre_y hI d
      exact (RTree.norm_legs shadedKit₀ _ _ (Record.sb_norm_x hI d shadedKit₀ false).backward hpy.1 hpy.2.1
        hpy.2.2 (fun _ _ _ => 0) _ h).2
  | merge _ _ _ _ _ _ => simp at hx
  | absorb _ _ _ _ _ _ => simp at hx

/-- **An item of the readings has its node on the program.** -/
theorem Record.item_node_lt {it : RItem} (hit : it ∈ r.allItems) : it.node < r.program.length := by
  obtain ⟨t, ht, hit'⟩ := List.mem_flatMap.mp (hI.itemsOfTrees it hit)
  exact (RTree.mem_ritems t (hI.treesBelow t ht) it hit').2

omit hI in
theorem rot_mem_flatten {α : Type} (n : ℕ) (L : List (List α)) (j : ℕ) {x : α}
    (hx : x ∈ (L.drop (j + 1)).reverse.flatten ++ (L.getD j []).take n ∨ x ∈ (L.getD j []).drop n) :
    x ∈ L.flatten := by
  have hsub : ∀ y, y ∈ (L.drop (j + 1)).flatten → y ∈ L.flatten := fun y hy => by
    rw [← List.take_append_drop (j + 1) L, List.flatten_append]; exact List.mem_append_right _ hy
  have hj : ∀ y, y ∈ L.getD j [] → y ∈ L.flatten := fun y hy => by
    by_cases hlt : j < L.length
    · rw [List.getD_eq_getElem _ _ hlt] at hy
      exact List.mem_flatten.mpr ⟨_, List.getElem_mem hlt, hy⟩
    · rw [List.getD_eq_default _ _ (by omega)] at hy; simp at hy
  rcases hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · exact hsub x (by simpa using hx)
    · exact hj x (List.mem_of_mem_take hx)
  · exact hj x (List.mem_of_mem_drop hx)

/-- **The items past which the contents are rotated lie on the program of the move, and are no wires.** -/
theorem Record.sb_pipeItems (h₁ : r.sbF₁ d ∈ r.faces) (h₂ : r.sbF₂ d ∈ r.faces) :
    ∀ it ∈ (r.sbRot₁ d).map r.itemOf ++ (r.sbRot₂ d).map r.itemOf ++ r.sbIts₆ d,
      it.InProgram (r.sb d).program ∧ ∀ a, it ≠ .wire a := by
  obtain ⟨more, hmore⟩ := (Record.sb_extends hI d).program
  have hlen : r.program.length ≤ (r.sb d).program.length := by rw [hmore]; simp
  have hF : ∀ f ∈ r.faces, ∀ x ∈ f.2.1.flatten, x ∈ r.allItems := fun f hf x hx =>
    List.mem_flatMap.mpr ⟨f, hf, hx⟩
  have hof : ∀ x ∈ r.allItems, (r.itemOf x).InProgram (r.sb d).program ∧ ∀ a, r.itemOf x ≠ .wire a := by
    intro x hx
    refine ⟨?_, fun a e => ?_⟩
    · have := Record.item_node_lt hI hx
      unfold Record.itemOf
      split <;> (show x.node < _; omega)
    · unfold Record.itemOf at e; split at e <;> cases e
  intro it hit
  simp only [List.mem_append, List.mem_map] at hit
  rcases hit with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | hx
  · unfold Record.sbRot₁ at hx; exact hof x (hF _ h₁ x (rot_mem_flatten _ _ _ (.inl hx)))
  · unfold Record.sbRot₂ at hx; exact hof x (hF _ h₂ x (rot_mem_flatten _ _ _ (.inl hx)))
  · unfold Record.sbIts₆ at hx
    rcases List.mem_append.mp hx with hx | hx
    · split at hx
      · next p hp =>
        simp only [List.mem_singleton] at hx
        subst hx
        exact ⟨Record.sb_pI_lt hI d p hp, fun a e => by cases e⟩
      · simp at hx
    · obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hx
      unfold Record.sbRest₂ at hx'
      exact hof x (hF _ h₂ x (rot_mem_flatten _ _ _ (.inr hx')))

omit hI in
theorem reverse_flatten_split {α : Type} : ∀ (L : List (List α)) (j : ℕ) (hj : j < L.length),
    L.reverse.flatten = (L.drop (j + 1)).reverse.flatten ++ L[j] ++ (L.take j).reverse.flatten
  | a :: L, 0, _ => by simp
  | a :: L, j + 1, hj => by
    have := reverse_flatten_split L j (by simpa using hj)
    simp only [List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.drop_succ_cons, List.getElem_cons_succ, List.take_succ_cons] at this ⊢
    rw [this]; simp

/-- **The words of the items of a face, as items of the program**, on a program that extends the record's. -/
theorem Record.itemsWord_itemOf {l : List RItem} (hl : ∀ it ∈ l, it ∈ r.allItems) (more : WordProgram) :
    itemsWord (r.program ++ more) (l.map r.itemOf) = l.flatMap r.itemWord := by
  unfold itemsWord
  rw [List.flatMap_map]
  refine List.flatMap_congr fun it hit => ?_
  rw [Record.itemWord_eq_itemOf]
  refine Item.word_append _ _ _ ?_
  have := Record.item_node_lt hI (hl it hit)
  unfold Record.itemOf; split <;> (show it.node < _; omega)

/-- **The string of the content of a face starts with the words of the items past which it is rotated**, and goes
on with the rest of the entry and the entries before. -/
theorem Record.content_rot_split {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {i : ℕ} (hi : i ∈ f.1)
    (n : ℕ) (more : WordProgram) :
    (nodeValue K r f.2.2).tgt =
      itemsWord (r.program ++ more) ((((f.2.1.drop (f.1.idxOf i + 1)).reverse.flatten ++
        (f.2.1.getD (f.1.idxOf i) []).take n)).map r.itemOf) ++
      ((f.2.1.getD (f.1.idxOf i) []).drop n).flatMap r.itemWord ++
        ((f.2.1.take (f.1.idxOf i)).reverse.flatten).flatMap r.itemWord := by
  have hlen := (hI.facesNodup.2.2 f hf)
  have hj : f.1.idxOf i < f.2.1.length := by rw [hlen]; exact List.idxOf_lt_length_of_mem hi
  have hsub : ∀ x ∈ f.2.1.flatten, x ∈ r.allItems := fun x hx => List.mem_flatMap.mpr ⟨f, hf, hx⟩
  rw [hI.contentWord f hf, Record.faceReading, reverse_flatten_split f.2.1 _ hj,
    Record.itemsWord_itemOf hI (fun x hx => hsub x (rot_mem_flatten n _ _ (.inl hx))) more]
  rw [List.getD_eq_getElem _ _ hj]
  have hsplit : List.flatMap r.itemWord f.2.1[f.1.idxOf i] = List.flatMap r.itemWord (List.take n f.2.1[f.1.idxOf i]) ++
      List.flatMap r.itemWord (List.drop n f.2.1[f.1.idxOf i]) := by
    rw [← List.flatMap_append, List.take_append_drop]
  simp only [List.flatMap_append, List.append_assoc, hsplit]

/-- **The strings of the two contents start with the items past which they are rotated**, and the second goes on
with the rest of the entry of `P_x` (the hypotheses `H₁`, `H₂`, `H₆` of `sbPipe_spec`). -/
theorem Record.sb_pipe_words (h₁ : r.sbF₁ d ∈ r.faces) (h₂ : r.sbF₂ d ∈ r.faces) (hQ : r.graph.sbQ d ∈ (r.sbF₁ d).1)
    (hP : r.graph.sbP d ∈ (r.sbF₂ d).1) :
    (∃ R, (nodeValue K r (r.sbF₁ d).2.2).tgt = itemsWord (r.sb d).program ((r.sbRot₁ d).map r.itemOf) ++ R) ∧
    (∃ R, (nodeValue K r (r.sbF₂ d).2.2).tgt = itemsWord (r.sb d).program ((r.sbRot₂ d).map r.itemOf) ++ R) ∧
    (∃ R, ((wrapVal ((r.sbParts d).sI.1.map (r.sb d).program.word)
        (NVal.rotateOut (itemsWord (r.sb d).program ((r.sbRot₂ d).map r.itemOf)).length
          (nodeValue K r (r.sbF₂ d).2.2))).tensor
        (wrapVal ((r.sbParts d).sLL.1.map (r.sb d).program.word)
          (NVal.rotateOut (itemsWord (r.sb d).program ((r.sbRot₁ d).map r.itemOf)).length
            (nodeValue K r (r.sbF₁ d).2.2)))).tgt = itemsWord (r.sb d).program (r.sbIts₆ d) ++ R) := by
  obtain ⟨more, hmore⟩ := (Record.sb_extends hI d).program
  have s₁ := Record.content_rot_split hI h₁ hQ (stretchItemsOf (r.sbParts d).I).length more
  have s₂ := Record.content_rot_split hI h₂ hP (stretchItemsOf (r.sbParts d).J).length more
  rw [← hmore] at s₁ s₂
  have e₁ : ((((r.sbF₁ d).2.1.drop ((r.sbF₁ d).1.idxOf (r.graph.sbQ d) + 1)).reverse.flatten ++
      ((r.sbF₁ d).2.1.getD ((r.sbF₁ d).1.idxOf (r.graph.sbQ d)) []).take (stretchItemsOf (r.sbParts d).I).length)) =
      r.sbRot₁ d := rfl
  have e₂ : ((((r.sbF₂ d).2.1.drop ((r.sbF₂ d).1.idxOf (r.graph.sbP d) + 1)).reverse.flatten ++
      ((r.sbF₂ d).2.1.getD ((r.sbF₂ d).1.idxOf (r.graph.sbP d)) []).take (stretchItemsOf (r.sbParts d).J).length)) =
      r.sbRot₂ d := rfl
  rw [e₁] at s₁
  rw [e₂] at s₂
  refine ⟨⟨_, by rw [s₁, List.append_assoc]⟩, ⟨_, by rw [s₂, List.append_assoc]⟩, ?_⟩
  -- the rest of the entry of `P_x`
  have hsub : ∀ x ∈ r.sbRest₂ d, x ∈ r.allItems := fun x hx =>
    List.mem_flatMap.mpr ⟨_, h₂, rot_mem_flatten _ _ _ (.inr hx)⟩
  have hrest : itemsWord (r.sb d).program ((r.sbRest₂ d).map r.itemOf) = (r.sbRest₂ d).flatMap r.itemWord := by
    rw [hmore]; exact Record.itemsWord_itemOf hI hsub more
  set A := itemsWord (r.sb d).program ((r.sbRot₂ d).map r.itemOf)
  set B := (r.sbRest₂ d).flatMap r.itemWord
  set C := (((r.sbF₂ d).2.1.take ((r.sbF₂ d).1.idxOf (r.graph.sbP d))).reverse.flatten).flatMap r.itemWord
  have hV : (nodeValue K r (r.sbF₂ d).2.2).tgt = A ++ (B ++ C) := by rw [s₂]; simp [A, B, C, Record.sbRest₂]
  have hrot : (NVal.rotateOut A.length (nodeValue K r (r.sbF₂ d).2.2)).tgt = B ++ (C ++ A) := by
    simp only [NVal.rotateOut, hV, List.drop_left, List.take_left, List.append_assoc]
  set T₁ := wrapVal ((r.sbParts d).sLL.1.map (r.sb d).program.word)
    (NVal.rotateOut (itemsWord (r.sb d).program ((r.sbRot₁ d).map r.itemOf)).length (nodeValue K r (r.sbF₁ d).2.2))
  unfold Record.sbIts₆
  cases hI' : (r.sbParts d).sI.1 with
  | none =>
    refine ⟨C ++ A ++ T₁.tgt, ?_⟩
    simp only [Option.map_none, wrapVal, NVal.tensor, hrot, itemsWord, List.nil_append, List.flatMap_nil]
    rw [show List.flatMap (Item.word (r.sb d).program) ((r.sbRest₂ d).map r.itemOf) = B from hrest]
    simp [List.append_assoc]
  | some p =>
    refine ⟨C ++ A ++ (r.sb d).program.word p ++ T₁.tgt, ?_⟩
    simp only [Option.map_some, wrapVal, NVal.tensor, NVal.rotateOut, NVal.insertOut, NVal.cupOf, List.take_zero,
      List.drop_zero, List.nil_append, hrot]
    rw [show itemsWord (r.sb d).program ([Item.node p true] ++ (r.sbRest₂ d).map r.itemOf) =
      WordNode.dualWord ((r.sb d).program.word p) ++ B by
        simp only [itemsWord, List.flatMap_append] at hrest ⊢; rw [hrest]; simp [Item.word]]
    simp only [hV, List.append_assoc, List.drop_left, List.take_left, List.length_append, WordNode.dualWord,
      List.length_map, List.length_reverse]

end SymPlGH.Paper.Section14Record
