module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCloseJoins
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeRuns

/-!
# The ends of the diagram after the closing against the crossing `K₀` (proof of Lemma 14.8)

The closing writes two nodes that have no local tensors: the words of the legs, the leaf letters they carry, the
starts and the auxiliary legs are those of the record before (`legWords_eq`, `legLeaf_eq`). So the letters of the new
diagram go back to letters of the old one (`letter_back`), and the ends, the auxiliary ends and the starts are the
old ones (`wend_iff`, `aux_iff`, `start_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

namespace Record.CloseHyp

variable {r₀ r₁ : Record} {K₀ y top c₀ f₀ : ℕ} {I₁ I₂ : List RItem}
  (H : Record.CloseHyp Cat K r₀ r₁ K₀ y top c₀)
include H

theorem exprs' : H.r'.exprs = r₁.exprs ++
    [.close ((r₁.forms.find? fun fm => fm.node == top).getD ⟨top, none, none, top⟩).map c₀ r₁.program.length,
      .close top c₀ r₁.program.length] := rfl

theorem getD_new {i : ℕ} (hi : r₁.exprs.length ≤ i) :
    (∃ a n p, H.r'.exprs.getD i (.cup 0) = .close a n p) ∨ H.r'.exprs.getD i (.cup 0) = .cup 0 := by
  rw [H.exprs', List.getD_append_right _ _ _ _ hi]
  rcases (show i - r₁.exprs.length = 0 ∨ i - r₁.exprs.length = 1 ∨ 2 ≤ i - r₁.exprs.length by omega) with
    h | h | h
  · left; rw [h]; exact ⟨_, _, _, rfl⟩
  · left; rw [h]; exact ⟨_, _, _, rfl⟩
  · right; rw [List.getD_eq_default _ _ (by simp; omega)]

/-- **The words of the legs of the local tensors are the old ones.** -/
theorem legWords_eq : Record.legWords Cat K H.r' = Record.legWords Cat K r₀ := by
  have e₀ : Record.legWords Cat K r₀ = Record.legWords Cat K r₁ := by
    funext i j; unfold Record.legWords; rw [H.stub.program, H.stub.exprs]
  rw [e₀]
  funext i j
  unfold Record.legWords
  by_cases hi : i < r₁.exprs.length
  · rw [H.exprs', List.getD_append _ _ _ _ hi]
    have he : r₁.exprs.getD i (.cup 0) ∈ r₁.exprs := by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    have hbe := H.core.exprsBelow _ he
    generalize r₁.exprs.getD i (.cup 0) = e at hbe
    cases e with
    | fixed t s g => simp only [H.progC, legWord_append _ _ _ hbe.1, legWord_append _ _ _ hbe.2]
    | fixedMap t s g => simp only [H.progC, legWord_append _ _ _ hbe.1, legWord_append _ _ _ hbe.2]
    | detached t w => simp only [H.progC, H.kit t r₁.program _ w H.core.backward hbe]
    | _ => rfl
  · rw [List.getD_eq_default r₁.exprs (ENode.cup 0) (by omega)]
    rcases H.getD_new (i := i) (by omega) with ⟨a, n, p, h⟩ | h <;> rw [h]

/-- **The leaf letters that the legs carry are the old ones.** -/
theorem legLeaf_eq : Record.legLeaf Cat H.r' = Record.legLeaf Cat r₀ := by
  have e₀ : Record.legLeaf Cat r₀ = Record.legLeaf Cat r₁ := by
    funext i j o; unfold Record.legLeaf; rw [H.stub.program, H.stub.exprs]
  rw [e₀]
  have hB := H.core.backward
  funext i j o
  unfold Record.legLeaf
  by_cases hi : i < r₁.exprs.length
  · rw [H.exprs', List.getD_append _ _ _ _ hi]
    have he : r₁.exprs.getD i (.cup 0) ∈ r₁.exprs := by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    have hbe := H.core.exprsBelow _ he
    generalize r₁.exprs.getD i (.cup 0) = e at hbe
    cases e with
    | fixed t s g =>
      simp only [H.progC, legWord_append _ _ _ hbe.1, traceList_prefix Cat hB _ _ hbe.1, traceList_prefix Cat hB _ _ hbe.2]
    | fixedMap t s g =>
      simp only [H.progC, legWord_append _ _ _ hbe.1, traceList_prefix Cat hB _ _ hbe.1, traceList_prefix Cat hB _ _ hbe.2]
    | detached t w =>
      simp only [H.progC, RTree.readoutLegs_prefix hB t 2 hbe]
      cases hf : (RTree.readoutLegs r₁.program t 2).1.find? (fun jp => jp.1 = j) with
      | none => rfl
      | some jp =>
        have hjp := RTree.readoutLegs_lt hB t 2 hbe jp (List.mem_of_find?_eq_some hf)
        simp only []
        rw [flatLen_prefix Cat hjp, traceLeaf_prefix Cat hB _ _ _ hjp]
    | _ => rfl
  · rw [List.getD_eq_default r₁.exprs (ENode.cup 0) (by omega)]
    rcases H.getD_new (i := i) (by omega) with ⟨a, n, p, h⟩ | h <;> rw [h]

theorem runStarts_close : Record.runStarts Cat K H.r' = Record.runStarts Cat K r₀ := by
  funext i j o
  unfold Record.runStarts Record.legLeaving Record.legAux Record.legLetter
  rw [H.legWords_eq]

theorem markerAux_eq : Record.markerAux Cat K H.r' = Record.markerAux Cat K r₀ := by
  funext e
  unfold Record.markerAux Record.legAux Record.legLetter
  rw [H.legWords_eq]

theorem markerLeaf_eq : Record.markerLeaf Cat H.r' = Record.markerLeaf Cat r₀ := by
  funext e; unfold Record.markerLeaf; rw [H.legLeaf_eq]

end Record.CloseHyp

namespace Record.CloseHyp

variable {r₀ r₁ : Record} {K₀ y top c₀ f₀ : ℕ} {I₁ I₂ : List RItem}
  (H : Record.CloseHyp Cat K r₀ r₁ K₀ y top c₀) (C : Record.CloseAt r₀ K₀ y top c₀ f₀ I₁ I₂)
  {T : List Item} {cc ee : List Item × List Item} (U : Record.CloseCut K r₁ y top c₀ T cc ee)
  (hsome : ∃ x, (Cat.plusFrom r₁.program (Cat.legTag r₁.program) K (r₁.exprLegs K) 0 [] r₁.exprs).getD top none = some x)
  (hRI : RunInv K H.r') (hS : H.Shape cc ee)
include H C U hsome hRI hS

/-- **The markers of the contents are the old ones**, their ports renamed. -/
theorem markers_eq {f : ℕ} (hf : f < r₀.faces.length) :
    markers (Record.nodeTagged Cat K H.r' (Record.faceContent H.r' f)) =
      (markers (Record.nodeTagged Cat K r₀ (Record.faceContent r₀ f))).map
        fun m => (m.1, m.2.1, renamePort (extRen Cat r₁ H.r') m.2.2) := by
  by_cases hf0 : f = f₀
  · rw [hf0, H.tag' C U hsome hRI hS, H.markers_close, markers_progRename H.ren₀, H.tag₀ C]
  · rw [H.tagged_old C hf hf0, markers_progRename H.ren₀]

theorem mem_markers {f : ℕ} (hf : f < r₀.faces.length) {e : ℕ × ℕ × (ℕ × Bool)}
    (he : e ∈ markers (Record.nodeTagged Cat K H.r' (Record.faceContent H.r' f))) :
    ∃ e₀ ∈ markers (Record.nodeTagged Cat K r₀ (Record.faceContent r₀ f)), e.1 = e₀.1 ∧ e.2.1 = e₀.2.1 := by
  rw [H.markers_eq C U hsome hRI hS hf] at he
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
  exact ⟨e₀, he₀, rfl, rfl⟩

theorem mem_markers' {f : ℕ} (hf : f < r₀.faces.length) {e₀ : ℕ × ℕ × (ℕ × Bool)}
    (he₀ : e₀ ∈ markers (Record.nodeTagged Cat K r₀ (Record.faceContent r₀ f))) :
    ∃ e ∈ markers (Record.nodeTagged Cat K H.r' (Record.faceContent H.r' f)), e.1 = e₀.1 ∧ e.2.1 = e₀.2.1 := by
  rw [H.markers_eq C U hsome hRI hS hf]
  exact ⟨_, List.mem_map.mpr ⟨e₀, he₀, rfl⟩, rfl, rfl⟩

/-- **The letters of the new diagram go back to letters of the old one.** -/
theorem letter_back {x : WPos} (hx : Record.WLetter Cat K H.r' x) :
    Record.WLetter Cat K r₀ (H.backW f₀ cc ee x) := by
  cases x with
  | content f z =>
    obtain ⟨hf, hz⟩ := hx
    rw [H.facesLenC] at hf
    by_cases hf0 : f = f₀
    · rw [hf0] at hz ⊢
      simp only [backW, if_true]
      refine ⟨C.ok, ?_⟩
      rw [H.tag' C U hsome hRI hS] at hz
      have := closeBack_letter Cat H.r'.program (H.length_tgt hS) hz
      rw [H.tag₀ C]
      exact (runLetter_progRename H.ren₀ _ _).mp this
    · simp only [backW, if_neg hf0]
      refine ⟨hf, ?_⟩
      rw [H.tagged_old C hf hf0, runLetter_progRename H.ren₀] at hz
      exact hz
  | side κ c k =>
    simp only [backW]
    rcases hx with ⟨p, hp, hc, hk⟩ | ⟨p, d, hp, hc, hk⟩
    · rw [H.crossings'] at hp
      have hp₀ := (List.mem_filter.mp hp).1
      exact Or.inl ⟨p, hp₀, hc, by rwa [H.itemLen_eq (H.crossNode_lt hp₀)] at hk⟩
    · rw [H.readouts'] at hp
      exact Or.inr ⟨p, d, hp, hc, by rwa [H.itemLen_eq (H.readNode_lt hp)] at hk⟩

/-- **The ends of the two diagrams are the same letters.** -/
theorem wend_iff (a : WPos) : Record.WEnd Cat K H.r' a ↔ Record.WEnd Cat K r₀ a := by
  cases a with
  | content f z =>
    simp only [Record.WEnd, H.facesLenC]
    constructor
    · rintro ⟨hf, e, he, rfl⟩
      obtain ⟨e₀, he₀, h1, -⟩ := H.mem_markers C U hsome hRI hS hf he
      exact ⟨hf, e₀, he₀, by rw [h1]⟩
    · rintro ⟨hf, e₀, he₀, rfl⟩
      obtain ⟨e, he, h1, -⟩ := H.mem_markers' C U hsome hRI hS hf he₀
      exact ⟨hf, e, he, by rw [h1]⟩
  | side κ c k =>
    simp only [Record.WEnd, H.readouts']
    constructor
    · rintro ⟨p, d, hp, hc, hk, hpr⟩
      have hl := H.itemLen_eq (H.readNode_lt hp)
      rw [H.readoutPairs_eq d p (H.readNode_lt hp) 0] at hpr
      exact ⟨p, d, hp, hc, by rwa [hl] at hk, hpr⟩
    · rintro ⟨p, d, hp, hc, hk, hpr⟩
      have hl := H.itemLen_eq (H.readNode_lt hp)
      refine ⟨p, d, hp, hc, by rwa [hl], ?_⟩
      rw [H.readoutPairs_eq d p (H.readNode_lt hp) 0]; exact hpr

theorem flatW_word {p : ℕ} (hp : p < r₀.program.length) :
    Cat.flatW (H.r'.program.word p) = Cat.flatW (r₀.program.word p) := by
  rw [H.prog0, WordProgram.word_append _ _ hp]

theorem sideAux_iff (κ k : ℕ) : Record.WSideAux Cat H.r' κ k ↔ Record.WSideAux Cat r₀ κ k := by
  unfold Record.WSideAux
  rw [H.readouts']
  constructor
  · rintro ⟨p, d, hp, hk, hpr, a, ha, hc⟩
    have hp' := H.readNode_lt hp
    refine ⟨p, d, hp, by rwa [H.itemLen_eq hp'] at hk, by rwa [H.readoutPairs_eq d p hp' 0] at hpr, a, ?_, hc⟩
    rwa [H.flatW_word C U hsome hRI hS hp'] at ha
  · rintro ⟨p, d, hp, hk, hpr, a, ha, hc⟩
    have hp' := H.readNode_lt hp
    refine ⟨p, d, hp, by rwa [H.itemLen_eq hp'], by rwa [H.readoutPairs_eq d p hp' 0], a, ?_, hc⟩
    rwa [H.flatW_word C U hsome hRI hS hp']

theorem sideStart_iff (κ k : ℕ) : Record.WSideStart Cat H.r' κ k ↔ Record.WSideStart Cat r₀ κ k := by
  unfold Record.WSideStart
  rw [H.readouts']
  constructor
  · rintro ⟨p, d, hp, hk, hpr, a, ha, hc⟩
    have hp' := H.readNode_lt hp
    refine ⟨p, d, hp, by rwa [H.itemLen_eq hp'] at hk, by rwa [H.readoutPairs_eq d p hp' 0] at hpr, a, ?_, hc⟩
    rwa [H.flatW_word C U hsome hRI hS hp'] at ha
  · rintro ⟨p, d, hp, hk, hpr, a, ha, hc⟩
    have hp' := H.readNode_lt hp
    refine ⟨p, d, hp, by rwa [H.itemLen_eq hp'], by rwa [H.readoutPairs_eq d p hp' 0], a, ?_, hc⟩
    rwa [H.flatW_word C U hsome hRI hS hp']

theorem markerAux_code (r : Record) {e e' : ℕ × ℕ × (ℕ × Bool)} (h : e.2.1 = e'.2.1) :
    Record.markerAux Cat K r e = Record.markerAux Cat K r e' := by
  unfold Record.markerAux; rw [h]

theorem auxEnd_iff {f : ℕ} (hf : f < r₀.faces.length) (z : ℕ × ℕ) :
    Record.WAuxEnd Cat K H.r' f z ↔ Record.WAuxEnd Cat K r₀ f z := by
  unfold Record.WAuxEnd
  constructor
  · rintro ⟨e, he, rfl, ha⟩
    obtain ⟨e₀, he₀, h1, h2⟩ := H.mem_markers C U hsome hRI hS hf he
    refine ⟨e₀, he₀, by rw [h1], ?_⟩
    rw [H.markerAux_eq] at ha; rwa [H.markerAux_code C U hsome hRI hS r₀ h2] at ha
  · rintro ⟨e₀, he₀, rfl, ha⟩
    obtain ⟨e, he, h1, h2⟩ := H.mem_markers' C U hsome hRI hS hf he₀
    refine ⟨e, he, by rw [h1], ?_⟩
    rw [H.markerAux_eq, H.markerAux_code C U hsome hRI hS r₀ h2]; exact ha

theorem startAt_content_iff {f : ℕ} (hf : f < r₀.faces.length) (z : ℕ × ℕ) :
    Record.WStart Cat K H.r' f z ↔ Record.WStart Cat K r₀ f z := by
  unfold Record.WStart
  rw [H.runStarts_close]
  constructor
  · rintro ⟨e, he, rfl, ha⟩
    obtain ⟨e₀, he₀, h1, h2⟩ := H.mem_markers C U hsome hRI hS hf he
    exact ⟨e₀, he₀, by rw [h1], by rwa [h2] at ha⟩
  · rintro ⟨e₀, he₀, rfl, ha⟩
    obtain ⟨e, he, h1, h2⟩ := H.mem_markers' C U hsome hRI hS hf he₀
    exact ⟨e, he, by rw [h1], by rwa [h2]⟩

theorem aux_iff (a : WPos) : Record.AuxAt Cat K H.r' a ↔ Record.AuxAt Cat K r₀ a := by
  unfold Record.AuxAt
  simp only [H.facesLenC]
  constructor
  · rintro (⟨f, z, rfl, hf, h⟩ | ⟨κ, k, rfl, h⟩)
    · exact Or.inl ⟨f, z, rfl, hf, (H.auxEnd_iff C U hsome hRI hS hf z).mp h⟩
    · exact Or.inr ⟨κ, k, rfl, (H.sideAux_iff C U hsome hRI hS κ k).mp h⟩
  · rintro (⟨f, z, rfl, hf, h⟩ | ⟨κ, k, rfl, h⟩)
    · exact Or.inl ⟨f, z, rfl, hf, (H.auxEnd_iff C U hsome hRI hS hf z).mpr h⟩
    · exact Or.inr ⟨κ, k, rfl, (H.sideAux_iff C U hsome hRI hS κ k).mpr h⟩

theorem start_iff (a : WPos) : Record.StartAt Cat K H.r' a ↔ Record.StartAt Cat K r₀ a := by
  unfold Record.StartAt
  simp only [H.facesLenC]
  constructor
  · rintro (⟨f, z, rfl, hf, h⟩ | ⟨κ, k, rfl, h⟩)
    · exact Or.inl ⟨f, z, rfl, hf, (H.startAt_content_iff C U hsome hRI hS hf z).mp h⟩
    · exact Or.inr ⟨κ, k, rfl, (H.sideStart_iff C U hsome hRI hS κ k).mp h⟩
  · rintro (⟨f, z, rfl, hf, h⟩ | ⟨κ, k, rfl, h⟩)
    · exact Or.inl ⟨f, z, rfl, hf, (H.startAt_content_iff C U hsome hRI hS hf z).mpr h⟩
    · exact Or.inr ⟨κ, k, rfl, (H.sideStart_iff C U hsome hRI hS κ k).mpr h⟩

end Record.CloseHyp

end SymPlGH.Paper.Section14Record
