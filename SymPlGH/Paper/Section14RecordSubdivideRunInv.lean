module

public import SymPlGH.Paper.Section14RecordSubdivideInv

/-!
# The invariants of the run after the subdivision of an edge (proof of Lemma 14.11)

* `StageInv.subdivide`, `RunInv.subdivide`, `Record.FormsSound.subdivide`: the subdivision of the edge of an unshaded
  dart `j`, whose paired dart `right j` is a dart of the record, keeps the invariants between the stages, those of the
  run, and the soundness of the base-vector forms.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

variable {K : RecordKit} {Kt : OpenKit} {r : Record} {j c : ℕ}

theorem below_subdivide_eq : (r.subdivide j c).below = r.below := funext fun fuel => funext fun i =>
  below_subdivide fuel i

theorem vertexTrees_subdivide_mem {v : ℕ × RTree} (h : v ∈ (r.subdivide j c).vertexTrees) :
    v ∈ r.vertexTrees ∨ v.2 = .equality .nil := by
  simp only [Record.subdivide, List.mem_append, List.mem_cons, List.not_mem_nil] at h
  rcases h with h | h | h | h
  · exact .inl h
  · exact .inr (by rw [h])
  · exact .inr (by rw [h])
  · exact h.elim

theorem stretches_subdivide_mem {s : ℕ × List (Bool × RTree)} (h : s ∈ (r.subdivide j c).stretches) :
    ∃ s0 ∈ r.stretches, s.2 = s0.2 := by
  simp only [Record.subdivide, List.mem_map] at h
  obtain ⟨s0, hs0, rfl⟩ := h
  exact ⟨s0, hs0, rfl⟩

theorem belowSep_subdivide (h : r.BelowSep) : (r.subdivide j c).BelowSep := by
  unfold Record.BelowSep
  rw [below_subdivide_eq, contents_subdivide, Record.subdivide_forms, Record.subdivide_exprs]
  refine ⟨h.1, h.2.1, forall_faces_subdivide fun f hf => ?_⟩
  exact h.2.2 f hf

theorem ritems_subdivide : (r.subdivide j c).rtrees.flatMap RTree.ritems = r.rtrees.flatMap RTree.ritems := by
  rw [rtrees_subdivide]
  simp [Record.rtrees, List.flatMap_append, RTree.ritems, RForest.ritems]

/-- **The invariants between the stages after the subdivision** of the edge of an unshaded dart `j` whose paired
dart is a dart of the record. -/
theorem StageInv.subdivide {letters : List ℕ} (h : StageInv K letters r) (hbn : r.subB j < r.graph.count)
    (hsh : r.graph.shaded.getD j false = false) : StageInv K letters (r.subdivide j c) where
  backward := h.backward
  treesBelow := fun t ht => by
    rcases mem_trees_subdivide ht with ht | rfl
    · exact h.treesBelow t ht
    · exact trivial
  fit := fun t ht => by
    rcases mem_trees_subdivide ht with ht | rfl
    · exact h.fit t ht
    · exact trivial
  keyed := by
    unfold Record.ItemsKeyed
    rw [allItems_subdivide, crossingKeys_subdivide, readoutKeys_subdivide]
    exact h.keyed
  typed := h.typed
  exprsBelow := h.exprsBelow
  exprLinear := h.exprLinear
  exprBackward := h.exprBackward
  contentsFree := ⟨by rw [contents_subdivide]; exact h.contentsFree.1,
    forall_faces_subdivide fun f hf => h.contentsFree.2 f hf⟩
  contentItems := forall_faces_subdivide fun f hf => by
    obtain ⟨its, h1, h2⟩ := h.contentItems f hf
    exact ⟨its, h1, by rw [faceReading_subFace']; exact h2⟩
  stretchesKeyed := stretchesKeyed_subdivide h.stretchesKeyed
  facesNodup := facesNodup_subdivide h.facesNodup
  keysNodup := by rw [rtrees_subdivide_flatMap _ rfl]; exact h.keysNodup
  wordsNonempty := h.wordsNonempty
  formItems := h.formItems
  mapsFree := fun fm hfm => ⟨(h.mapsFree fm hfm).1, (h.mapsFree fm hfm).2.1,
    forall_faces_subdivide fun f hf => (h.mapsFree fm hfm).2.2 f hf⟩
  formsNodup := h.formsNodup
  formsInBanks := h.formsInBanks
  formsGen := h.formsGen
  exprTyped := h.exprTyped
  entriesStart := entriesStart_subdivide hbn h.facesNodup.2.1 h.entriesStart
  fixedArity := h.fixedArity
  programOn := h.programOn
  itemsOfTrees := by
    rw [allItems_subdivide, ritems_subdivide]
    exact h.itemsOfTrees
  vertexLeaves := fun v hv => by
    rcases vertexTrees_subdivide_mem hv with hv | hv
    · exact h.vertexLeaves v hv
    · exact .inr hv
  stretchesShaded := stretchesShaded_subdivide hsh h.stretchesKeyed.2 h.stretchesShaded
  contentLetters := forall_faces_subdivide fun f hf => by
    rw [faceReading_subFace']
    simp only [itemWord_subdivide]
    exact h.contentLetters f hf
  belowSep := belowSep_subdivide h.belowSep
  contentWord := forall_faces_subdivide fun f hf => by
    rw [faceReading_subFace', show (r.subdivide j c).itemWord = r.itemWord from funext itemWord_subdivide]
    exact h.contentWord f hf

/-- **The invariants of the run after the subdivision** of the edge of an unshaded dart `j` whose paired dart is a
dart of the record. -/
theorem RunInv.subdivide (h : RunInv K r) (hbn : r.subB j < r.graph.count)
    (hsh : r.graph.shaded.getD j false = false) : RunInv K (r.subdivide j c) where
  normal := ⟨fun v hv => by
      rcases vertexTrees_subdivide_mem hv with hv | hv
      · exact h.normal.1 v hv
      · exact .inr hv,
    fun s hs t ht => by
      obtain ⟨s0, hs0, e⟩ := stretches_subdivide_mem hs
      rw [e] at ht
      exact h.normal.2 s0 hs0 t ht⟩
  backward := h.backward
  treesBelow := fun t ht => by
    rcases mem_trees_subdivide ht with ht | rfl
    · exact h.treesBelow t ht
    · exact trivial
  fit := fun t ht => by
    rcases mem_trees_subdivide ht with ht | rfl
    · exact h.fit t ht
    · exact trivial
  keyed := by
    unfold Record.ItemsKeyed
    rw [allItems_subdivide, crossingKeys_subdivide, readoutKeys_subdivide]
    exact h.keyed
  typed := h.typed
  exprsBelow := h.exprsBelow
  exprLinear := h.exprLinear
  exprBackward := h.exprBackward
  contentsFree := ⟨by rw [contents_subdivide]; exact h.contentsFree.1,
    forall_faces_subdivide fun f hf => h.contentsFree.2 f hf⟩
  contentItems := forall_faces_subdivide fun f hf => by
    obtain ⟨its, h1, h2⟩ := h.contentItems f hf
    exact ⟨its, h1, by rw [faceReading_subFace']; exact h2⟩
  stretchesKeyed := stretchesKeyed_subdivide h.stretchesKeyed
  facesNodup := facesNodup_subdivide h.facesNodup
  keysNodup := by rw [rtrees_subdivide_flatMap _ rfl]; exact h.keysNodup
  wordsNonempty := h.wordsNonempty
  formItems := h.formItems
  mapsFree := fun fm hfm => ⟨(h.mapsFree fm hfm).1, (h.mapsFree fm hfm).2.1,
    forall_faces_subdivide fun f hf => (h.mapsFree fm hfm).2.2 f hf⟩
  formsNodup := h.formsNodup
  formsInBanks := h.formsInBanks
  formsGen := h.formsGen
  exprTyped := h.exprTyped
  entriesStart := entriesStart_subdivide hbn h.facesNodup.2.1 h.entriesStart
  fixedArity := h.fixedArity
  itemsOfTrees := by
    rw [allItems_subdivide, ritems_subdivide]
    exact h.itemsOfTrees
  stretchesShaded := stretchesShaded_subdivide hsh h.stretchesKeyed.2 h.stretchesShaded
  contentLetters := forall_faces_subdivide fun f hf => by
    rw [faceReading_subFace']
    simp only [itemWord_subdivide]
    exact h.contentLetters f hf
  belowSep := belowSep_subdivide h.belowSep
  contentWord := forall_faces_subdivide fun f hf => by
    rw [faceReading_subFace', show (r.subdivide j c).itemWord = r.itemWord from funext itemWord_subdivide]
    exact h.contentWord f hf

/-- **The base-vector forms stay sound after the subdivision.** -/
theorem Record.FormsSound.subdivide (h : r.FormsSound K Kt) : (r.subdivide j c).FormsSound K Kt :=
  ⟨h.1, forall_faces_subdivide fun f hf => h.2 f hf⟩

/-- Under a denotation, the dart paired with the dart of `a` is a dart of the record. -/
theorem subB_lt_of_denotesE {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count}
    {st : OState Dt} (h : DenotesE Kt K r nm e st) (a : Dt) : r.subB (e a).val < r.graph.count := by
  rw [Record.subB, ← h.2.1.2.1 a]; exact (e _).isLt

/-- Under a denotation, the dart of a white dart `a` is unshaded. -/
theorem shaded_of_denotesE {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count}
    {st : OState Dt} (h : DenotesE Kt K r nm e st) {a : Dt} (ha : st.C.faceColour a = false) :
    r.graph.shaded.getD (e a).val false = false := by
  rw [← h.2.1.2.2.2.1 a, ha]

end SymPlGH.Paper.Section14Record
