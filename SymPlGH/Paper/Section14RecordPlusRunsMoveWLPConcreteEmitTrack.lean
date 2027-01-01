module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitSomeL
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteTrack
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexJoinBack
public import SymPlGH.Paper.Section14RecordMoveWLPRunInvItems
public import SymPlGH.Paper.Section14RecordMoveWLPLetters
public import SymPlGH.Paper.Section14RecordMoveWLPEmissionLeft
public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvKeys

/-!
# The record with the emitted vector before its last rotation, as a face replaced (Lemma 14.11, proof of Lemma 14.23)

The record `Record.wlpTrackEmit` is the record `Record.wlpTrackPre` with the bigon reading the emitted reading over
the emitted node and the readout leaf of (B2) attached to the tree of the hub (`Record.wlpTrackEmit_eq`): the tree of
the hub keeps its crossings and gains the readout leaf when it is split (`emitHub_crossingsKN`,
`emitHub_readouts`). The record before has the program, the expressions and the trees of the move, and its
faces read only items of the record of the move, all with keys below the fresh key (`Record.wlpTrackPre_basics`,
`Record.wlpTrackPre_key_lt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-! ## The tree of the hub with the readout leaf -/

theorem emitHub_crossingsKN (ro : Option (ℕ × ℕ × ℕ)) (T : RTree) :
    (hubAddReadout ro T).crossingsKN = T.crossingsKN := by
  rcases ro with _ | ⟨key, k, p⟩
  · rfl
  · unfold hubAddReadout
    rcases hs : hubSplit T with _ | ⟨U, cz, th⟩
    · simp only [hs]
    · rcases leafHub_cases hs with ⟨k', p', inv, rfl, rfl | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl | ⟨rfl, rfl⟩⟩ <;>
        simp [hs, RTree.crossingsKN, RForest.crossingsKN]

theorem emitHub_crossingsKI (ro : Option (ℕ × ℕ × ℕ)) (T : RTree) :
    (hubAddReadout ro T).crossingsKI = T.crossingsKI := by
  rcases ro with _ | ⟨key, k, p⟩
  · rfl
  · unfold hubAddReadout
    rcases hs : hubSplit T with _ | ⟨U, cz, th⟩
    · simp only [hs]
    · rcases leafHub_cases hs with ⟨k', p', inv, rfl, rfl | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl | ⟨rfl, rfl⟩⟩ <;>
        simp [hs, RTree.crossingsKI, RForest.crossingsKI]

theorem emitHub_readouts (key k p : ℕ) (T : RTree) (x : ℕ × ℕ × ℕ) :
    x ∈ (hubAddReadout (some (key, k, p)) T).readoutsKND ↔
      x ∈ T.readoutsKND ∨ (x = (key, p, 0) ∧ hubSplit T ≠ none) := by
  unfold hubAddReadout
  rcases hs : hubSplit T with _ | ⟨U, cz, th⟩
  · simp [hs]
  · rcases leafHub_cases hs with ⟨k', p', inv, rfl, rfl | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl | ⟨rfl, rfl⟩⟩ <;>
      simp [hs, RTree.readoutsKND, RForest.readoutsKND] <;> tauto

/-! ## The record before the emission -/

section Pre

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)

/-- **The record with the emitted vector before its last rotation is a face replaced.** -/
theorem Record.wlpTrackEmit_eq (r F : Record) (d : ℕ) :
    r.wlpTrackEmit ops cT dT d F = (r.wlpTrackPre ops cT dT d F).swapRec (r.wlpBigonIdx d)
      (r.wlpEmitReading ops cT dT d) (r.wlpEmitNode ops cT d) (r.graph.leafR₂ d)
      (hubAddReadout (r.leafReadout (leafEmission ops cT dT) d)) := rfl

theorem Record.wlpTrackAlign_basics (r F : Record) (d : ℕ) :
    (r.wlpTrackAlign ops d F).program = F.program ∧ (r.wlpTrackAlign ops d F).exprs = F.exprs ∧
      (r.wlpTrackAlign ops d F).vertexTrees = r.vertexTrees ∧ (r.wlpTrackAlign ops d F).stretches = r.stretches ∧
      (r.wlpTrackAlign ops d F).faces.length = r.faces.length := by
  unfold Record.wlpTrackAlign
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, List.length_set ..⟩

theorem Record.wlpTrackPre_basics (r F : Record) (d : ℕ) :
    (r.wlpTrackPre ops cT dT d F).program = F.program ∧ (r.wlpTrackPre ops cT dT d F).exprs = F.exprs ∧
      (r.wlpTrackPre ops cT dT d F).vertexTrees = r.vertexTrees ∧
      (r.wlpTrackPre ops cT dT d F).stretches = r.stretches ∧
      (r.wlpTrackPre ops cT dT d F).faces.length = r.faces.length := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := Record.wlpTrackAlign_basics ops r F d
  unfold Record.wlpTrackPre
  split
  · exact ⟨h1, h2, h3, h4, h5⟩
  · exact ⟨h1, h2, h3, h4, by rw [Record.rotWrap, List.length_set, h5]⟩

theorem Record.wlpTrackPre_trees (r F : Record) (d : ℕ) :
    Record.trees (r.wlpTrackPre ops cT dT d F) = Record.trees r := by
  obtain ⟨-, -, h3, h4, -⟩ := Record.wlpTrackPre_basics ops cT dT r F d
  unfold Record.trees; rw [h3, h4]

/-- The items of the faces after `rotWrap` lie in a set holding the new reading and the old faces. -/
theorem rotWrap_items {s : Record} {fi : ℕ} {R : List RItem} {c'' : ℕ} {S : RItem → Prop} (hR : ∀ it ∈ R, S it)
    (h : ∀ f, ∀ it ∈ Record.faceReading (s.faces.getD f ([], [], 0)), S it) :
    ∀ f, ∀ it ∈ Record.faceReading ((s.rotWrap fi R c'').faces.getD f ([], [], 0)), S it := by
  intro f it hit
  by_cases hf : f = fi
  · subst hf
    by_cases hlt : f < s.faces.length
    · have : (s.rotWrap f R c'').faces.getD f ([], [], 0) = ((s.faces.getD f ([], [], 0)).1, [R], c'') := by
        show (s.faces.set f _).getD f _ = _
        simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_set_self hlt]; rfl
      rw [this] at hit
      simp [Record.faceReading] at hit
      exact hR it hit
    · have : (s.rotWrap f R c'').faces.getD f ([], [], 0) = ([], [], 0) := by
        show (s.faces.set f _).getD f _ = _
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_none (by simp; omega)]; rfl
      rw [this] at hit; simp [Record.faceReading] at hit
  · have : (s.rotWrap fi R c'').faces.getD f ([], [], 0) = s.faces.getD f ([], [], 0) := by
      show (s.faces.set fi _).getD f _ = _
      simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_set_ne (Ne.symm hf)]
    rw [this] at hit; exact h f it hit

theorem faceReading_getD_allItems (r : Record) :
    ∀ f, ∀ it ∈ Record.faceReading (r.faces.getD f ([], [], 0)), it ∈ r.allItems := by
  intro f it hit
  rw [Record.allItems_eq]
  by_cases hf : f < r.faces.length
  · rw [List.getD_eq_getElem _ _ hf] at hit
    exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hf, (faceReading_mem_iff _ _).mp hit⟩
  · rw [List.getD_eq_default _ _ (by omega)] at hit; simp [Record.faceReading] at hit

theorem mem_rotate_list {α : Type} {l : List α} {k : ℕ} {x : α} (h : x ∈ l.drop k ++ l.take k) : x ∈ l := by
  rcases List.mem_append.mp h with h | h
  · exact List.mem_of_mem_drop h
  · exact List.mem_of_mem_take h

/-- **The faces of the record before the emission read only items of the record of the move.** -/
theorem Record.wlpTrackPre_items (r F : Record) (d : ℕ) :
    ∀ f, ∀ it ∈ Record.faceReading ((r.wlpTrackPre ops cT dT d F).faces.getD f ([], [], 0)), it ∈ r.allItems := by
  have hA : ∀ f, ∀ it ∈ Record.faceReading ((r.wlpTrackAlign ops d F).faces.getD f ([], [], 0)), it ∈ r.allItems := by
    unfold Record.wlpTrackAlign
    split
    · exact faceReading_getD_allItems r
    · exact rotWrap_items (s := r.withPEOf F) (S := fun it => it ∈ r.allItems)
        (fun it hit => faceReading_getD_allItems r _ it (mem_rotate_list hit)) (faceReading_getD_allItems r)
  unfold Record.wlpTrackPre
  split
  · exact hA
  · exact rotWrap_items (s := r.wlpTrackAlign ops d F) (S := fun it => it ∈ r.allItems)
      (fun it hit => faceReading_getD_allItems r _ it (mem_rotate_list hit)) hA

/-- **The keys of the record before the emission lie below the fresh key.** -/
theorem Record.wlpTrackPre_fresh (r F : Record) (d : ℕ) :
    (∀ p, (r.freshKey, p) ∉ Record.crossingItems (r.wlpTrackPre ops cT dT d F)) ∧
      (∀ p e, (r.freshKey, p, e) ∉ Record.readoutItems (r.wlpTrackPre ops cT dT d F)) ∧
      (∀ f, ∀ it ∈ Record.faceReading ((r.wlpTrackPre ops cT dT d F).faces.getD f ([], [], 0)), it.key ≠ r.freshKey) := by
  have ht := Record.wlpTrackPre_trees ops cT dT r F d
  refine ⟨fun p hp => ?_, fun p e hp => ?_, fun f it hit => ?_⟩
  · unfold Record.crossingItems at hp; rw [ht] at hp
    obtain ⟨t, htm, hmem⟩ := List.mem_flatMap.mp hp
    exact freshKey_not_mem r htm (crossingsKN_key hmem)
  · unfold Record.readoutItems at hp; rw [ht] at hp
    obtain ⟨t, htm, hmem⟩ := List.mem_flatMap.mp hp
    exact freshKey_not_mem r htm (readoutsKND_key hmem)
  · exact Nat.ne_of_lt (lt_freshKey_of_item r (Record.wlpTrackPre_items ops cT dT r F d f it hit))

end Pre

end SymPlGH.Paper.Section14Record
