module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStagePassCover
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivNewPorts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveExtendInv

/-!
# The new nodes and the new key of a pass (Theorem 14.10, `Clearing`; Lemma 14.40, the new nodes)

The string of the pieces is written with duals and concatenations only, so every letter of the program of a pass by a
new crossing is an old node (`passGrown_oldLetter`). A new node occurs in no old content, no port of an old item and
at no side of an item of the grown record (`passGrown_newO`, `passGrown_newW`, `passGrown_newSide`). The key of the
new crossing is that of no crossing, readout leaf, passage or item before the pass (`passGrown_freshKey`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- No node of the list is a letter. -/
def NoLetterNodes (more : WordProgram) : Prop := ∀ n ∈ more, ∀ c o, n ≠ .letter c o

theorem foldl_writePiece_noLetters : ∀ (ps : List (ℕ × Bool)) (s : WordProgram × ℕ),
    ∃ more, (ps.foldl writePiece s).1 = s.1 ++ more ∧ NoLetterNodes more
  | [], s => ⟨[], by simp, fun n hn => by simp at hn⟩
  | x :: ps, s => by
    obtain ⟨m, hm, hn⟩ := foldl_writePiece_noLetters ps (writePiece s x)
    rw [List.foldl_cons, hm]
    unfold writePiece
    split
    · refine ⟨[.dual x.1, .cat s.2 s.1.length] ++ m, by simp, fun n h c o => ?_⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (rfl | rfl) | h
      · simp
      · simp
      · exact hn n h c o
    · refine ⟨[.cat s.2 x.1] ++ m, by simp, fun n h c o => ?_⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | h
      · simp
      · exact hn n h c o

theorem writePieces_noLetters (ws : WordProgram) (ps : List (ℕ × Bool)) :
    ∃ more, (writePieces ws ps).1 = ws ++ more ∧ NoLetterNodes more := by
  cases ps with
  | nil => exact ⟨[.empty], rfl, fun n h c o => by simp at h; subst h; simp⟩
  | cons x ps =>
    obtain ⟨m, hm, hn⟩ := foldl_writePiece_noLetters ps (firstPiece ws x)
    show ∃ more, (ps.foldl writePiece (firstPiece ws x)).1 = ws ++ more ∧ NoLetterNodes more
    rw [hm]
    unfold firstPiece
    split
    · refine ⟨[.dual x.1] ++ m, by simp, fun n h c o => ?_⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | h
      · simp
      · exact hn n h c o
    · exact ⟨m, rfl, hn⟩

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {letters : List ℕ} {r : Record} {k : ℕ}

theorem passKey_crossing_ne {κ p : ℕ} (h : (κ, p) ∈ Record.crossingItems r) : κ < r.keyBound := by
  obtain ⟨t, ht, hc⟩ := List.mem_flatMap.mp h
  rw [RTree.crossingsKN_eq] at hc
  obtain ⟨c, hc, he⟩ := List.mem_map.mp hc
  have := keyBound_gt r ht (RTree.key_mem_of_crossData t c hc)
  simp only [Prod.mk.injEq] at he
  rw [← he.1]; exact this

theorem passKey_readout_ne {κ p d : ℕ} (h : (κ, p, d) ∈ Record.readoutItems r) : κ < r.keyBound := by
  obtain ⟨t, ht, hc⟩ := List.mem_flatMap.mp h
  exact keyBound_gt r ht (RTree.key_mem_of_readouts t _ hc)

section Fresh

variable (hS : StageInv K letters r) (hs : PassSpot r k) (hf : r.passFresh k = true)
include hS hs hf

/-- **Every letter of the grown program is an old node.** -/
theorem passGrown_oldLetter {q : ℕ} (h : ∃ c o, (r.passGrown k).program.getD q .empty = .letter c o) :
    q < r.program.length := by
  by_contra hq
  obtain ⟨c, o, hl⟩ := h
  obtain ⟨m, hm, hn⟩ := writePieces_noLetters r.program (intervalPieces (r.passFz k))
  rw [passGrown_program_fresh hS hs hf, hm] at hl
  by_cases hq' : q < (r.program ++ m).length
  · rw [List.getD_eq_getElem _ _ hq', List.getElem_append_right (by omega)] at hl
    exact hn _ (List.getElem_mem _) c o hl
  · rw [List.getD_eq_default _ _ (by omega)] at hl
    cases hl

theorem passGrown_backward : Backward (r.passGrown k).program := by
  rw [passGrown_program, passRec_program hs.fz_ne]; exact (passWs_facts hS hs).2.1

/-- **The key of the new crossing is fresh in the grown record.** -/
theorem passGrown_freshKey :
    (∀ p, (r.passKey k, p) ∉ Record.crossingItems (r.passGrown k)) ∧
    (∀ p d, (r.passKey k, p, d) ∉ Record.readoutItems (r.passGrown k)) ∧
    (∀ it ∈ (r.passGrown k).allItems, it.key ≠ r.passKey k) ∧
    r.passKey k ∉ (Record.crossingInvs (r.passGrown k)).map Prod.fst := by
  have hK := passKey_fresh_eq hS hs hf
  refine ⟨fun p h => ?_, fun p d h => ?_, fun it hit => allItems_key_ne hS hs hf hit, fun h => ?_⟩
  · have := passKey_crossing_ne (r := r) h; omega
  · have := passKey_readout_ne (r := r) h; omega
  · obtain ⟨x, hx, he⟩ := List.mem_map.mp h
    obtain ⟨t, ht, hc⟩ := List.mem_flatMap.mp hx
    rw [RTree.crossingsKI_eq] at hc
    obtain ⟨c, hc, he'⟩ := List.mem_map.mp hc
    have := keyBound_gt r ht (RTree.key_mem_of_crossData t c hc)
    subst he'
    simp only at he
    omega

/-- **A new node occurs at no side of an item of the grown record.** -/
theorem passGrown_newSide (hF : Cat.FlatCat) {q : ℕ} (hnew : r.program.length ≤ q)
    (hq : q < (r.passGrown k).program.length) (κ c : ℕ) (kd : ℕ × Bool) :
    ¬ Record.SideOcc Cat (r.passGrown k) q κ c kd := fun h =>
  sideOcc_new hF (passGrown_backward hS hs hf) rfl hq hnew (fun p' hp' => by
    rcases hp' with hp' | ⟨e, hp'⟩
    · exact Record.ProgGrow.crossNode hS.growInv
        (⟨⟨[], (List.append_nil _).symm⟩, rfl, rfl, rfl, rfl, rfl⟩ : Record.ProgGrow r r) hp'
    · exact Record.ProgGrow.readNode hS.growInv
        (⟨⟨[], (List.append_nil _).symm⟩, rfl, rfl, rfl, rfl, rfl⟩ : Record.ProgGrow r r) hp') h

/-- **A new node occurs in no port of an old item.** -/
theorem passGrown_newW (hF : Cat.FlatCat) {q : ℕ} (hnew : r.program.length ≤ q)
    (hq : q < (r.passGrown k).program.length) {l : List Item} (hl : ∀ it ∈ l, it.InProgram r.program) :
    ∀ w ∈ Cat.ports (r.passGrown k).program l,
      portOccs (Cat.plusProgram (r.passGrown k).program) (Cat.flatAddr (r.passGrown k).program q) w = [] :=
  portOccs_ports_new hF (passGrown_backward hS hs hf) hq hnew rfl hl

end Fresh

end SymPlGH.Paper.Section14Record
