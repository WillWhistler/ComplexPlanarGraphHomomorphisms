module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeCloseNode
public import SymPlGH.Paper.Section14RecordPlusRunsFaceSlots
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormMergeOcc
public import SymPlGH.Paper.Section14RecordEntranceRunInvExprs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeReps
public import SymPlGH.Paper.Section14RecordPlusRunsChainSpansFacts

/-!
# The letters of the rotated and cut targets against the readings (Theorem 14.10, `The diagram`)

The target items of a content read the word of its reading (`Record.itemsWord_faceTarget`). When the items are cut
after the letters of the first items `X` of the reading (`splitItems`), the first part reads the word of `X` and its
ports have as many letters as the letters of `X` (`split_reading`); a rotation by the letters of `X` reads `Y X` and
moves the ports by the letters of `X` (`rot_reading`), the letters of the reading moving with them
(`itemSlots_rotate`). A port of the dual `p₀` of a node `p`, read backwards, has the occurrences of the port of `p`
read forwards (`portOccs_dual_node`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P}

theorem flatW_flatMap_itemWord_length (r : Record) (X : List RItem) :
    (Cat.flatW (X.flatMap r.itemWord)).length = (Record.itemSlots Cat r X).length := by
  induction X with
  | nil => simp [PlusCatalogue.flatW, Record.itemSlots]
  | cons it X ih =>
      rw [List.flatMap_cons, PlusCatalogue.flatW, List.flatMap_append, List.length_append, ← PlusCatalogue.flatW,
        ← PlusCatalogue.flatW, ih, flatW_itemWord_length (Cat := Cat) (r := r) it]
      simp [Record.itemSlots]

theorem pLen_ports_flatW {ws : WordProgram} (l : List Item) (hl : ∀ it ∈ l, it.InProgram ws) :
    Cat.pLen ws (Cat.ports ws l) = (Cat.flatW (itemsWord ws l)).length := by
  rw [← PlusCatalogue.length_pw, Cat.pw_ports ws l hl, List.length_map]

/-- **Items cut after the letters of the first items of their reading.** -/
theorem split_reading (r : Record) {l a b : List Item} {X Y : List RItem}
    (hl : ∀ it ∈ l, it.InProgram r.program) (hw : itemsWord r.program l = (X ++ Y).flatMap r.itemWord)
    (hs : splitItems r.program (X.flatMap r.itemWord).length l = some (a, b)) :
    l = a ++ b ∧ itemsWord r.program a = X.flatMap r.itemWord ∧ itemsWord r.program b = Y.flatMap r.itemWord ∧
      Cat.pLen r.program (Cat.ports r.program a) = (Record.itemSlots Cat r X).length ∧
      Cat.pLen r.program (Cat.ports r.program b) = (Record.itemSlots Cat r Y).length := by
  obtain ⟨h1, -⟩ := splitItems_spec r.program _ l (a, b) hs
  obtain ⟨wa, wb⟩ := splitItems_words r.program hs
  rw [hw, List.flatMap_append, List.take_left] at wa
  rw [hw, List.flatMap_append, List.drop_left] at wb
  have ha : ∀ it ∈ a, it.InProgram r.program := fun it hit => hl it (by rw [h1]; exact List.mem_append_left _ hit)
  have hb : ∀ it ∈ b, it.InProgram r.program := fun it hit => hl it (by rw [h1]; exact List.mem_append_right _ hit)
  refine ⟨h1, wa, wb, ?_, ?_⟩
  · rw [pLen_ports_flatW a ha, wa, flatW_flatMap_itemWord_length]
  · rw [pLen_ports_flatW b hb, wb, flatW_flatMap_itemWord_length]

/-- **A rotation by the letters of the first items of the reading** (see the head of the file). -/
theorem rot_reading (r : Record) {t t' : List Item} {X Y : List RItem}
    {o : Option (List (ℕ × Bool) × List (ℕ × Bool))}
    (hl : ∀ it ∈ t, it.InProgram r.program) (hw : itemsWord r.program t = (X ++ Y).flatMap r.itemWord)
    (h : RotItems Cat r.program (X.flatMap r.itemWord).length t o t') (hn : o = none → X = []) :
    itemsWord r.program t' = (Y ++ X).flatMap r.itemWord ∧ (∀ it ∈ t', it.InProgram r.program) ∧
      rotOPorts o (Cat.ports r.program t) = Cat.ports r.program t' ∧
      ∃ W₁ W₂, Cat.ports r.program t = W₁ ++ W₂ ∧ Cat.ports r.program t' = W₂ ++ W₁ ∧
        Cat.pLen r.program W₁ = (Record.itemSlots Cat r X).length ∧ Cat.rotOLen r.program o = Cat.pLen r.program W₁ := by
  have hp := (rotItems_ports h).2
  cases o with
  | none =>
    have hX := hn rfl
    subst hX
    simp only [RotItems] at h
    subst h
    refine ⟨by simpa using hw, hl, rfl, [], Cat.ports r.program t', by simp, by simp, ?_, rfl⟩
    simp [PlusCatalogue.pLen, Record.itemSlots]
  | some YC =>
    obtain ⟨cY, cC, hs, h1, h2, ht⟩ := h
    obtain ⟨e, wY, wC, lY, -⟩ := split_reading (Cat := Cat) r hl hw hs
    refine ⟨?_, ?_, hp, Cat.ports r.program cY, Cat.ports r.program cC, ?_, ?_, lY, by show Cat.pLen r.program YC.1 = _; rw [h1]⟩
    · rw [ht]; simp only [itemsWord, List.flatMap_append] at wY wC ⊢; rw [wY, wC]
    · intro it hit; rw [ht] at hit
      exact hl it (by rw [e]; rcases List.mem_append.mp hit with h | h <;> simp [h])
    · rw [e, ports_append_items]
    · rw [ht, ports_append_items]

theorem itemSlots_rotate (r : Record) (X Y : List RItem) :
    (Record.itemSlots Cat r (X ++ Y)).rotate (Record.itemSlots Cat r X).length =
      Record.itemSlots Cat r (Y ++ X) := by
  rw [itemSlots_append, itemSlots_append, List.rotate_append_length_eq]

/-- **The occurrences in the port of a dual node read backwards** are those of the port of its node read forwards. -/
theorem portOccs_dual_node (hF : Cat.FlatCat) {ws : WordProgram} (hB : Backward ws) {i j q : ℕ} (hi : i < ws.length)
    (hq : q < ws.length) (hiq : i ≠ q) (hd : ws[i]? = some (.dual j)) (kd : ℕ × Bool) :
    kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws i, true) ↔
      kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws j, false) := by
  have hdi : ws[i] = .dual j := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hd)
  have hji : j < i := by have := hB i hi; rw [hdi] at this; exact this
  have hdg : ws.getD i .empty = .dual j := by rw [List.getD_eq_getElem _ _ hi, hdi]
  have hdual := (hF ws hB i hi q hq).2.1 j hdg
  rw [ite_f hiq, List.nil_append] at hdual
  have hwP : ((Cat.plusProgram ws).word (Cat.flatAddr ws i)).length =
      ((Cat.plusProgram ws).word (Cat.flatAddr ws j)).length := by
    rw [Cat.word_flatAddr ws _ hi, Cat.word_flatAddr ws _ (by omega), word_dual ws i hi j hji hdi]
    have := length_flatW_dualWord (Cat := Cat) (ws.word j)
    unfold PlusCatalogue.flatW at this; exact this
  rw [portOccs_true_eq, hdual, portOccs_true_eq, List.map_map]
  constructor
  · intro h
    obtain ⟨kd₀, h₀, rfl⟩ := List.mem_map.mp h
    have hb := portOccs_le_length (Cat.plusProgram ws) _ _ _ h₀
    simp only [portWordAt, Bool.false_eq_true, ite_false] at hb
    convert h₀ using 1
    simp only [Function.comp_apply, Bool.not_not]
    ext
    · simp; omega
    · simp
  · intro h
    refine List.mem_map.mpr ⟨kd, h, ?_⟩
    have hb := portOccs_le_length (Cat.plusProgram ws) _ _ _ h
    simp only [portWordAt, Bool.false_eq_true, ite_false] at hb
    simp only [Function.comp, Bool.not_not]
    ext
    · simp; omega
    · simp

end SymPlGH.Paper.Section14Record
