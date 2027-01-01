module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeBlocks
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeBackInh

/-!
# The occurrences of the leaves in the merged content stand at old occurrences (Theorem 14.10, `The diagram`)

An old occurrence moved forward (`Record.mergeFwdB`) has letters that go back to letters on the runs of its own
letters (`fwdB_letter_back`): an occurrence of one of the two contents moved into the merged content goes back to
itself (`mergeBack_inh`); an occurrence of another face or of a kept side is unchanged; an occurrence at a closed side
moved to the bend of its closing goes back, letter by letter, to the letters of the target before the closing at the
far side (the first closing) or the near side (the second), joined across the crossing to the side
(`cap_letter_back`). So every occurrence of a leaf of the program in the merged content lies on the run of an old
occurrence of the leaf (`occ_merge`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
variable {r R : Record} {fB fD mF kP kR pP pR n₀ : ℕ} {φ : ℕ → ℕ}
  {o₁ o₂ o₅ : Option (List (ℕ × Bool) × List (ℕ × Bool))}
  {o₃ o₆ : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))} {WB WD : List (ℕ × Bool)}
  (h : Record.MergeSteps Cat K r R fB fD mF o₁ o₂ o₅ o₃ o₆ kP kR WB WD)
  (ho : Record.MergeOccs Cat K r R fB fD mF o₁ o₂ o₅ o₃ o₆ kP kR pP pR n₀ WB WD)
include h ho

omit h ho in
theorem getD_map_of {α β : Type} {l : List α} {g : α → β} {L : List β} (hl : l.map g = L) {j : ℕ} {v : β} (d : α)
    (hv : L[j]? = some v) : g (l.getD j d) = v := by
  rw [← hl, List.getElem?_map] at hv
  obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp hv
  rw [List.getD_eq_getElem?_getD, ha]; exact he

/-- **The letters at a bend of a closed side go back to the side.** -/
theorem cap_letter_back {q : ℕ} (hq : q < n₀) (hn : 0 < Record.itemLen Cat r q) {κ c off : ℕ} {rev : Bool}
    (hg : mgGone o₃ o₆ kP kR κ) (hS : Record.WBlockAt Cat K r q (.side κ c off rev)) {p : ℕ}
    (hp : p < Record.itemLen Cat r q) :
    Record.WLinked Cat K r (.side κ c (occPos (Record.itemLen Cat r q) (off, rev) p))
      (mergeBack Cat r.program fB fD (Record.nodeTagged Cat K r (Record.faceContent r fB))
        (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃ o₆
        (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
          (Record.mgCap Cat r (Record.nodeTagged Cat K r (Record.faceContent r fB))
            (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃ o₆ kP pP pR q κ c off rev) p)) := by
  have hql : q < r.program.length := lt_of_lt_of_le hq ho.n₀_le
  have hqn : ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length = Record.itemLen Cat r q := by
    rw [Cat.word_flatAddr _ _ hql]; rfl
  -- the side of a closed crossing
  have hside : Record.SideOcc Cat r q κ c (off, rev) := (wBlockAt_side_iff Cat K r q κ c off rev).mp hS
  obtain ⟨p₀, hp₀⟩ : ∃ p₀, (κ, p₀) ∈ Record.crossingItems r := by
    rcases hg with ⟨⟨t, ht⟩, rfl⟩ | ⟨⟨t, ht⟩, rfl⟩
    · exact ⟨_, ho.hP t ht⟩
    · exact ⟨_, ho.hR t ht⟩
  have hkey : ∀ p', ((κ, p') ∈ Record.crossingItems r ∨ ∃ d, (κ, p', d) ∈ Record.readoutItems r) → p' = p₀ := by
    rintro p' (h1 | ⟨d, h1⟩)
    · exact ho.hcu _ _ _ h1 hp₀
    · exact (ho.hdisj _ _ _ _ hp₀ h1).elim
  have hc : c = 0 ∨ c = 1 := by
    rcases hside.1 with ⟨p', hp', hc2⟩ | ⟨p', d, hp', -⟩
    · omega
    · exact (ho.hdisj _ _ _ _ hp₀ hp').elim
  obtain ⟨-, p', hp', hsd⟩ := hside
  rw [hkey p' hp'] at hsd
  have hp₀l := ho.hcl _ _ hp₀
  have hle := occ_le Cat r.program hsd
  have hqq : Cat.qLen r.program (Cat.flatAddr r.program q) = Record.itemLen Cat r q := (itemLen_eq_qLen hql).symm
  rw [plen_flatAddr_itemLen hp₀l, hqq] at hle
  have hop : occPos (Record.itemLen Cat r q) (off, rev) p < Record.itemLen Cat r p₀ := by
    unfold occPos; split <;> simp at hle ⊢ <;> omega
  by_cases hfirst : (∃ t, o₃ = some t) ∧ κ = kP
  · obtain ⟨⟨t, ht⟩, rfl⟩ := hfirst
    have hpp : p₀ = pP := ho.hcu _ _ _ hp₀ (ho.hP t ht)
    subst hpp
    obtain ⟨p₁, X₁, X₂, hcr, hS₀, hA, hm⟩ := h.regions.first t ht
    have hp₁ : p₁ = p₀ := ho.hcu _ _ _ hcr hp₀
    subst hp₁
    obtain ⟨A, y, Bp⟩ := t
    subst ht
    simp only at hA hm
    have h2m : (Record.itemSlots Cat r [⟨κ, some true, p₁⟩, ⟨κ, some false, p₁⟩]).length =
        Record.itemLen Cat r p₁ + Record.itemLen Cat r p₁ := by simp [Record.itemSlots]
    have hyl : Cat.plen r.program y = Record.itemLen Cat r p₁ := by omega
    rw [Record.mgCap_first rfl]
    set kd' := capBend (Record.itemLen Cat r p₁) (Record.itemLen Cat r q) c farSide (off, rev) with hkd'
    set k := occPos (Record.itemLen Cat r q) kd' p with hkdef
    have hk : k < Record.itemLen Cat r p₁ := by
      rw [hkdef, hkd']
      rcases hc with rfl | rfl
      · simp only [capBend, farSide, show (0 : ℕ) ≠ 1 by omega, if_false]; exact hop
      · simp only [capBend, farSide, if_true]
        unfold occPos at hop ⊢; cases rev <;> simp at hop ⊢ <;> omega
    -- the letter at the bend goes back to the far side
    set j := Cat.pLen r.program A + (Record.itemLen Cat r p₁ - 1 - k) with hj
    have hjs : (Record.mgSlotsT Cat r fB fD o₁ o₂)[j]? = some (κ, farSide, Record.itemLen Cat r p₁ - 1 - k) := by
      rw [hS₀, hj, hA]
      exact itemSlots_getElem?_of_split Cat r X₁ ⟨κ, some true, p₁⟩ _ (by simp only; omega)
    have hjl : j < (Record.mgTgtT Cat K r fB fD o₁ o₂).length := by
      rw [← length_mgSlotsT h.lB h.lD]; exact (List.getElem?_eq_some_iff.mp hjs).1
    obtain ⟨v, hv⟩ : ∃ v, (Record.mgTgtT Cat K r fB fD o₁ o₂)[j]? = some v := ⟨_, List.getElem?_eq_getElem hjl⟩
    have hback : mergeBack Cat r.program fB fD (Record.nodeTagged Cat K r (Record.faceContent r fB))
        (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ (some (A, y, Bp)) o₆
        (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
          (shiftB (Cat.rotOShift r.program o₅) (capBlock (Cat := Cat) (ws := r.program)
            (mgT Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB))
              (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂) A kd')) p) = v := by
      have hT := leafCount_rotO_ge (ws := r.program) (Cat := Cat) o₅ (mgZ3 Cat r.program
        (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD))
        o₁ o₂ (some (A, y, Bp)))
      have hlc : leafCount (mgZ3 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB))
          (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ (some (A, y, Bp))) =
          leafCount (mgT Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB))
            (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂) +
          leafCount (Cat.capStepM r.program A y Bp) := rfl
      have hcap : leafCount (Cat.capStepM r.program A y Bp) = leafCount (Cat.idPorts r.program A) + 1 +
          leafCount (Cat.idPorts r.program Bp) := by
        simp [PlusCatalogue.capStepM, leafCount, PlusCatalogue.capPorts]; omega
      have hb : blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
          (shiftB (Cat.rotOShift r.program o₅) (capBlock (Cat := Cat) (ws := r.program)
            (mgT Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB))
              (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂) A kd')) p =
          shiftL (Cat.rotOShift r.program o₅) (leafCount (mgT Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB))
              (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂) +
            leafCount (Cat.idPorts r.program A), k) := by
        simp only [blockLetter, capBlock, shiftB, shiftL, hkdef, occPos, hqn, Nat.zero_add]
      rw [hb]
      simp only [mergeBack, mgBack5, mgBack3, Function.comp]
      rw [closeOBack_lt o₆ _ (by simp only [shiftL, mgZ5]; omega), rotOBack_shift o₅ _ (by simp only; omega)]
      have c1 : ¬ (leafCount (mgT Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂) + leafCount (Cat.idPorts r.program A) <
          leafCount (mgT Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂)) := by omega
      have c2 : ¬ (leafCount (mgT Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂) + leafCount (Cat.idPorts r.program A) <
          leafCount (mgT Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂) + leafCount (Cat.idPorts r.program A)) := lt_irrefl _
      simp only [PlusCatalogue.closeOBack, PlusCatalogue.closeBack, PlusCatalogue.closePos, c1, c2, ↓reduceIte, hyl]
      exact getD_map_of ho.hTT _ hv
    have hz : ((κ, farSide, Record.itemLen Cat r p₁ - 1 - k), v) ∈ Record.mgPairsT Cat K r fB fD o₁ o₂ := by
      rw [mgPairsT_eq h.lB h.lD]; exact pair_at (length_mgSlotsT h.lB h.lD) hjs hv
    have hl := pair_linked (Cat := Cat) (K := K) h.fB_lt h.fD_lt h.lB h.lD (mem_mgPairsT_old hz)
    simp only at hl
    rw [hback]
    rcases hc with rfl | rfl
    · -- the near side: across the crossing
      have hk0 : k = occPos (Record.itemLen Cat r q) (off, rev) p := by
        rw [hkdef, hkd']; simp [capBend, farSide]
      rw [← hk0]
      exact cut_linked_sides hp₀ rfl hk (Relation.EqvGen.refl _) hl
    · -- the far side, at the same letter
      have hk1 : Record.itemLen Cat r p₁ - 1 - k = occPos (Record.itemLen Cat r q) (off, rev) p := by
        rw [hkdef, hkd']
        simp only [capBend, farSide, if_true]
        unfold occPos at hop ⊢; cases rev <;> simp at hop ⊢ <;> omega
      rw [← hk1]; exact hl
  · have h6 : (∃ t, o₆ = some t) ∧ κ = kR := by
      rcases hg with h3 | h6
      · exact absurd h3 hfirst
      · exact h6
    obtain ⟨⟨t, ht⟩, rfl⟩ := h6
    have hn3 : ∀ t', o₃ = some t' → κ ≠ kP := fun t' h' he => hfirst ⟨⟨t', h'⟩, he⟩
    have hpp : p₀ = pR := ho.hcu _ _ _ hp₀ (ho.hR t ht)
    subst hpp
    obtain ⟨p₁, X₁, X₂, hcr, hS₀, hA, hm⟩ := h.regions.second t ht
    have hp₁ : p₁ = p₀ := ho.hcu _ _ _ hcr hp₀
    subst hp₁
    obtain ⟨A, y, Bp⟩ := t
    subst ht
    simp only at hA hm
    have h2m : (Record.itemSlots Cat r [⟨κ, some false, p₁⟩, ⟨κ, some true, p₁⟩]).length =
        Record.itemLen Cat r p₁ + Record.itemLen Cat r p₁ := by simp [Record.itemSlots]
    have hyl : Cat.plen r.program y = Record.itemLen Cat r p₁ := by omega
    rw [Record.mgCap_second rfl hn3]
    set kd' := capBend (Record.itemLen Cat r p₁) (Record.itemLen Cat r q) c nearSide (off, rev) with hkd'
    set k := occPos (Record.itemLen Cat r q) kd' p with hkdef
    have hk : k < Record.itemLen Cat r p₁ := by
      rw [hkdef, hkd']
      rcases hc with rfl | rfl
      · simp only [capBend, nearSide, if_true]
        unfold occPos at hop ⊢; cases rev <;> simp at hop ⊢ <;> omega
      · simp only [capBend, nearSide, show (1 : ℕ) ≠ 0 by omega, if_false]; exact hop
    set j := Cat.pLen r.program A + (Record.itemLen Cat r p₁ - 1 - k) with hj
    have hjs : (Record.mgSlots5 Cat r fB fD o₁ o₂ o₅ o₃)[j]? = some (κ, nearSide, Record.itemLen Cat r p₁ - 1 - k) := by
      rw [hS₀, hj, hA]
      exact itemSlots_getElem?_of_split Cat r X₁ ⟨κ, some false, p₁⟩ _ (by simp only; omega)
    have hjl : j < (Record.mgTgt5 Cat K r fB fD o₁ o₂ o₅ o₃).length := by
      rw [← length_mgSlots5 h.lB h.lD]; exact (List.getElem?_eq_some_iff.mp hjs).1
    obtain ⟨v, hv⟩ : ∃ v, (Record.mgTgt5 Cat K r fB fD o₁ o₂ o₅ o₃)[j]? = some v := ⟨_, List.getElem?_eq_getElem hjl⟩
    have hback : mergeBack Cat r.program fB fD (Record.nodeTagged Cat K r (Record.faceContent r fB))
        (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃ (some (A, y, Bp))
        (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
          (capBlock (Cat := Cat) (ws := r.program) (mgZ5 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB))
              (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃) A kd') p) = v := by
      have hb : blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
          (capBlock (Cat := Cat) (ws := r.program) (mgZ5 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB))
              (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃) A kd') p =
          (leafCount (mgZ5 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB))
              (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃) +
            leafCount (Cat.idPorts r.program A), k) := by
        simp only [blockLetter, capBlock, hkdef, occPos, hqn, Nat.zero_add]
      rw [hb]
      simp only [mergeBack, Function.comp]
      have c1 : ¬ (leafCount (mgZ5 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃) + leafCount (Cat.idPorts r.program A) < leafCount (mgZ5 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃)) := by omega
      have c2 : ¬ (leafCount (mgZ5 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃) + leafCount (Cat.idPorts r.program A) <
          leafCount (mgZ5 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃) + leafCount (Cat.idPorts r.program A)) := lt_irrefl _
      simp only [PlusCatalogue.closeOBack, PlusCatalogue.closeBack, PlusCatalogue.closePos, c1, c2, ↓reduceIte, hyl]
      exact getD_map_of ho.hT5 _ hv
    have hz : ((κ, nearSide, Record.itemLen Cat r p₁ - 1 - k), v) ∈ Record.mgPairs5 Cat K r fB fD o₁ o₂ o₅ o₃ := by
      rw [mgPairs5_eq h.lB h.lD]; exact pair_at (length_mgSlots5 h.lB h.lD) hjs hv
    have hl := pair_linked (Cat := Cat) (K := K) h.fB_lt h.fD_lt h.lB h.lD (mem_mgPairs5_old hz)
    simp only at hl
    rw [hback]
    rcases hc with rfl | rfl
    · have hk1 : Record.itemLen Cat r p₁ - 1 - k = occPos (Record.itemLen Cat r q) (off, rev) p := by
        rw [hkdef, hkd']
        simp only [capBend, nearSide, if_true]
        unfold occPos at hop ⊢; cases rev <;> simp at hop ⊢ <;> omega
      rw [← hk1]; exact hl
    · have hk0 : k = occPos (Record.itemLen Cat r q) (off, rev) p := by
        rw [hkdef, hkd']; simp [capBend, nearSide]
      have := cut_linked_sides hp₀ rfl (show Record.itemLen Cat r p₁ - 1 - k < Record.itemLen Cat r p₁ by omega) hl
        (show Record.WLinked Cat K r (.side κ 1 (Record.itemLen Cat r p₁ - 1 - (Record.itemLen Cat r p₁ - 1 - k)))
          (.side κ 1 (occPos (Record.itemLen Cat r q) (off, rev) p)) by
          rw [show Record.itemLen Cat r p₁ - 1 - (Record.itemLen Cat r p₁ - 1 - k) = k by omega, hk0]
          exact Relation.EqvGen.refl _)
      exact Relation.EqvGen.symm _ _ this


section Back

variable {δ : WPos → ℕ × ℕ} {Rel : WPos → WPos → Prop} {G : ℕ → ℕ → ℕ → WPos}
  (hf : Record.FaceMerge Cat K r R fB fD mF φ (mgGone o₃ o₆ kP kR) (mergeBack Cat r.program fB fD (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃ o₆) δ Rel G)
include hf

/-- **The letters of an old occurrence moved forward go back to its letters.** -/
theorem fwdB_letter_back {q : ℕ} (hq : q < n₀) (hn : 0 < Record.itemLen Cat r q) {B₀ : WBlock}
    (hB₀ : Record.WBlockAt Cat K r q B₀) {p : ℕ} (hp : p < Record.itemLen Cat r q) :
    Record.WLinked Cat K r (Record.mergeBackW mF φ (mergeBack Cat r.program fB fD (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃ o₆) (Record.wLetter Cat R q ((Record.mergeFwdB R fB fD mF φ (mgGone o₃ o₆ kP kR) (mgInhB Cat r.program fB (Record.nodeTagged Cat K r (Record.faceContent r fB)) o₁ o₂ o₅) (Record.mgCap Cat r (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃ o₆ kP pP pR) q) B₀) p))
      (Record.wLetter Cat r q B₀ p) := by
  cases B₀ with
  | content fx X =>
    by_cases hBD : fx = fB ∨ fx = fD
    · rw [hf.fwdB_merged hBD]
      simp only [Record.wLetter, h.prog]
      rw [hf.back_mF]
      have hX : OccAt (Cat.plusProgram r.program) (if fx = fB then (Record.nodeTagged Cat K r (Record.faceContent r fB)) else (Record.nodeTagged Cat K r (Record.faceContent r fD))) (Cat.flatAddr r.program q) X := by
        rcases hBD with rfl | rfl
        · simpa using hB₀.2
        · simpa [Ne.symm h.fB_ne] using hB₀.2
      rw [mergeBack_inh h.fB_ne hBD hX p]
      exact Relation.EqvGen.refl _
    · rw [not_or] at hBD
      rw [hf.fwdB_other hBD.1 hBD.2]
      simp only [Record.wLetter, h.prog]
      rw [hf.back_other (hf.inv_ne hB₀.1 hBD.1 hBD.2), (hf.inv_spec hB₀.1 hBD.2).2]
      exact Relation.EqvGen.refl _
  | side κ c off rev =>
    by_cases hg : mgGone o₃ o₆ kP kR κ
    · rw [hf.fwdB_gone hg]
      simp only [Record.wLetter, h.prog]
      rw [hf.back_mF]
      exact Relation.EqvGen.symm _ _ (cap_letter_back h ho hq hn hg hB₀ hp)
    · rw [hf.fwdB_kept hg]
      simp only [Record.wLetter, hf.itemLen_eq]
      exact Relation.EqvGen.refl _

/-- **Every occurrence of a leaf of the program in the merged content lies on the run of an old occurrence.** -/
theorem occ_merge (hb : Record.FaceMergeBlocks Cat K r R fB fD mF φ (mgGone o₃ o₆ kP kR) n₀
      (mgInhB Cat r.program fB (Record.nodeTagged Cat K r (Record.faceContent r fB)) o₁ o₂ o₅) (Record.mgCap Cat r (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃ o₆ kP pP pR))
    (hc : Record.WRibbonsChain Cat K R) :
    ∀ q, (∃ c o, r.program.getD q .empty = .letter c o) → ∀ (p : ℕ) (u : ℕ × ℕ),
      OccLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K R (Record.faceContent R mF))
        (Cat.flatAddr r.program q) p u →
      ∃ y, Record.WOcc Cat K r q p y ∧ Record.WLinked Cat K r y ((mergeBack Cat r.program fB fD (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃ o₆) u) := by
  intro q ⟨c, o, hlet⟩ p u hu
  have hql : q < r.program.length := by
    by_contra hge
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hlet
    cases hlet
  obtain ⟨hp, B, hB, rfl⟩ := (occLetter_iff _ _ _ _ _).mp hu
  rw [Cat.word_flatAddr _ _ hql] at hp
  have hp' : p < Record.itemLen Cat r q := hp
  have hn : 0 < Record.itemLen Cat r q := by omega
  by_cases hq0 : q < n₀
  · obtain ⟨B₀, hB₀, hch⟩ := mergedBack_merge h ho φ hq0 hn hB
    have hqR : q < R.program.length := by rw [h.prog]; exact hql
    have hpR : p < Record.itemLen Cat R q := by rw [hf.itemLen_eq]; exact hp'
    have l1 := link_of_wChain Cat K hqR hpR hch
    have l2 := hf.linked_back l1
    have e : Record.mergeBackW mF φ (mergeBack Cat r.program fB fD (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃ o₆) (Record.wLetter Cat R q (.content mF B) p) =
        (mergeBack Cat r.program fB fD (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃ o₆) (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) B p) := by
      simp only [Record.wLetter, h.prog]; exact hf.back_mF _
    rw [e] at l2
    refine ⟨_, wOcc_of_wBlockAt Cat K hql hB₀ hp', ?_⟩
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (fwdB_letter_back h ho hf hq0 hn hB₀ hp'))
      (Relation.EqvGen.symm _ _ l2)
  · exfalso
    have hQR : 0 < Cat.qLen R.program (Cat.flatAddr R.program q) := by
      rw [h.prog]; have := (itemLen_eq_qLen (Cat := Cat) hql); exact lt_of_lt_of_eq hn this
    obtain ⟨a, ha⟩ := ho.newAbs q (by omega) (by rw [h.prog]; exact hql) hQR B hB
    rw [h.prog] at ha
    rw [List.getD_eq_getElem?_getD, ha] at hlet
    cases hlet

end Back


/-- **Two faces merged into one by the merged content keep the runs of the diagram.** -/
theorem plusRunInvW_merged {δ : WPos → ℕ × ℕ} {Rel : WPos → WPos → Prop} {G : ℕ → ℕ → ℕ → WPos}
    (hf : Record.FaceMerge Cat K r R fB fD mF φ (mgGone o₃ o₆ kP kR) (mergeBack Cat r.program fB fD (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃ o₆) δ Rel G)
    (hnew : ∀ q, n₀ ≤ q → q < R.program.length → ¬ Record.SharedLeaf K R q → (∃ p x, Record.WOcc Cat K R q p x) →
      ∀ B B', Record.WBlockAt Cat K R q B → Record.WBlockAt Cat K R q B' → Record.WChainLinked Cat K R q B B')
    (hr : PlusRunInvW Cat K r) : PlusRunInvW Cat K R := by
  have hb := faceMergeBlocks_of (φ := φ) h ho hnew
  have hc := hf.chains hb hr
  exact hf.plusRunInvW hr hc (occ_merge h ho hf hb hc)

end SymPlGH.Paper.Section14Record
