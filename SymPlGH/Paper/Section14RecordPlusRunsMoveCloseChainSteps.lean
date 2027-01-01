module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCloseChainMaps
public import SymPlGH.Paper.Section14RecordPlusRunsChainOcc

/-!
# The steps of the chains after the closing against the crossing `K₀` (proof of Lemma 14.8)

A step of a chain of the old diagram goes to a chain of the new one through `closeFB`: a step inside a content or
away from the face `f₀` stays; a step between the old content of `f₀` and an item of its reading before or after the
crossing `K₀` goes through the identity of the closing at the same places (a band, then the step to the item); a step
between the old content and a side of `K₀` becomes a band at the pairing; and the step across `K₀` joins two
occurrences of the pairing at the same letters, which are the same occurrence.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem mem_slotsOf' {r : Record} {l : List RItem} {s : ℕ × ℕ × ℕ} (h : s ∈ slotsOf Cat r l) :
    ∃ it ∈ l, it.key = s.1 ∧ it.sideCode = s.2.1 := by
  unfold slotsOf at h
  obtain ⟨it, hit, hs⟩ := List.mem_flatMap.mp h
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hs
  exact ⟨it, hit, rfl, rfl⟩

theorem side_of_sideCode {a b : RItem} (h : a.sideCode = b.sideCode) : a.side = b.side := by
  obtain ⟨ka, sa, na⟩ := a
  obtain ⟨kb, sb, nb⟩ := b
  unfold RItem.sideCode at h
  simp only at h ⊢
  rcases sa with _ | ⟨_ | _⟩ <;> rcases sb with _ | ⟨_ | _⟩ <;> simp_all [nearSide, farSide, readSide]

section Closing

variable (Cat) (ws : WordProgram) (x' : CExpr P.R.signature) (A' M : List (ℕ × Bool)) (pk : ℕ) (y : ℕ × Bool)
  (B' : List (ℕ × Bool))

/-- **Before the pairing the target of the closing is its source.** -/
theorem tgt_close_A {j : ℕ} (hj : j < Cat.pLen ws (A' ++ [(pk, false)])) :
    (tgtL (Cat.plusProgram ws) (.comp (shX Cat ws x' A' M B' pk) (shQ Cat ws A' B' pk y)) 0)[j]? =
      (srcLs (Cat.plusProgram ws) (shQ Cat ws A' B' pk y) (leafCount (shX Cat ws x' A' M B' pk)))[j]? := by
  rw [tgtL_close, srcLs_capStepM, List.append_assoc,
    List.getElem?_append_left (by rw [length_tgtL_idPorts'']; exact hj),
    List.getElem?_append_left (by rw [length_tgtL_idPorts'']; exact hj)]

/-- **After the pairing the target of the closing is its source past the pairing.** -/
theorem tgt_close_B (t : ℕ) :
    (tgtL (Cat.plusProgram ws) (.comp (shX Cat ws x' A' M B' pk) (shQ Cat ws A' B' pk y)) 0)[
        Cat.pLen ws (A' ++ [(pk, false)]) + t]? =
      (srcLs (Cat.plusProgram ws) (shQ Cat ws A' B' pk y) (leafCount (shX Cat ws x' A' M B' pk)))[
        Cat.pLen ws (A' ++ [(pk, false)]) + 2 * Cat.plen ws y + t]? := by
  rw [tgtL_close, srcLs_capStepM, List.getElem?_append_right (by rw [length_tgtL_idPorts'']; omega),
    List.getElem?_append_right (by simp [length_tgtL_idPorts'', lts]; omega)]
  simp [length_tgtL_idPorts'', lts]
  congr 1; omega

/-- **The near half of the source of the pairing.** -/
theorem src_close_near {k : ℕ} (hk : k < Cat.plen ws y) :
    (srcLs (Cat.plusProgram ws) (shQ Cat ws A' B' pk y) (leafCount (shX Cat ws x' A' M B' pk)))[
        Cat.pLen ws (A' ++ [(pk, false)]) + k]? =
      some (leafCount (shX Cat ws x' A' M B' pk) + (A' ++ [(pk, false)]).length, Cat.plen ws y - 1 - k) := by
  rw [srcLs_capStepM, List.append_assoc, List.getElem?_append_right (by rw [length_tgtL_idPorts'']; omega),
    length_tgtL_idPorts'', List.getElem?_append_left (by simp [lts]; omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simp [lts]; omega), leafCount_idPorts Cat ws _ (by simp)]
  simp [lts, hk]

/-- **The far half of the source of the pairing.** -/
theorem src_close_far {k : ℕ} (hk : k < Cat.plen ws y) :
    (srcLs (Cat.plusProgram ws) (shQ Cat ws A' B' pk y) (leafCount (shX Cat ws x' A' M B' pk)))[
        Cat.pLen ws (A' ++ [(pk, false)]) + Cat.plen ws y + k]? =
      some (leafCount (shX Cat ws x' A' M B' pk) + (A' ++ [(pk, false)]).length, k) := by
  rw [srcLs_capStepM, List.append_assoc, List.getElem?_append_right (by rw [length_tgtL_idPorts'']; omega),
    length_tgtL_idPorts'', List.getElem?_append_left (by simp [lts]; omega),
    List.getElem?_append_right (by simp [lts]; omega), leafCount_idPorts Cat ws _ (by simp)]
  simp only [lts, List.getElem?_map, List.length_map, List.length_range, List.length_reverse]
  rw [show Cat.pLen ws (A' ++ [(pk, false)]) + Cat.plen ws y + k - Cat.pLen ws (A' ++ [(pk, false)]) -
    Cat.plen ws y = k by omega, List.getElem?_range hk]
  rfl

end Closing

namespace Record.CloseHyp

variable {r₀ r₁ : Record} {K₀ y top c₀ f₀ : ℕ} {I₁ I₂ : List RItem}
  (H : Record.CloseHyp Cat K r₀ r₁ K₀ y top c₀) (C : Record.CloseAt r₀ K₀ y top c₀ f₀ I₁ I₂)
include H C

/-- **The items of the reading of `f₀` after the closing have distinct keys and sides.** -/
theorem keyed_f₀ (hRI : RunInv K H.r') : ((I₁ ++ I₂).map fun i => (i.key, i.side)).Nodup := by
  have hk := hRI.keyed.1
  have hf : f₀ < H.r'.faces.length := by rw [H.facesLenC]; exact C.ok
  unfold Record.allItems at hk
  rw [List.map_flatMap] at hk
  have h2 := (List.nodup_flatMap.mp hk).1 _ (List.getElem_mem hf)
  have hperm : List.Perm (Record.faceReading H.r'.faces[f₀]) H.r'.faces[f₀].2.1.flatten := (List.reverse_perm _).flatten
  rw [← H.reading_f₀ C, List.getD_eq_getElem _ _ hf]
  exact (hperm.map _).nodup_iff.mpr h2

/-- **The letters of the reading of `f₀` before the closing**, by region. -/
theorem slot₀_cases {j : ℕ} {s : ℕ × ℕ × ℕ} (h : (Record.readingSlots Cat r₀ f₀)[j]? = some s) :
    (j < (slotsOf Cat r₀ I₁).length ∧ (slotsOf Cat r₀ I₁)[j]? = some s) ∨
    ((slotsOf Cat r₀ I₁).length ≤ j ∧ j < (slotsOf Cat r₀ I₁).length + Record.itemLen Cat r₀ y ∧
      s = (K₀, 0, j - (slotsOf Cat r₀ I₁).length)) ∨
    ((slotsOf Cat r₀ I₁).length + Record.itemLen Cat r₀ y ≤ j ∧
      j < (slotsOf Cat r₀ I₁).length + 2 * Record.itemLen Cat r₀ y ∧
      s = (K₀, 1, j - (slotsOf Cat r₀ I₁).length - Record.itemLen Cat r₀ y)) ∨
    ((slotsOf Cat r₀ I₁).length + 2 * Record.itemLen Cat r₀ y ≤ j ∧
      (slotsOf Cat r₀ I₂)[j - ((slotsOf Cat r₀ I₁).length + 2 * Record.itemLen Cat r₀ y)]? = some s) := by
  rw [H.slots₀ C, List.append_assoc, List.append_assoc] at h
  by_cases h1 : j < (slotsOf Cat r₀ I₁).length
  · exact Or.inl ⟨h1, by rwa [List.getElem?_append_left h1] at h⟩
  rw [List.getElem?_append_right (by omega)] at h
  by_cases h2 : j - (slotsOf Cat r₀ I₁).length < Record.itemLen Cat r₀ y
  · rw [List.getElem?_append_left (by simpa using h2)] at h
    simp only [List.getElem?_map, List.getElem?_range h2, Option.map_some, Option.some.injEq] at h
    exact Or.inr (Or.inl ⟨by omega, by omega, h.symm⟩)
  rw [List.getElem?_append_right (by simp; omega)] at h
  simp only [List.length_map, List.length_range] at h
  by_cases h3 : j - (slotsOf Cat r₀ I₁).length - Record.itemLen Cat r₀ y < Record.itemLen Cat r₀ y
  · rw [List.getElem?_append_left (by simpa using h3)] at h
    simp only [List.getElem?_map, List.getElem?_range h3, Option.map_some, Option.some.injEq] at h
    exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, h.symm⟩))
  rw [List.getElem?_append_right (by simp; omega)] at h
  simp only [List.length_map, List.length_range] at h
  refine Or.inr (Or.inr (Or.inr ⟨by omega, ?_⟩))
  rw [← h]; congr 1; omega

/-- **The letters of one item read in `f₀` lie on one side of the crossing `K₀`.** -/
theorem slot_region (hRI : RunInv K H.r') {j j' κ c k k' : ℕ} (hκ : κ ≠ K₀)
    (h : (Record.readingSlots Cat r₀ f₀)[j]? = some (κ, c, k))
    (h' : (Record.readingSlots Cat r₀ f₀)[j']? = some (κ, c, k')) :
    (j < (slotsOf Cat r₀ I₁).length ↔ j' < (slotsOf Cat r₀ I₁).length) := by
  have hdis := List.disjoint_of_nodup_append (by rw [← List.map_append]; exact H.keyed_f₀ C hRI)
  have key : ∀ {k k'}, (κ, c, k) ∈ slotsOf Cat r₀ I₁ → (κ, c, k') ∈ slotsOf Cat r₀ I₂ → False := by
    intro k k' h1 h2
    obtain ⟨a, ha, ha1, ha2⟩ := mem_slotsOf' h1
    obtain ⟨b, hb, hb1, hb2⟩ := mem_slotsOf' h2
    have hs := side_of_sideCode (a := a) (b := b) (by rw [ha2, hb2])
    refine hdis (List.mem_map.mpr ⟨a, ha, rfl⟩) (List.mem_map.mpr ⟨b, hb, ?_⟩)
    simp only at ha1 hb1; rw [ha1, hb1, hs]
  rcases H.slot₀_cases C h with ⟨h1, e1⟩ | ⟨-, -, e1⟩ | ⟨-, -, e1⟩ | ⟨h1, e1⟩ <;>
    rcases H.slot₀_cases C h' with ⟨h2, e2⟩ | ⟨-, -, e2⟩ | ⟨-, -, e2⟩ | ⟨h2, e2⟩
  all_goals first
    | (simp only [Prod.mk.injEq] at e1; exact absurd e1.1 hκ)
    | (simp only [Prod.mk.injEq] at e2; exact absurd e2.1 hκ)
    | skip
  · exact iff_of_true h1 h2
  · exact (key (List.mem_of_getElem? e1) (List.mem_of_getElem? e2)).elim
  · exact (key (List.mem_of_getElem? e2) (List.mem_of_getElem? e1)).elim
  · exact iff_of_false (by omega) (by omega)

theorem slot_near {j k : ℕ} (h : (Record.readingSlots Cat r₀ f₀)[j]? = some (K₀, 0, k)) :
    j = (slotsOf Cat r₀ I₁).length + k ∧ k < Record.itemLen Cat r₀ y := by
  have f1 : ∀ it ∈ I₁, stubTest K₀ it = false := fun it hit => C.fresh it (List.mem_append_left _ hit)
  have f2 : ∀ it ∈ I₂, stubTest K₀ it = false := fun it hit => C.fresh it (List.mem_append_right _ hit)
  rcases H.slot₀_cases C h with ⟨-, e⟩ | ⟨h1, h2, e⟩ | ⟨-, -, e⟩ | ⟨-, e⟩
  · have := slot_fresh f1 (List.mem_of_getElem? e) rfl; simp at this
  · simp only [Prod.mk.injEq] at e; omega
  · simp at e
  · have := slot_fresh f2 (List.mem_of_getElem? e) rfl; simp at this

theorem slot_far {j k : ℕ} (h : (Record.readingSlots Cat r₀ f₀)[j]? = some (K₀, 1, k)) :
    j = (slotsOf Cat r₀ I₁).length + Record.itemLen Cat r₀ y + k ∧ k < Record.itemLen Cat r₀ y := by
  have f1 : ∀ it ∈ I₁, stubTest K₀ it = false := fun it hit => C.fresh it (List.mem_append_left _ hit)
  have f2 : ∀ it ∈ I₂, stubTest K₀ it = false := fun it hit => C.fresh it (List.mem_append_right _ hit)
  rcases H.slot₀_cases C h with ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨h1, h2, e⟩ | ⟨-, e⟩
  · have := slot_fresh f1 (List.mem_of_getElem? e) rfl; simp at this
  · simp at e
  · simp only [Prod.mk.injEq] at e; omega
  · have := slot_fresh f2 (List.mem_of_getElem? e) rfl; simp at this

end Record.CloseHyp

namespace Record.CloseHyp

variable {r₀ r₁ : Record} {K₀ y top c₀ f₀ : ℕ} {I₁ I₂ : List RItem}
  (H : Record.CloseHyp Cat K r₀ r₁ K₀ y top c₀) (C : Record.CloseAt r₀ K₀ y top c₀ f₀ I₁ I₂)
  {T : List Item} {cc ee : List Item × List Item} (U : Record.CloseCut K r₁ y top c₀ T cc ee)
  (hsome : ∃ x, (Cat.plusFrom r₁.program (Cat.legTag r₁.program) K (r₁.exprLegs K) 0 [] r₁.exprs).getD top none = some x)
  (hRI : RunInv K H.r') {x' : CExpr P.R.signature} {A' M : List (ℕ × Bool)} {pk : ℕ}
  (hX : H.Xr = shX Cat H.r'.program x' A' M (H.pB ee) pk) (hA : H.pA cc = A' ++ [(pk, false)])
  (hM : Cat.pLen H.r'.program M + Cat.plen H.r'.program (pk, false) = 2 * Cat.plen H.r'.program H.pY)
  (hF : Cat.FlatCat) {q : ℕ} (hq : q < r₀.program.length)
include H C U hsome hRI hX hA hM hF hq

/-- **A step inside a content** stays a step. -/
theorem step_cc {f f' : ℕ} {D D' : OccBlock} (hB : Record.WBlockAt Cat K r₀ q (.content f D))
    (hB' : Record.WBlockAt Cat K r₀ q (.content f' D')) (h : Record.WStep Cat K r₀ q (.content f D) (.content f' D')) :
    Record.WChainLinked Cat K H.r' q (H.fB f₀ ee x' A' M pk q (.content f D))
      (H.fB f₀ ee x' A' M pk q (.content f' D')) := by
  obtain ⟨rfl, hs⟩ := h
  have hf : f < r₀.faces.length := hB.1
  refine Relation.EqvGen.rel _ _ ⟨H.fb_block C U hsome hRI hX hA hM hF hq hB,
    H.fb_block C U hsome hRI hX hA hM hF hq hB', rfl, ?_⟩
  by_cases hf0 : f = f₀
  · subst hf0
    rw [H.tagS C U hsome hRI hX hA hM]
    apply chainStep_comp_left
    rw [← hX, H.flat_ren hq]
    rw [H.tag₀ C] at hs
    exact (chainStep_progRename H.ren₀ _ _ _ _).mpr hs
  · rw [H.tagged_old C hf hf0, H.flat_ren hq]
    exact (chainStep_progRename H.ren₀ _ _ _ _).mpr hs

theorem wLetter_content' (f : ℕ) (D : OccBlock) (p : ℕ) :
    Record.wLetter Cat H.r' q (.content f D) p = Record.wLetter Cat r₀ q (.content f D) p := by
  simp only [Record.wLetter, H.blockLetter_ren hq]

theorem wLetter_side' (κ c off : ℕ) (rev : Bool) (p : ℕ) :
    Record.wLetter Cat H.r' q (.side κ c off rev) p = Record.wLetter Cat r₀ q (.side κ c off rev) p := by
  simp only [Record.wLetter, H.itemLen_eq hq]

/-- **A step between a content away from `f₀` and a side** stays a step. -/
theorem step_cs_old {f κ c off : ℕ} {rev : Bool} {D : OccBlock} (hL : 0 < Record.itemLen Cat r₀ q)
    (hB : Record.WBlockAt Cat K r₀ q (.content f D)) (hB' : Record.WBlockAt Cat K r₀ q (.side κ c off rev))
    (hne : f ≠ f₀) (h : Record.WStep Cat K r₀ q (.content f D) (.side κ c off rev)) :
    Record.WChainLinked Cat K H.r' q (H.fB f₀ ee x' A' M pk q (.content f D))
      (H.fB f₀ ee x' A' M pk q (.side κ c off rev)) := by
  have hf : f < r₀.faces.length := hB.1
  have hκ : κ ≠ K₀ := by
    rintro rfl
    obtain ⟨-, j, b, -, hs⟩ := h 0 hL
    rw [readingSlots_eq] at hs
    have hm := List.mem_of_getElem? hs
    have := slot_fresh (fun it hit => C.other f hne it (by unfold Record.faceReading at hit; simpa [List.mem_flatten] using hit))
      hm rfl
    simp only at this
    rcases hB'.1 with ⟨p'', -, hc⟩ | ⟨p'', d, hp, -⟩
    · omega
    · exact H.stub.noRead p'' d hp
  have e : H.fB f₀ ee x' A' M pk q (.side κ c off rev) = .side κ c off rev := by
    simp [fB, closeFB, hκ]
  rw [e]
  refine Relation.EqvGen.rel _ _ ⟨H.fb_block C U hsome hRI hX hA hM hF hq hB,
    by rw [← e]; exact H.fb_block C U hsome hRI hX hA hM hF hq hB', fun p hp => ?_⟩
  rw [H.itemLen_eq hq] at hp
  rw [H.wLetter_content' C U hsome hRI hX hA hM hF hq, H.wLetter_side' C U hsome hRI hX hA hM hF hq]
  obtain ⟨-, j, b, ht, hs⟩ := h p hp
  refine ⟨by rw [H.facesLenC]; exact hf, j, b, ?_, ?_⟩
  · rw [H.tagged_old C hf hne, runTgt_progRename H.ren₀]; exact ht
  · rw [H.slots_old C hf hne]; exact hs

theorem pLA : Cat.pLen H.r'.program (A' ++ [(pk, false)]) = (slotsOf Cat r₀ I₁).length := by
  rw [← hA]; exact H.pLen_pA C U hRI

theorem tgt_old {j : ℕ} {u : ℕ × ℕ} {b : Bool}
    (h : (runTgt (Cat.plusProgram r₀.program) (Record.nodeTagged Cat K r₀ (Record.faceContent r₀ f₀)) 0)[j]? =
      some (u, b)) :
    (tgtL (Cat.plusProgram H.r'.program) (shX Cat H.r'.program x' A' M (H.pB ee) pk) 0)[j]? = some u := by
  rw [H.tag₀ C, ← H.runTgt_Xr] at h
  unfold tgtL; rw [← hX, List.getElem?_map, h]; rfl

/-- **A step between the old content of `f₀` and a side of `K₀`** becomes a band at the pairing. -/
theorem step_cs_pair {c off : ℕ} {rev : Bool} {D : OccBlock}
    (hB : Record.WBlockAt Cat K r₀ q (.content f₀ D)) (hB' : Record.WBlockAt Cat K r₀ q (.side K₀ c off rev))
    (h : Record.WStep Cat K r₀ q (.content f₀ D) (.side K₀ c off rev)) :
    Record.WChainLinked Cat K H.r' q (H.fB f₀ ee x' A' M pk q (.content f₀ D))
      (H.fB f₀ ee x' A' M pk q (.side K₀ c off rev)) := by
  have hy₀ : y < r₀.program.length := by rw [← H.len0]; exact H.hy
  obtain ⟨hcr, p', hp', hkd⟩ := hB'
  have hc : c < 2 := by
    rcases hcr with ⟨p'', -, hc⟩ | ⟨p'', d, h, -⟩
    · exact hc
    · exact absurd h (H.stub.noRead p'' d)
  have hp'y : p' = y := by
    rcases hp' with h | ⟨d, h⟩
    · exact H.stub.crossUniq p' h
    · exact absurd h (H.stub.noRead p' d)
  rw [hp'y] at hkd
  have hle := portOccs_le_length _ _ _ _ hkd
  rw [portWordAt_length] at hle
  simp only at hle
  rw [← H.itemLen_word hq, ← H.itemLen_word hy₀] at hle
  have hpl := H.pLA C U hsome hRI hX hA hM hF hq
  have hm := H.plen_pY
  have hb1 := H.fb_block C U hsome hRI hX hA hM hF hq hB
  have hb2 := H.fb_block C U hsome hRI hX hA hM hF hq (q := q) (B := .side K₀ c off rev)
    ⟨hcr, p', hp', by rw [hp'y]; exact hkd⟩
  obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
  · simp only [fB, closeFB, and_self, ite_true] at hb1 hb2 ⊢
    refine Relation.EqvGen.rel _ _ ⟨hb1, hb2, rfl, ?_⟩
    rw [H.tagS C U hsome hRI hX hA hM]
    refine chainStep_band _ fun p hp => ?_
    rw [H.lenW hq] at hp
    obtain ⟨-, j, b, ht, hs⟩ := h p hp
    obtain ⟨hj, hk⟩ := H.slot_near C hs
    refine ⟨j, by rw [H.blockLetter_ren hq]; exact H.tgt_old C U hsome hRI hX hA hM hF hq ht, ?_⟩
    rw [hj, ← hpl, src_close_near Cat _ x' A' M pk H.pY _ (by rw [hm]; exact hk)]
    simp only [blockLetter, H.lenW hq, hm, Option.some.injEq, Prod.mk.injEq, true_and]
    cases rev <;> simp <;> omega
  · simp only [fB, closeFB, and_false, ite_false, and_self, ite_true] at hb1 hb2 ⊢
    refine Relation.EqvGen.rel _ _ ⟨hb1, hb2, rfl, ?_⟩
    rw [H.tagS C U hsome hRI hX hA hM]
    refine chainStep_band _ fun p hp => ?_
    rw [H.lenW hq] at hp
    obtain ⟨-, j, b, ht, hs⟩ := h p hp
    obtain ⟨hj, hk⟩ := H.slot_far C hs
    refine ⟨j, by rw [H.blockLetter_ren hq]; exact H.tgt_old C U hsome hRI hX hA hM hF hq ht, ?_⟩
    rw [hj, ← hpl, ← hm, src_close_far Cat _ x' A' M pk H.pY _ (by rw [hm]; exact hk)]
    simp only [blockLetter, H.lenW hq, Option.some.injEq, Prod.mk.injEq, true_and]
    cases rev <;> simp <;> omega

/-- **A step between the old content of `f₀` and an item of its reading** goes through the identity of the closing
at the same places: a band, then the step to the item. -/
theorem step_cs_item {κ c off : ℕ} {rev : Bool} {D : OccBlock} (hL : 0 < Record.itemLen Cat r₀ q)
    (hB : Record.WBlockAt Cat K r₀ q (.content f₀ D)) (hB' : Record.WBlockAt Cat K r₀ q (.side κ c off rev))
    (hκ : κ ≠ K₀) (h : Record.WStep Cat K r₀ q (.content f₀ D) (.side κ c off rev)) :
    Record.WChainLinked Cat K H.r' q (H.fB f₀ ee x' A' M pk q (.content f₀ D))
      (H.fB f₀ ee x' A' M pk q (.side κ c off rev)) := by
  set ws := H.r'.program with hws
  have hpl := H.pLA C U hsome hRI hX hA hM hF hq
  have hm := H.plen_pY
  have hf₀ : f₀ < H.r'.faces.length := by rw [H.facesLenC]; exact C.ok
  have hb1 := H.fb_block C U hsome hRI hX hA hM hF hq hB
  have hb2 := H.fb_block C U hsome hRI hX hA hM hF hq hB'
  simp only [fB, closeFB, hκ, false_and, ite_false] at hb1 hb2 ⊢
  have hD : OccAt (Cat.plusProgram ws) (shX Cat ws x' A' M (H.pB ee) pk) (Cat.flatAddr ws q) D := by
    have := hB.2; rw [H.tag₀ C, ← H.occAt_Xr hq, hX] at this; exact this
  have hQ : 0 < ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length := by rw [H.lenW hq]; exact hL
  -- the places of the letters
  have hj : ∀ p < ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length, ∃ (j : ℕ) (b : Bool),
      (runTgt (Cat.plusProgram r₀.program) (Record.nodeTagged Cat K r₀ (Record.faceContent r₀ f₀)) 0)[j]? =
        some (blockLetter (Cat.plusProgram r₀.program) (Cat.flatAddr r₀.program q) D p, b) ∧
      (Record.readingSlots Cat r₀ f₀)[j]? =
        some (κ, c, if rev then off + Record.itemLen Cat r₀ q - 1 - p else off + p) := by
    intro p hp
    rw [H.lenW hq] at hp
    obtain ⟨-, j, b, ht, hs⟩ := h p hp
    exact ⟨j, b, ht, hs⟩
  let ks : ℕ → ℕ := fun p => if hp : p < ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length then
    (hj p hp).choose else 0
  have hks : ∀ p (hp : p < ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length), ∃ b,
      (runTgt (Cat.plusProgram r₀.program) (Record.nodeTagged Cat K r₀ (Record.faceContent r₀ f₀)) 0)[ks p]? =
        some (blockLetter (Cat.plusProgram r₀.program) (Cat.flatAddr r₀.program q) D p, b) ∧
      (Record.readingSlots Cat r₀ f₀)[ks p]? =
        some (κ, c, if rev then off + Record.itemLen Cat r₀ q - 1 - p else off + p) := by
    intro p hp
    simp only [ks, dif_pos hp]
    exact (hj p hp).choose_spec
  have htX : ∀ p (hp : p < ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length),
      (tgtL (Cat.plusProgram ws) (shX Cat ws x' A' M (H.pB ee) pk) 0)[ks p]? =
        some (blockLetter (Cat.plusProgram ws) (Cat.flatAddr ws q) D p) := by
    intro p hp
    obtain ⟨b, ht, -⟩ := hks p hp
    rw [H.blockLetter_ren hq]; exact H.tgt_old C U hsome hRI hX hA hM hF hq ht
  obtain ⟨b₀, -, hs₀⟩ := hks 0 hQ
  have hreg : ∀ p (hp : p < ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length),
      (ks p < (slotsOf Cat r₀ I₁).length ↔ ks 0 < (slotsOf Cat r₀ I₁).length) := by
    intro p hp
    obtain ⟨b, -, hs⟩ := hks p hp
    exact H.slot_region C hRI hκ hs hs₀
  have hlen := H.length_tgt ⟨x', A', M, pk, hX, hA, hM⟩
  rw [hX, hA] at hlen
  rw [← hws] at hlen hm hpl
  by_cases hA0 : ks 0 < (slotsOf Cat r₀ I₁).length
  · -- before the pairing
    obtain ⟨E, hE, hEs⟩ := block_XA Cat ws x' A' M pk H.pY hD ks hQ fun p hp =>
      ⟨by rw [hpl]; exact (hreg p hp).mpr hA0, htX p hp⟩
    have hbE : Record.WBlockAt Cat K H.r' q (.content f₀ E) := ⟨hf₀, by rw [H.tagS C U hsome hRI hX hA hM]; exact hE⟩
    refine Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨hb1, hbE, rfl, ?_⟩)
      (Relation.EqvGen.rel _ _ ⟨hbE, hb2, fun p hp => ?_⟩)
    · rw [H.tagS C U hsome hRI hX hA hM]
      exact chainStep_band _ fun p hp => ⟨ks p, htX p hp, hEs p hp⟩
    · rw [H.itemLen_eq hq] at hp
      have hp' : p < ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length := by rw [H.lenW hq]; exact hp
      have hkA : ks p < (slotsOf Cat r₀ I₁).length := (hreg p hp').mpr hA0
      obtain ⟨-, -, hs⟩ := hks p hp'
      rw [H.wLetter_side' C U hsome hRI hX hA hM hF hq]
      have ht : (tgtL (Cat.plusProgram ws) (.comp (shX Cat ws x' A' M (H.pB ee) pk)
          (shQ Cat ws A' (H.pB ee) pk H.pY)) 0)[ks p]? = some (blockLetter (Cat.plusProgram ws) (Cat.flatAddr ws q) E p) := by
        rw [tgt_close_A Cat ws x' A' M pk H.pY _ (by rw [hpl]; exact hkA)]; exact hEs p hp'
      obtain ⟨β, hβ⟩ := tgt_some ht
      refine ⟨hf₀, ks p, β, by rw [H.tagS C U hsome hRI hX hA hM]; exact hβ, ?_⟩
      rw [H.slots' C, List.getElem?_append_left hkA]
      rw [H.slots₀ C, List.append_assoc, List.append_assoc, List.getElem?_append_left hkA] at hs
      exact hs
  · -- after the pairing
    have hB2 : ∀ p (hp : p < ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length),
        (slotsOf Cat r₀ I₁).length + 2 * Record.itemLen Cat r₀ y ≤ ks p ∧
        (slotsOf Cat r₀ I₂)[ks p - ((slotsOf Cat r₀ I₁).length + 2 * Record.itemLen Cat r₀ y)]? =
          some (κ, c, if rev then off + Record.itemLen Cat r₀ q - 1 - p else off + p) := by
      intro p hp
      obtain ⟨b, -, hs⟩ := hks p hp
      have hnA : ¬ ks p < (slotsOf Cat r₀ I₁).length := fun h' => hA0 ((hreg p hp).mp h')
      rcases H.slot₀_cases C hs with ⟨h1, -⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨h1, e⟩
      · exact absurd h1 hnA
      · simp only [Prod.mk.injEq] at e; exact absurd e.1 hκ
      · simp only [Prod.mk.injEq] at e; exact absurd e.1 hκ
      · exact ⟨h1, e⟩
    obtain ⟨E, hE, hEs⟩ := block_XB Cat ws x' A' M pk H.pY hM hD ks hQ fun p hp => by
      refine ⟨by rw [hpl, hm]; exact (hB2 p hp).1, ?_, htX p hp⟩
      have := htX p hp
      have hlt : ks p < (tgtL (Cat.plusProgram ws) (shX Cat ws x' A' M (H.pB ee) pk) 0).length := by
        by_contra hc; rw [List.getElem?_eq_none (by omega)] at this; cases this
      omega
    have hbE : Record.WBlockAt Cat K H.r' q (.content f₀ E) := ⟨hf₀, by rw [H.tagS C U hsome hRI hX hA hM]; exact hE⟩
    refine Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨hb1, hbE, rfl, ?_⟩)
      (Relation.EqvGen.rel _ _ ⟨hbE, hb2, fun p hp => ?_⟩)
    · rw [H.tagS C U hsome hRI hX hA hM]
      exact chainStep_band _ fun p hp => ⟨ks p, htX p hp, hEs p hp⟩
    · rw [H.itemLen_eq hq] at hp
      have hp' : p < ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length := by rw [H.lenW hq]; exact hp
      obtain ⟨h1, hs⟩ := hB2 p hp'
      rw [H.wLetter_side' C U hsome hRI hX hA hM hF hq]
      set t := ks p - ((slotsOf Cat r₀ I₁).length + 2 * Record.itemLen Cat r₀ y) with ht_def
      have ht : (tgtL (Cat.plusProgram ws) (.comp (shX Cat ws x' A' M (H.pB ee) pk)
          (shQ Cat ws A' (H.pB ee) pk H.pY)) 0)[Cat.pLen ws (A' ++ [(pk, false)]) + t]? =
          some (blockLetter (Cat.plusProgram ws) (Cat.flatAddr ws q) E p) := by
        rw [tgt_close_B Cat ws x' A' M pk H.pY _ t, ← hEs p hp']
        congr 1; rw [hpl, hm]; omega
      obtain ⟨β, hβ⟩ := tgt_some ht
      refine ⟨hf₀, _, β, by rw [H.tagS C U hsome hRI hX hA hM]; exact hβ, ?_⟩
      rw [H.slots' C, hpl, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      exact hs

/-- **A step between two sides** stays a step away from `K₀`; across `K₀` it joins two occurrences of the pairing at
the same letters, which are the same occurrence. -/
theorem step_ss {κ c off κ' c' off' : ℕ} {rev rev' : Bool} (hL : 0 < Record.itemLen Cat r₀ q)
    (hB : Record.WBlockAt Cat K r₀ q (.side κ c off rev)) (hB' : Record.WBlockAt Cat K r₀ q (.side κ' c' off' rev'))
    (h : Record.WStep Cat K r₀ q (.side κ c off rev) (.side κ' c' off' rev')) :
    Record.WChainLinked Cat K H.r' q (H.fB f₀ ee x' A' M pk q (.side κ c off rev))
      (H.fB f₀ ee x' A' M pk q (.side κ' c' off' rev')) := by
  have hb1 := H.fb_block C U hsome hRI hX hA hM hF hq hB
  have hb2 := H.fb_block C U hsome hRI hX hA hM hF hq hB'
  obtain ⟨hκκ, -⟩ := h 0 hL
  subst hκκ
  by_cases hκ : κ = K₀
  · rw [hκ] at hB hB' h hb1 hb2 ⊢
    obtain ⟨-, h0⟩ := h 0 hL
    rcases h0 with ⟨p'', hp'', hc0, hc1, hk, hk'⟩ | ⟨p'', d, hp'', -⟩
    swap
    · exact absurd hp'' (H.stub.noRead p'' d)
    have hpy := H.stub.crossUniq p'' hp''
    subst hpy hc0 hc1
    simp only [fB, closeFB, and_self, ite_true, and_false, ite_false] at hb1 hb2 ⊢
    obtain ⟨-, p₁, hp₁, hkd⟩ := hB
    obtain ⟨-, p₂, hp₂, hkd'⟩ := hB'
    have e1 : p₁ = p'' := by
      rcases hp₁ with h' | ⟨d, h'⟩
      · exact H.stub.crossUniq p₁ h'
      · exact absurd h' (H.stub.noRead p₁ d)
    have e2 : p₂ = p'' := by
      rcases hp₂ with h' | ⟨d, h'⟩
      · exact H.stub.crossUniq p₂ h'
      · exact absurd h' (H.stub.noRead p₂ d)
    rw [e1, H.sideDual_near] at hkd
    rw [e2, H.sideDual_far] at hkd'
    have hN := H.near_pair hF hq hkd
    have hFp := H.far_pair hF hq hkd'
    have hy₀ : p'' < r₀.program.length := by rw [← H.len0]; exact H.hy
    have hle := portOccs_le_length _ _ _ _ hkd
    rw [portWordAt_length] at hle
    simp only at hle
    rw [← H.itemLen_word hq, ← H.itemLen_word hy₀] at hle
    have hQ : 0 < ((Cat.plusProgram H.r'.program).word (Cat.flatAddr H.r'.program q)).length := by
      rw [H.lenW hq]; exact hL
    have heq : (Record.itemLen Cat r₀ p'' - Record.itemLen Cat r₀ q - off, !rev) = (off', rev') := by
      by_contra hne
      have := portOccs_disjoint _ hQ _ _ _ hN hFp hne
      rw [H.lenW hq] at this
      cases rev <;> cases rev' <;> simp at this hk' <;> omega
    simp only [Prod.mk.injEq] at heq
    rw [heq.1, heq.2]
    exact Relation.EqvGen.refl _
  · simp only [fB, closeFB, hκ, false_and, ite_false] at hb1 hb2 ⊢
    refine Relation.EqvGen.rel _ _ ⟨hb1, hb2, fun p hp => ?_⟩
    rw [H.itemLen_eq hq] at hp
    rw [H.wLetter_side' C U hsome hRI hX hA hM hF hq, H.wLetter_side' C U hsome hRI hX hA hM hF hq]
    obtain ⟨-, h1⟩ := h p hp
    refine ⟨rfl, ?_⟩
    rcases h1 with ⟨p₃, hp₃, hc0, hc1, hk, hk'⟩ | ⟨p₃, d, hp₃, hc2, hc2', hpair⟩
    · have hl := H.itemLen_eq (H.crossNode_lt hp₃)
      refine Or.inl ⟨p₃, ?_, hc0, hc1, by rw [hl]; exact hk, by rw [hl]; exact hk'⟩
      rw [H.crossings']; exact List.mem_filter.mpr ⟨hp₃, by simpa using hκ⟩
    · refine Or.inr ⟨p₃, d, by rw [H.readouts']; exact hp₃, hc2, hc2', ?_⟩
      rw [H.readoutPairs_eq d p₃ (H.readNode_lt hp₃) 0]; exact hpair

/-- **A step of a chain of the old diagram goes to a chain of the new one.** -/
theorem step_close (hL : 0 < Record.itemLen Cat r₀ q) (B B' : WBlock) (hB : Record.WBlockAt Cat K r₀ q B)
    (hB' : Record.WBlockAt Cat K r₀ q B') (h : Record.WStep Cat K r₀ q B B') :
    Record.WChainLinked Cat K H.r' q (H.fB f₀ ee x' A' M pk q B) (H.fB f₀ ee x' A' M pk q B') := by
  cases B with
  | content f D =>
    cases B' with
    | content f' D' => exact H.step_cc C U hsome hRI hX hA hM hF hq hB hB' h
    | side κ c off rev =>
      by_cases hf0 : f = f₀
      · subst hf0
        by_cases hκ : κ = K₀
        · subst hκ; exact H.step_cs_pair C U hsome hRI hX hA hM hF hq hB hB' h
        · exact H.step_cs_item C U hsome hRI hX hA hM hF hq hL hB hB' hκ h
      · exact H.step_cs_old C U hsome hRI hX hA hM hF hq hL hB hB' hf0 h
  | side κ c off rev =>
    cases B' with
    | content f' D' => exact h.elim
    | side κ' c' off' rev' => exact H.step_ss C U hsome hRI hX hA hM hF hq hL hB hB' h

end Record.CloseHyp

end SymPlGH.Paper.Section14Record
