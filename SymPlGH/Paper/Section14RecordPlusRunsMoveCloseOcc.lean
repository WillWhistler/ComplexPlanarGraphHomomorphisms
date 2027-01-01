module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCloseBlocks

/-!
# The occurrences of the leaves after the closing against the crossing `K₀` (proof of Lemma 14.8)

An occurrence of a letter of an old node in the new diagram lies on the run of an occurrence of the same letter in
the old one (`leafOcc`): in the old content and away from the face `f₀` it is itself; in an identity of the closing it
is the occurrence at the same place of the target of the old content (`block_QA`, `block_QB`); in the pairing it is
the far side of `K₀` (`portOccs_pair`), on the run of the letter it goes back to through the near side.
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

theorem flat_ren {q : ℕ} (hq : q < r₀.program.length) :
    Cat.flatAddr H.r'.program q = extRen Cat r₁ H.r' (Cat.flatAddr r₀.program q) := by
  have hE := progExt_of_extends Cat H.cat H.core.backward H.extends'
  have e : Cat.flatAddr r₀.program q = Cat.flatAddr r₁.program q := by rw [H.stub.program]
  rw [e]
  exact (PlusCatalogue.plusRen_flatAddr _ hE.flat q (by rw [H.len0]; exact hq)).symm

theorem occAt_Xr {q : ℕ} (hq : q < r₀.program.length) (D : OccBlock) :
    OccAt (Cat.plusProgram H.r'.program) H.Xr (Cat.flatAddr H.r'.program q) D ↔
      OccAt (Cat.plusProgram r₀.program) (Record.nodeTagged Cat K r₀ top) (Cat.flatAddr r₀.program q) D := by
  rw [H.flat_ren hq]; exact occAt_progRename H.ren₀ _ _ D

theorem blockLetter_ren {q : ℕ} (hq : q < r₀.program.length) (D : OccBlock) (p : ℕ) :
    blockLetter (Cat.plusProgram H.r'.program) (Cat.flatAddr H.r'.program q) D p =
      blockLetter (Cat.plusProgram r₀.program) (Cat.flatAddr r₀.program q) D p := by
  rw [H.flat_ren hq]; exact blockLetter_progRename H.ren₀ _ D p

theorem word_ren {q : ℕ} (hq : q < r₀.program.length) :
    ((Cat.plusProgram H.r'.program).word (Cat.flatAddr H.r'.program q)).length =
      ((Cat.plusProgram r₀.program).word (Cat.flatAddr r₀.program q)).length := by
  rw [H.flat_ren hq, word_progRename H.ren₀]

theorem portOccs_ren {q : ℕ} (hq : q < r₀.program.length) {p : ℕ} (hp : p < r₀.program.length) (b : Bool) :
    portOccs (Cat.plusProgram H.r'.program) (Cat.flatAddr H.r'.program q) (Cat.flatAddr H.r'.program p, b) =
      portOccs (Cat.plusProgram r₀.program) (Cat.flatAddr r₀.program q) (Cat.flatAddr r₀.program p, b) := by
  rw [H.flat_ren hq, H.flat_ren hp]
  exact portOccs_progRename H.ren₀ _ (Cat.flatAddr r₀.program p, b)

end Record.CloseHyp

namespace Record.CloseHyp

variable {r₀ r₁ : Record} {K₀ y top c₀ f₀ : ℕ} {I₁ I₂ : List RItem}
  (H : Record.CloseHyp Cat K r₀ r₁ K₀ y top c₀) (C : Record.CloseAt r₀ K₀ y top c₀ f₀ I₁ I₂)
  {T : List Item} {cc ee : List Item × List Item} (U : Record.CloseCut K r₁ y top c₀ T cc ee)
  (hsome : ∃ x, (Cat.plusFrom r₁.program (Cat.legTag r₁.program) K (r₁.exprLegs K) 0 [] r₁.exprs).getD top none = some x)
  (hRI : RunInv K H.r') (hS : H.Shape cc ee)
include H

theorem itemLen_word {q : ℕ} (hq : q < r₀.program.length) :
    Record.itemLen Cat r₀ q = ((Cat.plusProgram r₀.program).word (Cat.flatAddr r₀.program q)).length := by
  unfold Record.itemLen; rw [Cat.word_flatAddr _ _ hq]; rfl

theorem sideDual_far : Record.sideDual r₀ K₀ 1 = false := by
  unfold Record.sideDual; rw [H.stub.inv]; rfl

include C U hsome hRI hS

/-- **A cap letter goes back to a letter on the run of the far side of `K₀`.** -/
theorem cap_link {i : ℕ} (hi : i < Record.itemLen Cat r₀ y) :
    Record.WLinked Cat K r₀ (.side K₀ 1 i) (.content f₀ ((tgtL (Cat.plusProgram H.r'.program) H.Xr 0).getD
      (Cat.pLen H.r'.program (H.pA cc) + (Cat.plen H.r'.program H.pY - 1 - i)) (0, 0))) := by
  have hm := H.plen_pY
  have hA := H.pLen_pA C U hRI
  have hl := H.length_tgt hS
  obtain ⟨β, hβ⟩ := H.tgt_at C U hRI hS (j := Cat.pLen H.r'.program (H.pA cc) + (Cat.plen H.r'.program H.pY - 1 - i))
    (by omega)
  have j1 : Record.WJoin Cat K r₀ (.content f₀ ((tgtL (Cat.plusProgram H.r'.program) H.Xr 0).getD
      (Cat.pLen H.r'.program (H.pA cc) + (Cat.plen H.r'.program H.pY - 1 - i)) (0, 0)))
      (.side K₀ 0 (Record.itemLen Cat r₀ y - 1 - i)) := by
    refine ⟨C.ok, _, β, hβ, ?_⟩
    rw [hA, hm]; exact H.slots₀_near C (by omega)
  have j2 : Record.WJoin Cat K r₀ (.side K₀ 0 (Record.itemLen Cat r₀ y - 1 - i)) (.side K₀ 1 i) :=
    ⟨rfl, Or.inl ⟨y, H.stub.cross, rfl, rfl, by omega, by omega⟩⟩
  exact Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ j1) (Relation.EqvGen.rel _ _ j2))

end Record.CloseHyp

namespace Record.CloseHyp

variable {r₀ r₁ : Record} {K₀ y top c₀ f₀ : ℕ} {I₁ I₂ : List RItem}
  (H : Record.CloseHyp Cat K r₀ r₁ K₀ y top c₀) (C : Record.CloseAt r₀ K₀ y top c₀ f₀ I₁ I₂)
  {T : List Item} {cc ee : List Item × List Item} (U : Record.CloseCut K r₁ y top c₀ T cc ee)
  (hsome : ∃ x, (Cat.plusFrom r₁.program (Cat.legTag r₁.program) K (r₁.exprLegs K) 0 [] r₁.exprs).getD top none = some x)
  (hRI : RunInv K H.r') (hS : H.Shape cc ee)
include H C U hsome hRI hS

theorem occ_content {q : ℕ} (hq : q < r₀.program.length) {p : ℕ} {D : OccBlock}
    (hp : p < ((Cat.plusProgram H.r'.program).word (Cat.flatAddr H.r'.program q)).length)
    (hD : OccAt (Cat.plusProgram H.r'.program) H.Xr (Cat.flatAddr H.r'.program q) D) :
    Record.WOcc Cat K r₀ q p (.content f₀ (blockLetter (Cat.plusProgram H.r'.program)
      (Cat.flatAddr H.r'.program q) D p)) := by
  refine ⟨C.ok, (occLetter_iff _ _ _ _ _).mpr ⟨by rwa [H.word_ren hq] at hp, D, ?_, by rw [H.blockLetter_ren hq]⟩⟩
  rw [H.tag₀ C]; exact (H.occAt_Xr hq D).mp hD

/-- **An occurrence of a letter of an old node in the content of the face `f₀`** lies on the run of an occurrence of
the same letter in the old diagram. -/
theorem occ_f₀ (hF : Cat.FlatCat) {q : ℕ} (hq : q < r₀.program.length) {p : ℕ} {z : ℕ × ℕ}
    (hz : OccLetter (Cat.plusProgram H.r'.program) (.comp H.Xr (H.Qc cc ee)) (Cat.flatAddr H.r'.program q) p z) :
    ∃ z', Record.WOcc Cat K r₀ q p z' ∧ Record.WLinked Cat K r₀ z'
      (.content f₀ (Cat.closeBack H.r'.program H.Xr (H.pA cc) H.pY (H.pB ee) z)) := by
  obtain ⟨hp, B, hB, rfl⟩ := (occLetter_iff _ _ _ _ _).mp hz
  by_cases h1 : B.leaf < leafCount H.Xr
  · have hBX : OccAt (Cat.plusProgram H.r'.program) H.Xr (Cat.flatAddr H.r'.program q) B := by
      rcases (occAt_comp0 _ _ _ _ B).mp hB with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · omega
    refine ⟨_, H.occ_content C U hsome hRI hS hq hp hBX, ?_⟩
    rw [closeBack_lt _ _ _ _ _ (by simpa [blockLetter] using h1)]
    exact Relation.EqvGen.refl _
  have hl := H.length_tgt hS
  have hpA := H.pLen_pA C U hRI
  obtain ⟨x', A', M, pk, hX, hA, hM⟩ := hS
  set ws := H.r'.program with hws
  have hQ : H.Qc cc ee = shQ Cat ws A' (H.pB ee) pk H.pY := by
    show Cat.capStepM ws (H.pA cc) H.pY (H.pB ee) = _; rw [hA]
  have hpos : 0 < ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length := by omega
  have hB' := hB
  rw [hQ, hX] at hB'
  have hXs : H.Xr = shX Cat ws x' A' M (H.pB ee) pk := hX
  have hOcc : ∀ D, OccAt (Cat.plusProgram ws) (shX Cat ws x' A' M (H.pB ee) pk) (Cat.flatAddr ws q) D →
      OccAt (Cat.plusProgram ws) H.Xr (Cat.flatAddr ws q) D := fun D hD => by rw [hXs]; exact hD
  have hsrc : srcLs (Cat.plusProgram ws) (shQ Cat ws A' (H.pB ee) pk H.pY) (leafCount (shX Cat ws x' A' M (H.pB ee) pk)) =
      tgtL (Cat.plusProgram ws) (Cat.idPorts ws (A' ++ [(pk, false)])) (leafCount (shX Cat ws x' A' M (H.pB ee) pk)) ++
        ((lts (leafCount (shX Cat ws x' A' M (H.pB ee) pk) + leafCount (Cat.idPorts ws (A' ++ [(pk, false)])))
          (Cat.plen ws H.pY)).reverse ++ lts (leafCount (shX Cat ws x' A' M (H.pB ee) pk) +
            leafCount (Cat.idPorts ws (A' ++ [(pk, false)]))) (Cat.plen ws H.pY)) ++
        tgtL (Cat.plusProgram ws) (Cat.idPorts ws (H.pB ee)) (leafCount (shX Cat ws x' A' M (H.pB ee) pk) +
          leafCount (Cat.idPorts ws (A' ++ [(pk, false)])) + 1) := srcLs_capStepM Cat ws _ _ _ _
  have hlcA : leafCount (Cat.idPorts ws (A' ++ [(pk, false)])) = (A' ++ [(pk, false)]).length :=
    leafCount_idPorts Cat ws _ (by simp)
  rw [hXs] at h1 ⊢
  rw [hA]
  have hlA : (tgtL (Cat.plusProgram ws) (Cat.idPorts ws (A' ++ [(pk, false)]))
      (leafCount (shX Cat ws x' A' M (H.pB ee) pk))).length = Cat.pLen ws (A' ++ [(pk, false)]) :=
    length_tgtL_idPorts'' Cat ws _ _
  push_neg at h1
  by_cases h2 : B.leaf < leafCount (shX Cat ws x' A' M (H.pB ee) pk) + (A' ++ [(pk, false)]).length
  · obtain ⟨D, hD, hk⟩ := block_QA Cat ws x' A' M pk H.pY hB' h1 h2
    obtain ⟨k, hk1, hk2, hk3⟩ := hk p hp
    rw [hsrc, List.append_assoc, List.getElem?_append_left (by rw [hlA]; exact hk1)] at hk3
    rw [closeBack_A _ _ _ _ _ hk3, List.getD_eq_getElem?_getD, hk2, Option.getD_some]
    exact ⟨_, H.occ_content C U hsome hRI ⟨x', A', M, pk, hX, hA, hM⟩ hq hp (hOcc D hD), Relation.EqvGen.refl _⟩
  by_cases h3 : B.leaf = leafCount (shX Cat ws x' A' M (H.pB ee) pk) + (A' ++ [(pk, false)]).length
  · -- the pairing
    obtain ⟨e, he, he1, bp, hbp, hb2, hkd⟩ := hB'
    have hmem : (leafCount (shX Cat ws x' A' M (H.pB ee) pk) + (A' ++ [(pk, false)]).length,
        (CExpr.cap H.pY : CExpr P.R.signature)) ∈
        leavesFrom (.comp (shX Cat ws x' A' M (H.pB ee) pk) (shQ Cat ws A' (H.pB ee) pk H.pY)) 0 := by
      rw [leaves_close Cat ws H.pY _ _ _ (by simp)]; simp
    have he' := leavesFrom_eq_of_fst he hmem (by rw [he1, h3])
    rw [he'] at hbp
    simp only [leafPorts, List.mem_singleton] at hbp
    rw [hbp] at hkd hb2
    simp only at hb2
    have hy₀ : y < r₀.program.length := by rw [← H.len0]; exact H.hy
    have hkd₀ : (B.off, B.rev) ∈ portOccs (Cat.plusProgram r₀.program) (Cat.flatAddr r₀.program q)
        (Cat.flatAddr r₀.program y, false) := by
      have := (portOccs_pair hF H.core.backward H.hy (by rw [H.len0]; exact hq) _).mp hkd
      rw [← H.portOccs_ren hq hy₀ false]; exact this
    set i' := (if B.rev then B.off + ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length - 1 - p else B.off + p)
      with hi'
    have hbd := portOccs_le_length _ _ _ _ hkd
    have hmY : (portWordAt (Cat.plusProgram ws) H.pY).length = Record.itemLen Cat r₀ y := H.plen_pY
    rw [hmY] at hbd
    simp only at hbd
    have hi'm : i' < Record.itemLen Cat r₀ y := by rw [hi']; split <;> omega
    refine ⟨.side K₀ 1 i', ⟨by rw [H.itemLen_word hq, ← H.word_ren hq]; exact hp,
      Or.inl ⟨y, H.stub.cross, by omega⟩, y, Or.inl H.stub.cross, (B.off, B.rev),
      by rw [H.sideDual_far]; exact hkd₀, ?_⟩, ?_⟩
    · have hw := H.word_ren hq
      rw [← hws] at hw
      simp only [hi', H.itemLen_word hq, hw]
    · have hcb : Cat.closeBack ws (shX Cat ws x' A' M (H.pB ee) pk) (A' ++ [(pk, false)]) H.pY (H.pB ee)
          (blockLetter (Cat.plusProgram ws) (Cat.flatAddr ws q) B p) =
          (tgtL (Cat.plusProgram ws) (shX Cat ws x' A' M (H.pB ee) pk) 0).getD
            (Cat.pLen ws (A' ++ [(pk, false)]) + (Cat.plen ws H.pY - 1 - i')) (0, 0) := by
        unfold PlusCatalogue.closeBack PlusCatalogue.closePos
        simp only [blockLetter, hb2.symm, Nat.zero_add]
        rw [if_neg (by omega), if_neg (by rw [hlcA]; omega), if_pos (by rw [hlcA, h3])]
      rw [hcb]
      have := H.cap_link C U hsome hRI ⟨x', A', M, pk, hX, hA, hM⟩ hi'm
      rw [hXs, hA] at this
      exact this
  · -- after the closed letters
    have h4 : leafCount (shX Cat ws x' A' M (H.pB ee) pk) + (A' ++ [(pk, false)]).length + 1 ≤ B.leaf := by omega
    obtain ⟨D, hD, hk⟩ := block_QB Cat ws x' A' M pk H.pY hM hpos hB' h4
    obtain ⟨k, hk1, hk2, hk3⟩ := hk p hp
    have hk3' := hk3
    rw [hsrc, List.getElem?_append_right (by simp [lts, hlA]; omega)] at hk3'
    simp only [List.length_append, List.length_reverse, lts, List.length_map, List.length_range, hlA] at hk3'
    have hkk : k = Cat.pLen ws (A' ++ [(pk, false)]) + 2 * Cat.plen ws H.pY +
        (k - (Cat.pLen ws (A' ++ [(pk, false)]) + (Cat.plen ws H.pY + Cat.plen ws H.pY))) := by omega
    rw [closeBack_B _ _ _ _ _ hk3', ← hkk, List.getD_eq_getElem?_getD, hk2, Option.getD_some]
    exact ⟨_, H.occ_content C U hsome hRI ⟨x', A', M, pk, hX, hA, hM⟩ hq hp (hOcc D hD), Relation.EqvGen.refl _⟩

end Record.CloseHyp

namespace Record.CloseHyp

variable {r₀ r₁ : Record} {K₀ y top c₀ f₀ : ℕ} {I₁ I₂ : List RItem}
  (H : Record.CloseHyp Cat K r₀ r₁ K₀ y top c₀) (C : Record.CloseAt r₀ K₀ y top c₀ f₀ I₁ I₂)
  {T : List Item} {cc ee : List Item × List Item} (U : Record.CloseCut K r₁ y top c₀ T cc ee)
  (hsome : ∃ x, (Cat.plusFrom r₁.program (Cat.legTag r₁.program) K (r₁.exprLegs K) 0 [] r₁.exprs).getD top none = some x)
  (hRI : RunInv K H.r') (hS : H.Shape cc ee)
include H C U hsome hRI hS

/-- **An occurrence of a letter of an old node of the new diagram** lies on the run of the image of an occurrence of
the same letter in the old diagram. -/
theorem leafOcc (hF : Cat.FlatCat) {q : ℕ} (hq : q < r₀.program.length) (p : ℕ) (x : WPos)
    (hx : Record.WOcc Cat K H.r' q p x) :
    ∃ z, Record.WOcc Cat K r₀ q p z ∧ Record.WLinked Cat K r₀ z (H.backW f₀ cc ee x) := by
  cases x with
  | content f z =>
    obtain ⟨hf, hz⟩ := hx
    rw [H.facesLenC] at hf
    by_cases hf0 : f = f₀
    · rw [hf0] at hz ⊢
      simp only [backW, if_true]
      rw [H.tag' C U hsome hRI hS] at hz
      exact H.occ_f₀ C U hsome hRI hS hF hq hz
    · simp only [backW, if_neg hf0]
      refine ⟨.content f z, ⟨hf, ?_⟩, Relation.EqvGen.refl _⟩
      rw [H.tagged_old C hf hf0, H.flat_ren hq, occLetter_progRename H.ren₀] at hz
      exact hz
  | side κ c k =>
    obtain ⟨hp, hcr, p', hp', kd, hkd, hk⟩ := hx
    have hκ : κ ≠ K₀ := by
      rintro rfl
      rcases hcr with ⟨p'', h, -⟩ | ⟨p'', d, h, -⟩
      · rw [H.crossings'] at h; simp at h
      · rw [H.readouts'] at h; exact H.stub.noRead p'' d h
    have hcross : ∀ {p'' : ℕ}, (κ, p'') ∈ Record.crossingItems H.r' → (κ, p'') ∈ Record.crossingItems r₀ :=
      fun h => by rw [H.crossings'] at h; exact (List.mem_filter.mp h).1
    have hp'' : p' < r₀.program.length := by
      rcases hp' with h | ⟨d, h⟩
      · exact H.crossNode_lt (hcross h)
      · rw [H.readouts'] at h; exact H.readNode_lt h
    simp only [backW]
    refine ⟨.side κ c k, ⟨by rwa [H.itemLen_eq hq] at hp, ?_, p', ?_, kd, ?_, by rwa [H.itemLen_eq hq] at hk⟩,
      Relation.EqvGen.refl _⟩
    · rcases hcr with ⟨p'', h, hc⟩ | ⟨p'', d, h, hc⟩
      · exact Or.inl ⟨p'', hcross h, hc⟩
      · rw [H.readouts'] at h; exact Or.inr ⟨p'', d, h, hc⟩
    · rcases hp' with h | ⟨d, h⟩
      · exact Or.inl (hcross h)
      · rw [H.readouts'] at h; exact Or.inr ⟨d, h⟩
    · rw [← H.sideDual' κ c hκ, ← H.portOccs_ren hq hp'']; exact hkd

end Record.CloseHyp

end SymPlGH.Paper.Section14Record
