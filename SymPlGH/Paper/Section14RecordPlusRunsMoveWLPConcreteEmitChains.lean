module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitSwap
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeChains

/-!
# A content replaced in its face, with a new readout leaf beside it: the chains (Lemma 14.40, (R3))

For a content replaced in its face with a new readout leaf beside it (`Record.SwapContent`), the occurrences of the
old nodes go back and forth between the new content `E` and the old content `C` by maps `bB`, `fB` of the
occurrences, every other occurrence staying (`swapBackB`, `swapFwdB`). When an occurrence of an old node in `E` goes
back to one in `C` and is chained to the image of its image, a step inside `C` goes into a chain of `E`, and an
occurrence in `C` at places of the target of `C` is chained in `E` to one at the same places of the target of `E`
(after the letters of the new readout leaf when it is read before), and an old node does not occur in the node of the
new readout leaf, then the chains of the old diagram give those of the new one for the old nodes
(`Record.SwapContent.chains`), the chains of the other nodes being given.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- The place in the target of the new content of the place `0` of the target of the old content. -/
def swapOff (side : Bool) (TE : List ((ℕ × ℕ) × Bool)) : ℕ := if side then TE.length else 0

/-- **The occurrences go back**: those of the new content by `bB`, every other one to itself. -/
def swapBackB (fi : ℕ) (bB : OccBlock → OccBlock) : WBlock → WBlock
  | .content f B => if f = fi then .content fi (bB B) else .content f B
  | .side κ c off rev => .side κ c off rev

/-- **The occurrences go forward**: those of the old content by `fB`, every other one to itself. -/
def swapFwdB (fi : ℕ) (fB : OccBlock → OccBlock) : WBlock → WBlock
  | .content f B => if f = fi then .content fi (fB B) else .content f B
  | .side κ c off rev => .side κ c off rev

theorem wOcc_lt_itemLen {r : Record} {q p : ℕ} (hq : q < r.program.length) {x : WPos}
    (h : Record.WOcc Cat K r q p x) : p < Record.itemLen Cat r q := by
  cases x with
  | content f y =>
    obtain ⟨-, hp, -⟩ := h
    rw [itemLen_eq_qLen hq]; exact hp
  | side κ c k => exact h.1

section Chains

variable {s s' : Record} {fi κ₀ pD : ℕ} {side : Bool} {E C : CExpr P.R.signature}
  {NewE GoneC : ℕ × ℕ → Prop} {bE fE : ℕ × ℕ → ℕ × ℕ} {TE OE : List ((ℕ × ℕ) × Bool)}
  (H : Record.SwapContent Cat K s s' fi κ₀ pD side E C NewE GoneC bE fE TE OE)
include H

/-- A slot of the face `fi` of `s` is the slot of the face `fi` of `s'` moved past the new readout. -/
theorem Record.SwapContent.slot_off {j : ℕ} {v : ℕ × ℕ × ℕ} (h : (Record.readingSlots Cat s fi)[j]? = some v) :
    (Record.readingSlots Cat s' fi)[swapOff side TE + j]? = some v := by
  have hT := H.lenT
  have hj : j < (Record.readingSlots Cat s fi).length := (List.getElem?_eq_some_iff.mp h).1
  rw [H.slots]
  cases side with
  | true =>
    simp only [ite_true, swapOff]
    rw [List.getElem?_append_right (by omega), hT, Nat.add_sub_cancel_left]; exact h
  | false =>
    simp only [Bool.false_eq_true, ite_false, swapOff, Nat.zero_add]
    rw [List.getElem?_append_left hj]; exact h

theorem Record.SwapContent.wLetter_eq : Record.wLetter Cat s' = Record.wLetter Cat s := by
  funext q B p
  cases B <;> simp only [Record.wLetter, H.program, H.itemLen]

/-- A join of two sides of `s` is one of `s'`. -/
theorem Record.SwapContent.joinSS {κ c k κ' c' k' : ℕ} (h : Record.WJoin Cat K s (.side κ c k) (.side κ' c' k')) :
    Record.WJoin Cat K s' (.side κ c k) (.side κ' c' k') := by
  obtain ⟨rfl, ⟨p, hp, rfl, rfl, hk, rfl⟩ | ⟨p, d, hp, rfl, rfl, hpr⟩⟩ := h
  · refine ⟨rfl, .inl ⟨p, (H.cross κ p).mpr hp, rfl, rfl, ?_, ?_⟩⟩
    · rw [H.itemLen]; exact hk
    · rw [H.itemLen]
  · refine ⟨rfl, .inr ⟨p, d, (H.readouts κ p d).mpr (.inl hp), rfl, rfl, ?_⟩⟩
    rw [H.pairs]; exact hpr

/-- A side of `s` carries a key other than the new one. -/
theorem Record.SwapContent.side_key {q κ c off : ℕ} {rev : Bool}
    (h : Record.WBlockAt Cat K s q (.side κ c off rev)) : κ ≠ κ₀ := by
  rintro rfl
  obtain ⟨⟨p', hp', -⟩ | ⟨p', d, hp', -⟩, -⟩ := h
  · exact H.freshCross p' hp'
  · exact H.freshRead p' d hp'

/-- The sides of the old keys are the same occurrences in `s` and `s'`. -/
theorem Record.SwapContent.side_iff {q κ c off : ℕ} {rev : Bool} (hκ : κ ≠ κ₀) :
    Record.WBlockAt Cat K s' q (.side κ c off rev) ↔ Record.WBlockAt Cat K s q (.side κ c off rev) := by
  unfold Record.WBlockAt
  rw [H.program, H.sideDual]
  constructor
  · rintro ⟨h1, p', h2, hk⟩
    refine ⟨?_, p', ?_, hk⟩
    · rcases h1 with ⟨p'', hp'', hc'⟩ | ⟨p'', d, hp'', hc'⟩
      · exact .inl ⟨p'', (H.cross κ p'').mp hp'', hc'⟩
      · exact .inr ⟨p'', d, (H.readout_old hκ).mp hp'', hc'⟩
    · rcases h2 with h2 | ⟨d, h2⟩
      · exact .inl ((H.cross κ p').mp h2)
      · exact .inr ⟨d, (H.readout_old hκ).mp h2⟩
  · rintro ⟨h1, p', h2, hk⟩
    refine ⟨?_, p', ?_, hk⟩
    · rcases h1 with ⟨p'', hp'', hc'⟩ | ⟨p'', d, hp'', hc'⟩
      · exact .inl ⟨p'', (H.cross κ p'').mpr hp'', hc'⟩
      · exact .inr ⟨p'', d, (H.readout_old hκ).mpr hp'', hc'⟩
    · rcases h2 with h2 | ⟨d, h2⟩
      · exact .inl ((H.cross κ p').mpr h2)
      · exact .inr ⟨d, (H.readout_old hκ).mpr h2⟩

/-- An occurrence at a side of the new key is one in the node of the new readout leaf. -/
theorem Record.SwapContent.side_new {q c off : ℕ} {rev : Bool}
    (h : Record.WBlockAt Cat K s' q (.side κ₀ c off rev)) :
    (off, rev) ∈ portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) (Cat.flatAddr s.program pD, false) := by
  obtain ⟨h1, p', h2, hkd⟩ := h
  have hc : c = 2 := by
    rcases h1 with ⟨p'', hp'', -⟩ | ⟨p'', d, -, hc'⟩
    · exact absurd ((H.cross κ₀ p'').mp hp'') (H.freshCross p'')
    · exact hc'
  have hp' : p' = pD := by
    rcases h2 with h2 | ⟨d, h2⟩
    · exact absurd ((H.cross κ₀ p').mp h2) (H.freshCross p')
    · rcases (H.readouts κ₀ p' d).mp h2 with h3 | h3
      · exact absurd h3 (H.freshRead p' d)
      · exact h3.2.1
  subst hc hp'
  have hd : Record.sideDual s' κ₀ 2 = false := by
    unfold Record.sideDual; cases (Record.crossingInvs s').lookup κ₀ <;> rfl
  rw [hd, H.program] at hkd
  exact hkd

/-- The occurrences in the faces other than `fi` are the same in `s` and `s'`. -/
theorem Record.SwapContent.content_iff {q f : ℕ} {B : OccBlock} (hf : f ≠ fi) :
    Record.WBlockAt Cat K s' q (.content f B) ↔ Record.WBlockAt Cat K s q (.content f B) := by
  show (_ ∧ _) ↔ (_ ∧ _)
  rw [H.length, H.content_other hf, H.program]

/-- **The chains of a content replaced in its face** (see the head of the file). -/
theorem Record.SwapContent.chains (hr : Record.WRibbonsChain Cat K s)
    (shared : ∀ q, Record.SharedLeaf K s' q ↔ Record.SharedLeaf K s q)
    (Old : ℕ → Prop) (bB fB : ℕ → OccBlock → OccBlock)
    (oldBlock : ∀ q, Old q → ∀ B, OccAt (Cat.plusProgram s.program) E (Cat.flatAddr s.program q) B →
      OccAt (Cat.plusProgram s.program) C (Cat.flatAddr s.program q) (bB q B))
    (oldStep : ∀ q, Old q → ∀ B B', OccAt (Cat.plusProgram s.program) C (Cat.flatAddr s.program q) B →
      OccAt (Cat.plusProgram s.program) C (Cat.flatAddr s.program q) B' →
      ChainStep (Cat.plusProgram s.program) C (Cat.flatAddr s.program q) B B' →
      ChainLinked (Cat.plusProgram s.program) E (Cat.flatAddr s.program q) (fB q B) (fB q B'))
    (oldBackFwd : ∀ q, Old q → ∀ B, OccAt (Cat.plusProgram s.program) E (Cat.flatAddr s.program q) B →
      ChainLinked (Cat.plusProgram s.program) E (Cat.flatAddr s.program q) B (fB q (bB q B)))
    (oldTgt : ∀ q, Old q → ∀ B (ks : ℕ → ℕ), OccAt (Cat.plusProgram s.program) C (Cat.flatAddr s.program q) B →
      (∀ p < ((Cat.plusProgram s.program).word (Cat.flatAddr s.program q)).length, ∃ a,
        (runTgt (Cat.plusProgram s.program) C 0)[ks p]? =
          some (blockLetter (Cat.plusProgram s.program) (Cat.flatAddr s.program q) B p, a)) →
      ∃ D, OccAt (Cat.plusProgram s.program) E (Cat.flatAddr s.program q) D ∧
        (∀ p < ((Cat.plusProgram s.program).word (Cat.flatAddr s.program q)).length, ∃ a,
          (runTgt (Cat.plusProgram s.program) E 0)[swapOff side TE + ks p]? =
            some (blockLetter (Cat.plusProgram s.program) (Cat.flatAddr s.program q) D p, a)) ∧
        ChainLinked (Cat.plusProgram s.program) E (Cat.flatAddr s.program q) (fB q B) D)
    (old_read : ∀ q, Old q →
      portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) (Cat.flatAddr s.program pD, false) = [])
    (newChains : ∀ q < s'.program.length, ¬ Old q → ¬ Record.SharedLeaf K s' q →
      (∃ p x, Record.WOcc Cat K s' q p x) → ∀ B B', Record.WBlockAt Cat K s' q B →
        Record.WBlockAt Cat K s' q B' → Record.WChainLinked Cat K s' q B B') :
    Record.WRibbonsChain Cat K s' := by
  intro q hq hsh hocc B₁ B₂ hB₁ hB₂
  by_cases hO : Old q
  swap
  · exact newChains q hq hO hsh hocc B₁ B₂ hB₁ hB₂
  have hqs : q < s.program.length := by rw [← H.program]; exact hq
  have hEfi : Record.nodeTagged Cat K s' (Record.faceContent s' fi) = E := H.content_fi
  have hCfi : Record.nodeTagged Cat K s (Record.faceContent s fi) = C := H.oldC
  have hfi' : fi < s'.faces.length := by rw [H.length]; exact H.fi_lt
  -- the occurrences of `s'` go back to occurrences of `s`
  have blk : ∀ B, Record.WBlockAt Cat K s' q B → Record.WBlockAt Cat K s q (swapBackB fi (bB q) B) := by
    intro B hB
    cases B with
    | content f X =>
      by_cases hf : f = fi
      · subst hf
        simp only [swapBackB, ite_true]
        obtain ⟨-, hX⟩ := hB
        rw [hEfi, H.program] at hX
        exact ⟨H.fi_lt, by rw [hCfi]; exact oldBlock q hO X hX⟩
      · simp only [swapBackB, hf, ite_false]
        exact (H.content_iff hf).mp hB
    | side κ c off rev =>
      simp only [swapBackB]
      by_cases hκ : κ = κ₀
      · subst hκ
        have := H.side_new hB
        rw [old_read q hO] at this
        cases this
      · exact (H.side_iff hκ).mp hB
  have hocc' : ∃ p x, Record.WOcc Cat K s q p x := by
    obtain ⟨p, x, hx⟩ := hocc
    have hp := wOcc_lt_itemLen hq hx
    rw [H.itemLen] at hp
    exact ⟨p, _, wOcc_of_wBlockAt Cat K hqs (blk B₁ hB₁) hp⟩
  have hsh' : ¬ Record.SharedLeaf K s q := fun h => hsh ((shared q).mpr h)
  have hlen : Record.itemLen Cat s q = ((Cat.plusProgram s.program).word (Cat.flatAddr s.program q)).length :=
    itemLen_eq_qLen hqs
  have liftE : ∀ X Y, ChainLinked (Cat.plusProgram s.program) E (Cat.flatAddr s.program q) X Y →
      Record.WChainLinked Cat K s' q (.content fi X) (.content fi Y) := by
    intro X Y h
    refine wChain_of_chainLinked Cat K hfi' ?_
    rw [hEfi, H.program]; exact h
  refine wChainLinked_of_maps Cat K (swapBackB fi (bB q)) (swapFwdB fi (fB q)) ?_ ?_ hB₁ hB₂
    (hr q hqs hsh' hocc' _ _ (blk B₁ hB₁) (blk B₂ hB₂))
  · -- every step of `s` goes into a chain of `s'`
    intro X X' hX hX' hs
    cases X with
    | content f Y =>
      cases X' with
      | content f' Y' =>
        obtain ⟨rfl, hst⟩ := hs
        by_cases hf : f = fi
        · subst hf
          simp only [swapFwdB, ite_true]
          obtain ⟨-, hY⟩ := hX
          obtain ⟨-, hY'⟩ := hX'
          rw [hCfi] at hY hY' hst
          exact liftE _ _ (oldStep q hO Y Y' hY hY' hst)
        · simp only [swapFwdB, hf, ite_false]
          refine Relation.EqvGen.rel _ _ ⟨(H.content_iff hf).mpr hX, (H.content_iff hf).mpr hX', rfl, ?_⟩
          rw [H.content_other hf, H.program]; exact hst
      | side κ c off rev =>
        have hκ := H.side_key hX'
        have hS' : Record.WBlockAt Cat K s' q (.side κ c off rev) := (H.side_iff hκ).mpr hX'
        by_cases hf : f = fi
        · subst hf
          simp only [swapFwdB, ite_true]
          obtain ⟨-, hY⟩ := hX
          rw [hCfi] at hY
          -- the places of the reading of the letters of `Y`
          have hpl : ∀ p < Record.itemLen Cat s q, ∃ (j : ℕ) (b : Bool),
              (runTgt (Cat.plusProgram s.program) C 0)[j]? =
                some (blockLetter (Cat.plusProgram s.program) (Cat.flatAddr s.program q) Y p, b) ∧
              (Record.readingSlots Cat s f)[j]? =
                some (κ, c, if rev then off + Record.itemLen Cat s q - 1 - p else off + p) := by
            intro p hp
            obtain ⟨-, j, b, h1, h2⟩ := hs p hp
            rw [hCfi] at h1
            exact ⟨j, b, h1, h2⟩
          let ks : ℕ → ℕ := fun p => if hp : p < Record.itemLen Cat s q then Classical.choose (hpl p hp) else 0
          have hks : ∀ p (hp : p < Record.itemLen Cat s q), ∃ b,
              (runTgt (Cat.plusProgram s.program) C 0)[ks p]? =
                some (blockLetter (Cat.plusProgram s.program) (Cat.flatAddr s.program q) Y p, b) ∧
              (Record.readingSlots Cat s f)[ks p]? =
                some (κ, c, if rev then off + Record.itemLen Cat s q - 1 - p else off + p) := by
            intro p hp
            have := Classical.choose_spec (hpl p hp)
            simp only [ks, dif_pos hp]
            exact this
          obtain ⟨D, hD, hDt, hDc⟩ := oldTgt q hO Y ks hY fun p hp => by
            obtain ⟨b, h1, -⟩ := hks p (by rw [hlen]; exact hp)
            exact ⟨b, h1⟩
          have hDB : Record.WBlockAt Cat K s' q (.content f D) := ⟨hfi', by rw [hEfi, H.program]; exact hD⟩
          refine Relation.EqvGen.trans _ _ _ (liftE _ _ hDc) (Relation.EqvGen.rel _ _ ⟨hDB, hS', ?_⟩)
          intro p hp
          rw [H.itemLen] at hp
          obtain ⟨a, ha⟩ := hDt p (by rw [← hlen]; exact hp)
          obtain ⟨-, -, h2⟩ := hks p hp
          refine ⟨hfi', swapOff side TE + ks p, a, ?_, ?_⟩
          · rw [hEfi, H.program]; exact ha
          · simp only [H.itemLen]
            exact H.slot_off h2
        · simp only [swapFwdB, hf, ite_false]
          refine Relation.EqvGen.rel _ _ ⟨(H.content_iff hf).mpr hX, hS', ?_⟩
          intro p hp
          rw [H.itemLen] at hp
          obtain ⟨hfl, j, b, h1, h2⟩ := hs p hp
          refine ⟨by rw [H.length]; exact hfl, j, b, ?_, ?_⟩
          · rw [H.content_other hf, H.program]; exact h1
          · simp only [H.itemLen] at h2 ⊢
            rw [H.slots_other hf]; exact h2
    | side κ c off rev =>
      cases X' with
      | content f' Y' => exact absurd hs id
      | side κ' c' off' rev' =>
        have hS := (H.side_iff (H.side_key hX)).mpr hX
        have hS' := (H.side_iff (H.side_key hX')).mpr hX'
        refine Relation.EqvGen.rel _ _ ⟨hS, hS', ?_⟩
        intro p hp
        rw [H.itemLen] at hp
        have := H.joinSS (hs p hp)
        rw [H.wLetter_eq]; exact this
  · -- every occurrence of `s'` is chained to the image of its image
    intro X hX
    cases X with
    | content f Y =>
      by_cases hf : f = fi
      · subst hf
        simp only [swapBackB, swapFwdB, ite_true]
        obtain ⟨-, hY⟩ := hX
        rw [hEfi, H.program] at hY
        exact liftE _ _ (oldBackFwd q hO Y hY)
      · simp only [swapBackB, swapFwdB, hf, ite_false]
        exact Relation.EqvGen.refl _
    | side κ c off rev =>
      simp only [swapBackB, swapFwdB]
      exact Relation.EqvGen.refl _

end Chains

end SymPlGH.Paper.Section14Record
