module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveAddCrossOuter
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeChains
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeEmbed

/-!
# The chains of a crossing added with a wire between two contents (Lemma 14.40, (R3))

For a crossing added with a wire (`Record.AddShape`) whose new content of `fD` holds the map `J` of the stored form of
the old content (`FormRunsX`) and whose new content of `fB` is the old content beside a box, the occurrences of a
node that occurs in the old diagram move with the stored form: an occurrence of the old content of `fD` to its image
in `J` (`bFwd`), placed in the new content, every other occurrence to itself. A step of a chain of the old diagram goes
into a chain of the new one: a step inside the old content of `fD` by the runs of the stored form, a step from it to
a side of its reading through the targets of `J` (`tgtBlock`), whose places in the new content are the old places;
every occurrence in `J` is chained to the image of its image (`backFwd`). So the chains of the old diagram give those
of the new one for the old nodes (`Record.AddShape.chains`); the nodes that occur only in the new diagram have their
chains by hypothesis.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- The occurrences of the new diagram back: an occurrence in `J` to its image in the old content. -/
def addChainBack (fD oJ q : ℕ) (bBack : ℕ → OccBlock → OccBlock) : WBlock → WBlock
  | .content f B => if f = fD then .content fD (bBack q ⟨B.leaf - oJ, B.port, B.off, B.rev⟩) else .content f B
  | .side κ c off rev => .side κ c off rev

/-- The occurrences of the old diagram forward: an occurrence of the old content of `fD` to its image in `J`, placed. -/
def addChainFwd (fD oJ q : ℕ) (bFwd : ℕ → OccBlock → OccBlock) : WBlock → WBlock
  | .content f B => if f = fD then .content fD (shiftB oJ (bFwd q B)) else .content f B
  | .side κ c off rev => .side κ c off rev

theorem unshift_shiftB (o : ℕ) (B : OccBlock) :
    (⟨(shiftB o B).leaf - o, (shiftB o B).port, (shiftB o B).off, (shiftB o B).rev⟩ : OccBlock) = B := by
  simp [shiftB]

section Chains

variable {r R : Record} {fD fB kM pM : ℕ} {βD φD βB φB : ℕ × ℕ → ℕ × ℕ} {ND GD NB GB : ℕ × ℕ → Prop}
  {uD uB : ℕ × ℕ} {CED CEB : ℕ → ℕ → Prop}
  {E A J Y Bx C : CExpr P.R.signature} {w : ℕ × Bool} {NewM NewC : ℕ × ℕ → Prop}
  {back fwd : ℕ × ℕ → ℕ × ℕ} {bBack bFwd : ℕ → OccBlock → OccBlock}
  (h : Record.AddShape Cat K r R fD fB kM pM βD φD βB φB ND GD NB GB uD uB CED CEB)
  (hE : Record.nodeTagged Cat K R (Record.faceContent R fD) = E)
  (hC : Record.nodeTagged Cat K r (Record.faceContent r fD) = C)
  (X : FormRunsX Cat K r J C back fwd bBack bFwd NewM NewC)
  (hEmb : Embeds (Cat.plusProgram r.program) J (leafCount A) E)
  (htgtE : runTgt (Cat.plusProgram r.program) E 0 =
    (runTgt (Cat.plusProgram r.program) J 0).map (shiftLB (leafCount A)) ++ [(addI A J, false)])
  (hJlen : (runTgt (Cat.plusProgram r.program) J 0).length = (Record.readingSlots Cat r fD).length)
  (hYe : Record.nodeTagged Cat K R (Record.faceContent R fB) = .tensor Y Bx)
  (hYo : Record.nodeTagged Cat K r (Record.faceContent r fB) = Y)

theorem wordLen_itemLen {s : Record} {q : ℕ} (hq : q < s.program.length) :
    ((Cat.plusProgram s.program).word (Cat.flatAddr s.program q)).length = Record.itemLen Cat s q := by
  rw [Cat.word_flatAddr _ _ hq]; rfl

include h in
theorem Record.AddShape.itemLenEq : Record.itemLen Cat R = Record.itemLen Cat r := itemLen_of_program Cat h.prog

include h in
theorem Record.AddShape.wLetter_side (q κ c off : ℕ) (rev : Bool) (p : ℕ) :
    Record.wLetter Cat R q (.side κ c off rev) p = Record.wLetter Cat r q (.side κ c off rev) p := by
  simp [Record.wLetter, h.itemLenEq]

include h in
theorem Record.AddShape.wLetter_content (q f : ℕ) (B : OccBlock) (p : ℕ) :
    Record.wLetter Cat R q (.content f B) p = Record.wLetter Cat r q (.content f B) p := by
  simp [Record.wLetter, h.plusW, h.prog]

include h in
/-- **A side of an old key is a side of the new diagram.** -/
theorem Record.AddShape.sideBlock_iff {q κ c off : ℕ} {rev : Bool} (hκ : κ ≠ kM) :
    Record.WBlockAt Cat K R q (.side κ c off rev) ↔ Record.WBlockAt Cat K r q (.side κ c off rev) := by
  have hs := h.kept κ hκ
  simp only [Record.WBlockAt, hs.cross, hs.read, hs.dual, h.prog]

include h in
theorem Record.AddShape.sideJoin_iff {κ c k κ' c' k' : ℕ} (hκ : κ ≠ kM) :
    Record.WJoin Cat K R (.side κ c k) (.side κ' c' k') ↔ Record.WJoin Cat K r (.side κ c k) (.side κ' c' k') := by
  have hs := h.kept κ hκ
  simp only [Record.WJoin, h.itemLenEq, readoutPairs_of_program Cat h.prog]
  constructor
  · rintro ⟨rfl, hc⟩; exact ⟨rfl, by simpa [hs.cross, hs.read] using hc⟩
  · rintro ⟨rfl, hc⟩; exact ⟨rfl, by simpa [hs.cross, hs.read] using hc⟩

include h in
/-- A side block of the old diagram has an old key. -/
theorem Record.AddShape.sideBlock_key {q κ c off : ℕ} {rev : Bool}
    (hB : Record.WBlockAt Cat K r q (.side κ c off rev)) : κ ≠ kM := by
  rintro rfl
  obtain ⟨⟨p', hp', -⟩ | ⟨p', d, hp', -⟩, -⟩ := hB
  · exact h.freshC p' hp'
  · exact h.freshR' p' d hp'

include h hEmb hE in
theorem Record.AddShape.chainD {q : ℕ} {B B' : OccBlock}
    (hl : ChainLinked (Cat.plusProgram r.program) J (Cat.flatAddr r.program q) B B') :
    Record.WChainLinked Cat K R q (.content fD (shiftB (leafCount A) B)) (.content fD (shiftB (leafCount A) B')) := by
  have hfD : fD < R.faces.length := by rw [h.len]; exact h.fD_lt
  refine wChain_of_chainLinked Cat K hfD ?_
  rw [hE, h.plusW, h.prog]
  induction hl with
  | rel a b hab =>
    exact Relation.EqvGen.rel _ _ ⟨hEmb.occAt hab.1, hEmb.occAt hab.2.1, hEmb.chainStep hab.2.2⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

include h hYe hYo in
theorem Record.AddShape.chainB {q : ℕ} {B B' : OccBlock}
    (hs : ChainStep (Cat.plusProgram r.program) Y (Cat.flatAddr r.program q) B B')
    (hB : OccAt (Cat.plusProgram r.program) Y (Cat.flatAddr r.program q) B)
    (hB' : OccAt (Cat.plusProgram r.program) Y (Cat.flatAddr r.program q) B') :
    Record.WChainLinked Cat K R q (.content fB B) (.content fB B') := by
  have hfB : fB < R.faces.length := by rw [h.len]; exact h.fB_lt
  have em := embeds_tensor_left (W := Cat.plusProgram r.program) Y Bx
  have e0 : ∀ B : OccBlock, shiftB 0 B = B := fun B => by simp [shiftB]
  refine Relation.EqvGen.rel _ _ ⟨⟨hfB, ?_⟩, ⟨hfB, ?_⟩, rfl, ?_⟩
  · rw [hYe, h.plusW, h.prog]; have := em.occAt hB; rwa [e0] at this
  · rw [hYe, h.plusW, h.prog]; have := em.occAt hB'; rwa [e0] at this
  · show ChainStep _ _ _ B B'
    rw [hYe, h.plusW, h.prog]; have := em.chainStep hs; rwa [e0, e0] at this

theorem blockLetter_shiftB_add (W : WordProgram) (Q o : ℕ) (B : OccBlock) (p : ℕ) :
    blockLetter W Q (shiftB o B) p = shiftL o (blockLetter W Q B p) := rfl

include h hE hC X hEmb htgtE hJlen hYe hYo in
/-- **The chains of the new diagram**, from those of the old one (see the head of the file). -/
theorem Record.AddShape.chains (hr : Record.WRibbonsChain Cat K r)
    (hHD : ∀ q, q < r.program.length → (∃ p x, Record.WOcc Cat K r q p x) → ∀ B,
      OccAt (Cat.plusProgram r.program) E (Cat.flatAddr r.program q) B →
      ∃ B₀, OccAt (Cat.plusProgram r.program) J (Cat.flatAddr r.program q) B₀ ∧ B = shiftB (leafCount A) B₀)
    (hHB : ∀ q, q < r.program.length → (∃ p x, Record.WOcc Cat K r q p x) → ∀ B,
      OccAt (Cat.plusProgram r.program) (.tensor Y Bx) (Cat.flatAddr r.program q) B →
      OccAt (Cat.plusProgram r.program) Y (Cat.flatAddr r.program q) B)
    (hHM : ∀ q c off rev, q < r.program.length → (∃ p x, Record.WOcc Cat K r q p x) →
      ¬ Record.WBlockAt Cat K R q (.side kM c off rev))
    (hHN : ∀ q, q < R.program.length → ¬ (∃ p x, Record.WOcc Cat K r q p x) → ¬ Record.SharedLeaf K R q →
      (∃ p x, Record.WOcc Cat K R q p x) → ∀ B B', Record.WBlockAt Cat K R q B → Record.WBlockAt Cat K R q B' →
      Record.WChainLinked Cat K R q B B')
    (hsh : ∀ q, (∃ p x, Record.WOcc Cat K r q p x) → (Record.SharedLeaf K R q ↔ Record.SharedLeaf K r q)) :
    Record.WRibbonsChain Cat K R := by
  intro q hq hshR hocc B₁ B₂ hB₁ hB₂
  by_cases hold : ∃ p x, Record.WOcc Cat K r q p x
  swap
  · exact hHN q hq hold hshR hocc B₁ B₂ hB₁ hB₂
  have hq' : q < r.program.length := by rw [← h.prog]; exact hq
  have hshr : ¬ Record.SharedLeaf K r q := fun hs => hshR ((hsh q hold).mpr hs)
  have hfD : fD < R.faces.length := by rw [h.len]; exact h.fD_lt
  have hfB : fB < R.faces.length := by rw [h.len]; exact h.fB_lt
  have hne := h.ne
  set W := Cat.plusProgram r.program with hW
  set Qq := Cat.flatAddr r.program q with hQq
  have eW : Cat.plusProgram R.program = W := h.plusW
  have eQ : Cat.flatAddr R.program q = Qq := by rw [h.prog]
  set bk := addChainBack fD (leafCount A) q bBack with hbk
  set fw := addChainFwd fD (leafCount A) q bFwd with hfw
  -- the blocks of the new diagram go back to blocks of the old one
  have hback : ∀ B, Record.WBlockAt Cat K R q B → Record.WBlockAt Cat K r q (bk B) := by
    intro B hB
    cases B with
    | content f B =>
      obtain ⟨hf, hO⟩ := hB
      rw [eW, eQ] at hO
      have hf' : f < r.faces.length := by rw [← h.len]; exact hf
      by_cases hD : f = fD
      · subst f
        rw [hE] at hO
        obtain ⟨B₀, hB₀, rfl⟩ := hHD q hq' hold B hO
        simp only [hbk, addChainBack, ite_true, unshift_shiftB]
        refine ⟨hf', ?_⟩
        rw [hC]; exact X.block q hq' hshr B₀ hB₀
      · simp only [hbk, addChainBack, hD, ite_false]
        by_cases hB' : f = fB
        · subst f
          rw [hYe] at hO
          exact ⟨hf', by rw [hYo]; exact hHB q hq' hold B hO⟩
        · exact ⟨hf', by rw [← h.tag f hD hB']; exact hO⟩
    | side κ c off rev =>
      have hκ : κ ≠ kM := by rintro rfl; exact hHM q c off rev hq' hold hB
      exact (h.sideBlock_iff hκ).mp hB
  -- the steps of the old diagram go into chains of the new one
  have hstep : ∀ B B', Record.WBlockAt Cat K r q B → Record.WBlockAt Cat K r q B' → Record.WStep Cat K r q B B' →
      Record.WChainLinked Cat K R q (fw B) (fw B') := by
    intro B B' hB hB' hs
    cases B with
    | content f B =>
      cases B' with
      | content f' B' =>
        obtain ⟨rfl, hst⟩ := hs
        obtain ⟨hf, hO⟩ := hB
        obtain ⟨-, hO'⟩ := hB'
        by_cases hD : f = fD
        · subst f
          rw [hC] at hO hO' hst
          simp only [hfw, addChainFwd, ite_true]
          exact h.chainD hE hEmb (X.step q hq' hshr B B' hO hO' hst)
        · simp only [hfw, addChainFwd, hD, ite_false]
          by_cases hBf : f = fB
          · subst f
            rw [hYo] at hO hO' hst
            exact h.chainB hYe hYo hst hO hO'
          · have hfR : f < R.faces.length := by rw [h.len]; exact hf
            refine Relation.EqvGen.rel _ _ ⟨⟨hfR, ?_⟩, ⟨hfR, ?_⟩, rfl, ?_⟩
            · rw [eW, eQ, h.tag f hD hBf]; exact hO
            · rw [eW, eQ, h.tag f hD hBf]; exact hO'
            · show ChainStep _ _ _ B B'; rw [eW, eQ, h.tag f hD hBf]; exact hst
      | side κ c off rev =>
        have hκ := h.sideBlock_key hB'
        have hB'R : Record.WBlockAt Cat K R q (.side κ c off rev) := (h.sideBlock_iff hκ).mpr hB'
        obtain ⟨hf, hO⟩ := hB
        have hfR : f < R.faces.length := by rw [h.len]; exact hf
        have hil : ∀ p, p < Record.itemLen Cat R q ↔ p < Record.itemLen Cat r q := fun p => by rw [h.itemLenEq]
        by_cases hD : f = fD
        · subst f
          simp only [hfw, addChainFwd, ite_true]
          -- the places of the target
          have hjoin : ∀ p : ℕ, p < (W.word Qq).length → ∃ j : ℕ, (∃ b : Bool,
              (runTgt W C 0)[j]? = some (blockLetter W Qq B p, b)) ∧
              (Record.readingSlots Cat r fD)[j]? =
                some (κ, c, if rev then off + Record.itemLen Cat r q - 1 - p else off + p) := by
            intro p hp
            rw [wordLen_itemLen hq'] at hp
            obtain ⟨-, j, b, hx, hsl⟩ := hs p hp
            rw [hC] at hx
            exact ⟨j, ⟨b, hx⟩, hsl⟩
          set ks : ℕ → ℕ := fun p => if hp : p < (W.word Qq).length then Classical.choose (hjoin p hp) else 0 with hks
          have hks1 : ∀ p (hp : p < (W.word Qq).length), ∃ a, (runTgt W C 0)[ks p]? = some (blockLetter W Qq B p, a) :=
            fun p hp => by simp only [hks, dif_pos hp]; exact (Classical.choose_spec (hjoin p hp)).1
          have hks2 : ∀ p (hp : p < (W.word Qq).length), (Record.readingSlots Cat r fD)[ks p]? =
              some (κ, c, if rev then off + Record.itemLen Cat r q - 1 - p else off + p) :=
            fun p hp => by simp only [hks, dif_pos hp]; exact (Classical.choose_spec (hjoin p hp)).2
          rw [hC] at hO
          obtain ⟨D, hD, hDk, hlD⟩ := X.tgtBlock q hq' hshr B ks hO hks1
          refine Relation.EqvGen.trans _ _ _ (h.chainD hE hEmb hlD) (Relation.EqvGen.rel _ _ ⟨⟨hfR, ?_⟩, hB'R, ?_⟩)
          · rw [eW, eQ, hE]; exact hEmb.occAt hD
          · intro p hp
            rw [h.wLetter_content, h.wLetter_side]
            have hp' : p < (W.word Qq).length := by rw [wordLen_itemLen hq']; rw [h.itemLenEq] at hp; exact hp
            obtain ⟨a, ha⟩ := hDk p hp'
            have hsl := hks2 p hp'
            have hlt : ks p < (Record.readingSlots Cat r fD).length := (List.getElem?_eq_some_iff.mp hsl).1
            refine ⟨hfD, ks p, a, ?_, ?_⟩
            · rw [eW, hE, htgtE, List.getElem?_append_left (by simp [hJlen]; exact hlt), List.getElem?_map, ha]
              simp [Record.wLetter, shiftLB, blockLetter_shiftB_add, h.prog]
            · rw [h.slotsD, List.getElem?_append_left hlt, hsl]
        · simp only [hfw, addChainFwd, hD, ite_false]
          refine Relation.EqvGen.rel _ _ ⟨⟨hfR, ?_⟩, hB'R, ?_⟩
          · by_cases hBf : f = fB
            · subst f
              rw [eW, eQ, hYe]
              have := (embeds_tensor_left (W := W) Y Bx).occAt (Q := Qq) (by rw [← hYo]; exact hO)
              simpa [shiftB] using this
            · rw [eW, eQ, h.tag f hD hBf]; exact hO
          · intro p hp
            rw [h.wLetter_content, h.wLetter_side]
            obtain ⟨-, j, b, hx, hsl⟩ := hs p ((hil p).mp hp)
            have hlt : j < (Record.readingSlots Cat r f).length := (List.getElem?_eq_some_iff.mp hsl).1
            refine ⟨hfR, j, b, ?_, ?_⟩
            · rw [eW]
              by_cases hBf : f = fB
              · subst f
                rw [hYe]
                rw [hYo] at hx
                show (runTgt W Y 0 ++ runTgt W Bx (0 + leafCount Y))[j]? = _
                rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]; exact hx
              · rw [h.tag f hD hBf]; exact hx
            · by_cases hBf : f = fB
              · subst f; rw [h.slotsB, List.getElem?_append_left hlt]; exact hsl
              · rw [h.slots f hD hBf]; exact hsl
    | side κ c off rev =>
      cases B' with
      | content f' B' => exact hs.elim
      | side κ' c' off' rev' =>
        have hκ := h.sideBlock_key hB
        have hκ' := h.sideBlock_key hB'
        refine Relation.EqvGen.rel _ _ ⟨(h.sideBlock_iff hκ).mpr hB, (h.sideBlock_iff hκ').mpr hB', ?_⟩
        intro p hp
        rw [h.wLetter_side, h.wLetter_side]
        rw [h.itemLenEq] at hp
        exact (h.sideJoin_iff hκ).mpr (hs p hp)
  -- every new block is chained to the image of its image
  have hbf : ∀ B, Record.WBlockAt Cat K R q B → Record.WChainLinked Cat K R q B (fw (bk B)) := by
    intro B hB
    cases B with
    | content f B =>
      by_cases hD : f = fD
      · subst f
        obtain ⟨-, hO⟩ := hB
        rw [eW, eQ, hE] at hO
        obtain ⟨B₀, hB₀, rfl⟩ := hHD q hq' hold B hO
        simp only [hbk, hfw, addChainBack, addChainFwd, ite_true, unshift_shiftB]
        exact h.chainD hE hEmb (X.backFwd q hq' hshr B₀ hB₀)
      · simp only [hbk, hfw, addChainBack, addChainFwd, hD, ite_false]
        exact Relation.EqvGen.refl _
    | side κ c off rev => exact Relation.EqvGen.refl _
  exact wChainLinked_of_maps Cat K bk fw hstep hbf hB₁ hB₂
    (hr q hq' hshr hold (bk B₁) (bk B₂) (hback B₁ hB₁) (hback B₂ hB₂))

end Chains

end SymPlGH.Paper.Section14Record
