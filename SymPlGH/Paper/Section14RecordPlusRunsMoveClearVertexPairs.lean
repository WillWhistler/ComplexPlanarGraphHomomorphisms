module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexBack

/-!
# The two sides of a new crossing pair off on the old runs (Theorem 14.10, Lemma 14.23, Lemma 14.39)

In the contour of a cleared tree (`RTree.ptoks`) every new crossing has its near and its far side, and the atoms they
spell pair off (`StackCtx`) over the near sides of its stack, which spell the dual of its string
(`RTree.ptoks_cross`). A readout leaf of the cleared tree is an old readout leaf, or a readout leaf that absorbed a
stack: it spells the atoms of the near sides, the old readout and the atoms of the far sides, which pair off, and its
node is `X^∨ Z X` for the string `X` of the stack (`RTree.ptoks_readout`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {Pd : PlusData} (Cat : PlusCatalogue Pd)

/-- **The near side of a new crossing has its far side, and the two pair off.** -/
def CrossPairs (W : WordProgram) (G : CAtom → Prop) (T : List (CTok × List PAtom)) : Prop :=
  ∀ κ P Lc, (.item ⟨κ, some false, P⟩, Lc) ∈ T → ∃ S' Rc, (.item ⟨κ, some true, P⟩, Rc) ∈ T ∧
    StackCtx Cat W S' Lc Rc ∧ atomsWord W S' = WordNode.dualWord (W.word P) ∧ ∀ b ∈ S', G b

/-- **A readout leaf of the cleared contour**: an old one, or one that absorbed a stack with the near sides `S'`,
spelling the near sides, the old readout and the far sides, which pair off, on the node `X^∨ Z X`. -/
def ReadoutSpell (W : WordProgram) (G : CAtom → Prop) (T : List (CTok × List PAtom)) : Prop :=
  ∀ κ z Ch, (.item ⟨κ, none, z⟩, Ch) ∈ T →
    Ch = [.old ⟨κ, none, z⟩ false] ∨
      ∃ S' Lc Rc key z₀ P, Ch = Lc ++ [.old ⟨key, none, z₀⟩ false] ++ Rc ∧ StackCtx Cat W S' Lc Rc ∧
        (∀ b ∈ S', G b) ∧
        atomsWord W S' = WordNode.dualWord (W.word P) ∧ 2 ≤ z ∧
        nodeAt W z = .cat (z - 1) P ∧ nodeAt W (z - 1) = .cat (z - 2) z₀ ∧ nodeAt W (z - 2) = .dual P

theorem CrossPairs.append {W : WordProgram} {G : CAtom → Prop} {A B : List (CTok × List PAtom)}
    (hA : CrossPairs Cat W G A) (hB : CrossPairs Cat W G B) : CrossPairs Cat W G (A ++ B) := by
  intro κ P Lc h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨S', Rc, h₁, h₂⟩ := hA κ P Lc h
    exact ⟨S', Rc, List.mem_append_left _ h₁, h₂⟩
  · obtain ⟨S', Rc, h₁, h₂⟩ := hB κ P Lc h
    exact ⟨S', Rc, List.mem_append_right _ h₁, h₂⟩

theorem ReadoutSpell.append {W : WordProgram} {G : CAtom → Prop} {A B : List (CTok × List PAtom)}
    (hA : ReadoutSpell Cat W G A) (hB : ReadoutSpell Cat W G B) : ReadoutSpell Cat W G (A ++ B) := by
  intro κ z Ch h
  rcases List.mem_append.mp h with h | h
  · exact hA κ z Ch h
  · exact hB κ z Ch h

theorem nodeAt_ext {W V : WordProgram} (h : ∃ more, W = V ++ more) {p : ℕ} (hp : p < V.length) :
    nodeAt W p = nodeAt V p := by
  obtain ⟨more, rfl⟩ := h
  simp [nodeAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hp]

mutual
/-- **The new crossings of a cleared tree pair off, and so do its readout leaves.** -/
theorem RTree.ptoks_pairs : ∀ (t : RTree) (acc : Option ℕ) (s : BState) (W : WordProgram) (S : List CAtom)
    (L R : List PAtom),
    Backward s.1 → t.NodesBelow s.1.length → (∀ P, acc = some P → P < s.1.length) →
    (∃ more, W = (t.bare acc s).2.1 ++ more) → (acc = none → L = [] ∧ R = []) →
    atomsWord W S = WordNode.dualWord (accWord W acc) → StackCtx Cat W S L R →
    ∀ G : CAtom → Prop, (∀ b ∈ S, G b) → (∀ b ∈ t.oatoms, b.IsNear → G b) →
    CrossPairs Cat W G (t.ptoks S L R acc s) ∧ ReadoutSpell Cat W G (t.ptoks S L R acc s)
  | .equality .nil, none, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    refine ⟨?_, ?_⟩ <;> intro _ _ _ h <;> simp [RTree.ptoks] at h
  | .equality .nil, some P, s, W, S, L, R, _, _, _, _, _, wS, hc, G, hSG, _ => by
    refine ⟨?_, ?_⟩
    · intro κ Q Lc h
      simp only [RTree.ptoks, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Prod.mk.injEq,
        CTok.item.injEq, RItem.mk.injEq] at h
      rcases h with ⟨⟨rfl, -, rfl⟩, rfl⟩ | h'
      · exact ⟨S, R, by simp [RTree.ptoks], hc, by simpa [accWord] using wS, hSG⟩
      · simp at h'
    · intro κ z Ch h
      simp [RTree.ptoks] at h
  | .equality (.cons t rest), acc, s, W, S, L, R, hB, hn, hacc, hW, hLR, wS, hc, G, hSG, hTG => by
    rw [RTree.bare_equality_cons] at hW
    rw [RTree.ptoks]
    exact RForest.ptoks_pairs (.cons t rest) acc s W S L R (fun h => by cases h) hB hn hacc hW hLR wS hc G hSG
      (fun b hb => hTG b (by rw [RTree.oatoms]; exact hb))
  | .crossing key p inv c, acc, s, W, S, L, R, hB, hn, hacc, hW, _, wS, hc, G, hSG, hTG => by
    obtain ⟨hpe, hB₁, hlt, hw, -⟩ := pushNode_spec hB acc inv hn.1 hacc
    have hl : s.1.length ≤ (pushNode s.1 acc p inv).2.length := by obtain ⟨m, hm⟩ := hpe; rw [hm]; simp
    rw [RTree.bare_crossing] at hW
    have hcx := RTree.bare_ext c (some (pushNode s.1 acc p inv).1) ((pushNode s.1 acc p inv).2, s.2) hB₁
      (RTree.nodesBelow_mono hl c hn.2) (fun P hP => by cases hP; exact hlt)
    have hW₁ : ∃ more, W = (pushNode s.1 acc p inv).2 ++ more := ext_trans hW hcx.2.1
    have hW₀ : ∃ more, W = s.1 ++ more := ext_trans hW₁ hpe
    have ePn : W.word (pushNode s.1 acc p inv).1 = crossWord W p inv ++ accWord W acc := by
      rw [word_ext hW₁ hlt, hw, accWord_ext hW₀ hacc]
      simp [crossWord, word_ext hW₀ hn.1]
    rw [RTree.ptoks]
    refine RTree.ptoks_pairs c _ _ W _ _ _ hB₁ (RTree.nodesBelow_mono hl c hn.2) (fun P hP => by cases hP; exact hlt)
      hW (fun h => by cases h) ?_ (hc.cross key p inv) G ?_ ?_
    · rw [atomsWord_append, wS]
      simp only [accWord, ePn, WordNode.dualWord_append, atomsWord, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, CAtom.word, itemWordS_near]
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hSG b hb
      · simp only [List.mem_singleton] at hb; subst hb
        exact hTG _ (by simp [RTree.oatoms]) rfl
    · intro b hb hn'
      exact hTG b (by simp [RTree.oatoms, hb]) hn'
  | .readout key k z d, none, s, W, S, L, R, _, _, _, _, _, _, _, _, _, _ => by
    refine ⟨?_, ?_⟩
    · intro κ Q Lc h; simp [RTree.ptoks] at h
    · intro κ z' Ch h
      simp only [RTree.ptoks, List.mem_singleton, Prod.mk.injEq, CTok.item.injEq, RItem.mk.injEq] at h
      obtain ⟨⟨rfl, -, rfl⟩, rfl⟩ := h
      exact .inl rfl
  | .readout key k z d, some P, s, W, S, L, R, hB, hn, hacc, hW, _, wS, hc, G, hSG, _ => by
    have hP := hacc P rfl
    have hz : z < s.1.length := hn
    simp only [RTree.bare] at hW
    have hW₀ : ∃ more, W = s.1 ++ more := ext_trans hW ⟨absorbNodes s.1 P z false, rfl⟩
    refine ⟨?_, ?_⟩
    · intro κ Q Lc h; simp [RTree.ptoks] at h
    · intro κ z' Ch h
      simp only [RTree.ptoks, List.mem_singleton, Prod.mk.injEq, CTok.item.injEq, RItem.mk.injEq] at h
      obtain ⟨⟨rfl, -, rfl⟩, rfl⟩ := h
      refine .inr ⟨S, L, R, key, z, P, rfl, hc, hSG, by simpa [accWord] using wS, by omega, ?_, ?_, ?_⟩
      · rw [nodeAt_ext hW (by simp [absorbNodes])]
        simp [nodeAt, absorbNodes, List.getD_eq_getElem?_getD, List.getElem?_append_right]
      · rw [show s.1.length + 2 - 1 = s.1.length + 1 by omega, nodeAt_ext hW (by simp [absorbNodes])]
        simp [nodeAt, absorbNodes, List.getD_eq_getElem?_getD, List.getElem?_append_right]
      · rw [show s.1.length + 2 - 2 = s.1.length by omega, nodeAt_ext hW (by simp [absorbNodes])]
        simp [nodeAt, absorbNodes, List.getD_eq_getElem?_getD, List.getElem?_append_right]
  | .corner c, none, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    refine ⟨?_, ?_⟩ <;> intro _ _ _ h <;> simp [RTree.ptoks] at h
  | .corner c, some P, s, W, S, L, R, _, _, _, _, _, wS, hc, G, hSG, _ => by
    refine ⟨?_, ?_⟩
    · intro κ Q Lc h
      simp only [RTree.ptoks, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Prod.mk.injEq,
        CTok.item.injEq, RItem.mk.injEq, reduceCtorEq, false_and] at h
      rcases h with ⟨⟨rfl, -, rfl⟩, rfl⟩ | h'
      · exact ⟨S, R, by simp [RTree.ptoks], hc, by simpa [accWord] using wS, hSG⟩
      · simp at h'
    · intro κ z Ch h
      simp [RTree.ptoks] at h

theorem RForest.ptoks_pairs : ∀ (cs : RForest) (acc : Option ℕ) (s : BState) (W : WordProgram) (S : List CAtom)
    (L R : List PAtom),
    cs ≠ .nil → Backward s.1 → cs.NodesBelow s.1.length → (∀ P, acc = some P → P < s.1.length) →
    (∃ more, W = (cs.bare acc s).2.1 ++ more) → (acc = none → L = [] ∧ R = []) →
    atomsWord W S = WordNode.dualWord (accWord W acc) → StackCtx Cat W S L R →
    ∀ G : CAtom → Prop, (∀ b ∈ S, G b) → (∀ b ∈ cs.oatoms, b.IsNear → G b) →
    CrossPairs Cat W G (cs.ptoks S L R acc s) ∧ ReadoutSpell Cat W G (cs.ptoks S L R acc s)
  | .nil, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _ => absurd rfl h
  | .cons t .nil, acc, s, W, S, L, R, _, hB, hn, hacc, hW, hLR, wS, hc, G, hSG, hTG => by
    rw [RForest.bare_cons] at hW
    simp only [RForest.bare, List.append_nil] at hW
    rw [RForest.ptoks]
    exact RTree.ptoks_pairs t acc s W S L R hB hn.1 hacc hW hLR wS hc G hSG
      (fun b hb => hTG b (by simp [RForest.oatoms, hb]))
  | .cons t (.cons t' rest), acc, s, W, S, L, R, _, hB, hn, hacc, hW, hLR, wS, hc, G, hSG, hTG => by
    rw [RForest.bare_cons] at hW
    obtain ⟨hB₁, hm₁, -⟩ := RTree.bare_ext t acc s hB hn.1 hacc
    have hl₁ : s.1.length ≤ (t.bare acc s).2.1.length := by obtain ⟨m, hm⟩ := hm₁; rw [hm]; simp
    have hrest := RForest.bare_ext (.cons t' rest) acc (t.bare acc s).2 hB₁ (RForest.nodesBelow_mono hl₁ _ hn.2)
      (fun P hP => by have := hacc P hP; omega)
    have hWt : ∃ more, W = (t.bare acc s).2.1 ++ more := ext_trans hW hrest.2.1
    have hW₀ : ∃ more, W = s.1 ++ more := ext_trans hWt hm₁
    have hcA : StackCtx Cat W S L (cupHalfA S acc) := by
      cases acc with
      | none =>
        have h0 : atomsFlen Cat W S = 0 := by rw [atomsFlen, wS]; simp [accWord, WordNode.dualWord, PlusCatalogue.flatW]
        obtain ⟨rfl, rfl⟩ := hLR rfl
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [h0, cupHalfA, patomsFlen_nil]
      | some Q => exact hc.halfA (by rw [wS, accWord, word_ext hW₀ (hacc Q rfl)])
    have hcB : StackCtx Cat W S (cupHalfB S acc) R := by
      cases acc with
      | none =>
        have h0 : atomsFlen Cat W S = 0 := by rw [atomsFlen, wS]; simp [accWord, WordNode.dualWord, PlusCatalogue.flatW]
        obtain ⟨rfl, rfl⟩ := hLR rfl
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [h0, cupHalfB, patomsFlen_nil]
      | some Q => exact hc.halfB (by rw [wS, accWord, word_ext hW₀ (hacc Q rfl)])
    have wS₁ : atomsWord W S = WordNode.dualWord (accWord W acc) := wS
    obtain ⟨a₁, a₂⟩ := RTree.ptoks_pairs t acc s W S L _ hB hn.1 hacc hWt (fun h => ⟨(hLR h).1, by subst h; rfl⟩)
      wS₁ hcA G hSG (fun b hb => hTG b (by simp [RForest.oatoms, hb]))
    obtain ⟨b₁, b₂⟩ := RForest.ptoks_pairs (.cons t' rest) acc (t.bare acc s).2 W S _ R (fun h => by cases h) hB₁
      (RForest.nodesBelow_mono hl₁ _ hn.2) (fun P hP => by have := hacc P hP; omega) hW
      (fun h => ⟨by subst h; rfl, (hLR h).2⟩) wS hcB G hSG
      (fun b hb => hTG b (by rw [RForest.oatoms, List.mem_append]; exact .inr hb))
    rw [RForest.ptoks]
    have g₁ : CrossPairs Cat W G [(CTok.gap acc, [PAtom.gapM acc])] := by intro _ _ _ h; simp at h
    have g₂ : ReadoutSpell Cat W G [(CTok.gap acc, [PAtom.gapM acc])] := by intro _ _ _ h; simp at h
    rw [← List.singleton_append]
    exact ⟨(a₁.append Cat (g₁.append Cat b₁)), (a₂.append Cat (g₂.append Cat b₂))⟩
end

end SymPlGH.Paper.Section14Record
