module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexCrossBack
public import SymPlGH.Paper.Section14RecordPlusRunsMoveTreeData

/-!
# The readout leaves of the chains of a clearing (Theorem 14.10, Lemma 14.23, Lemma 14.39)

Every readout leaf of the chains of the clearing of a tree has its token in the contour with the atoms
(`RTree.ptoks_readouts`): an old readout leaf of the tree, spelling itself; or a readout leaf that absorbed the stack,
spelling the near sides, an old readout leaf with one absorbed crossing less, and the far sides. The bends of a
readout leaf read from a letter `off` are those read from `0` moved by `off` (`readoutPairs_off`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **A readout leaf of the chains with its token**: an old readout leaf spelling itself, or one that absorbed the
stack `X` (with the near sides `S'`) around an old readout leaf with one absorbed crossing less, spelling the near
sides, the old readout and the far sides, which pair off, on the node `X^∨ Z X`. -/
def ReadoutTok {Pd : PlusData} (Cat : PlusCatalogue Pd) (W : WordProgram) (G : CAtom → Prop)
    (T : List (CTok × List PAtom)) (old : List (ℕ × ℕ × ℕ)) (e : ℕ × ℕ × ℕ) : Prop :=
  ∃ Ch, (CTok.item ⟨e.1, none, e.2.1⟩, Ch) ∈ T ∧
    ((Ch = [.old ⟨e.1, none, e.2.1⟩ false] ∧ e ∈ old) ∨
      ∃ S' Lc Rc key z₀ P, Ch = Lc ++ [.old ⟨key, none, z₀⟩ false] ++ Rc ∧ StackCtx Cat W S' Lc Rc ∧
        (∀ b ∈ S', G b) ∧ atomsWord W S' = WordNode.dualWord (W.word P) ∧ 2 ≤ e.2.1 ∧
        nodeAt W e.2.1 = .cat (e.2.1 - 1) P ∧ nodeAt W (e.2.1 - 1) = .cat (e.2.1 - 2) z₀ ∧
        nodeAt W (e.2.1 - 2) = .dual P ∧ 1 ≤ e.2.2 ∧ (key, z₀, e.2.2 - 1) ∈ old)

theorem ReadoutTok.mono {Pd : PlusData} {Cat : PlusCatalogue Pd} {W : WordProgram} {G : CAtom → Prop}
    {T T' : List (CTok × List PAtom)} {old old' : List (ℕ × ℕ × ℕ)} {e : ℕ × ℕ × ℕ}
    (h : ReadoutTok Cat W G T old e) (hT : ∀ a ∈ T, a ∈ T') (ho : ∀ a ∈ old, a ∈ old') :
    ReadoutTok Cat W G T' old' e := by
  obtain ⟨Ch, h₁, h₂ | ⟨S', Lc, Rc, key, z₀, P, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩⟩ := h
  · exact ⟨Ch, hT _ h₁, .inl ⟨h₂.1, ho _ h₂.2⟩⟩
  · exact ⟨Ch, hT _ h₁, .inr ⟨S', Lc, Rc, key, z₀, P, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, ho _ h₁₂⟩⟩

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) in
mutual
/-- **Every readout leaf of the chains has its token.** -/
theorem RTree.ptoks_readouts : ∀ (t : RTree) (acc : Option ℕ) (s : BState) (W : WordProgram) (S : List CAtom)
    (L R : List PAtom),
    Backward s.1 → t.NodesBelow s.1.length → (∀ P, acc = some P → P < s.1.length) →
    (∃ more, W = (t.bare acc s).2.1 ++ more) → (acc = none → L = [] ∧ R = []) →
    atomsWord W S = WordNode.dualWord (accWord W acc) → StackCtx Cat W S L R →
    ∀ G : CAtom → Prop, (∀ b ∈ S, G b) → (∀ b ∈ t.oatoms, b.IsNear → G b) →
    ∀ e ∈ (t.bare acc s).1.flatMap RTree.readoutsKND, ReadoutTok Cat W G (t.ptoks S L R acc s) t.readoutsKND e
  | .equality .nil, none, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    simp [RTree.bare, RTree.readoutsKND, RForest.readoutsKND]
  | .equality .nil, some P, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    simp [RTree.bare, RTree.readoutsKND, RForest.readoutsKND]
  | .equality (.cons t rest), acc, s, W, S, L, R, hB, hn, hacc, hW, hLR, wS, hc, G, hSG, hTG => by
    intro e he
    rw [RTree.bare_equality_cons] at hW he
    rw [RTree.ptoks, RTree.readoutsKND]
    exact RForest.ptoks_readouts (.cons t rest) acc s W S L R (fun h => by cases h) hB hn hacc hW hLR wS hc G hSG
      (fun b hb => hTG b (by rw [RTree.oatoms]; exact hb)) e he
  | .crossing key p inv c, acc, s, W, S, L, R, hB, hn, hacc, hW, _, wS, hc, G, hSG, hTG => by
    intro e he
    obtain ⟨hpe, hB₁, hlt, hw, -⟩ := pushNode_spec hB acc inv hn.1 hacc
    have hl : s.1.length ≤ (pushNode s.1 acc p inv).2.length := by obtain ⟨m, hm⟩ := hpe; rw [hm]; simp
    rw [RTree.bare_crossing] at hW he
    have hcx := RTree.bare_ext c (some (pushNode s.1 acc p inv).1) ((pushNode s.1 acc p inv).2, s.2) hB₁
      (RTree.nodesBelow_mono hl c hn.2) (fun P hP => by cases hP; exact hlt)
    have hW₁ : ∃ more, W = (pushNode s.1 acc p inv).2 ++ more := ext_trans hW hcx.2.1
    have hW₀ : ∃ more, W = s.1 ++ more := ext_trans hW₁ hpe
    have ePn : W.word (pushNode s.1 acc p inv).1 = crossWord W p inv ++ accWord W acc := by
      rw [word_ext hW₁ hlt, hw, accWord_ext hW₀ hacc]
      simp [crossWord, word_ext hW₀ hn.1]
    rw [RTree.ptoks, RTree.readoutsKND]
    refine RTree.ptoks_readouts c _ _ W _ _ _ hB₁ (RTree.nodesBelow_mono hl c hn.2)
      (fun P hP => by cases hP; exact hlt) hW (fun h => by cases h) ?_ (hc.cross key p inv) G ?_ ?_ e he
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
    intro e he
    simp only [RTree.bare, List.flatMap_cons, List.flatMap_nil, List.append_nil, RTree.readoutsKND,
      List.mem_singleton] at he
    subst he
    exact ⟨_, by simp [RTree.ptoks], .inl ⟨rfl, by simp [RTree.readoutsKND]⟩⟩
  | .readout key k z d, some P, s, W, S, L, R, hB, hn, hacc, hW, _, wS, hc, G, hSG, _ => by
    intro e he
    have hP := hacc P rfl
    simp only [RTree.bare] at hW
    simp only [RTree.bare, List.flatMap_cons, List.flatMap_nil, List.append_nil, RTree.readoutsKND,
      List.mem_singleton] at he
    subst he
    refine ⟨_, by simp [RTree.ptoks], .inr ⟨S, L, R, key, z, P, rfl, hc, hSG, by simpa [accWord] using wS,
      by simp, ?_, ?_, ?_, by simp, by simp [RTree.readoutsKND]⟩⟩
    · show nodeAt W (s.1.length + 2) = _
      rw [nodeAt_ext hW (by simp [absorbNodes])]
      simp [nodeAt, absorbNodes, List.getD_eq_getElem?_getD]
    · show nodeAt W (s.1.length + 2 - 1) = _
      rw [show s.1.length + 2 - 1 = s.1.length + 1 by omega, nodeAt_ext hW (by simp [absorbNodes])]
      simp [nodeAt, absorbNodes, List.getD_eq_getElem?_getD]
    · show nodeAt W (s.1.length + 2 - 2) = _
      rw [show s.1.length + 2 - 2 = s.1.length by omega, nodeAt_ext hW (by simp [absorbNodes])]
      simp [nodeAt, absorbNodes, List.getD_eq_getElem?_getD]
  | .corner _, none, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [RTree.bare, RTree.readoutsKND]
  | .corner _, some P, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [RTree.bare, RTree.readoutsKND]

theorem RForest.ptoks_readouts : ∀ (cs : RForest) (acc : Option ℕ) (s : BState) (W : WordProgram) (S : List CAtom)
    (L R : List PAtom),
    cs ≠ .nil → Backward s.1 → cs.NodesBelow s.1.length → (∀ P, acc = some P → P < s.1.length) →
    (∃ more, W = (cs.bare acc s).2.1 ++ more) → (acc = none → L = [] ∧ R = []) →
    atomsWord W S = WordNode.dualWord (accWord W acc) → StackCtx Cat W S L R →
    ∀ G : CAtom → Prop, (∀ b ∈ S, G b) → (∀ b ∈ cs.oatoms, b.IsNear → G b) →
    ∀ e ∈ (cs.bare acc s).1.flatMap RTree.readoutsKND, ReadoutTok Cat W G (cs.ptoks S L R acc s) cs.readoutsKND e
  | .nil, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _ => absurd rfl h
  | .cons t .nil, acc, s, W, S, L, R, _, hB, hn, hacc, hW, hLR, wS, hc, G, hSG, hTG => by
    intro e he
    rw [RForest.bare_cons] at hW he
    simp only [RForest.bare, List.append_nil] at hW he
    rw [RForest.ptoks]
    exact (RTree.ptoks_readouts t acc s W S L R hB hn.1 hacc hW hLR wS hc G hSG
      (fun b hb => hTG b (by simp [RForest.oatoms, hb])) e he).mono (fun a ha => ha)
      (fun a ha => by simp [RForest.readoutsKND, ha])
  | .cons t (.cons t' rest), acc, s, W, S, L, R, _, hB, hn, hacc, hW, hLR, wS, hc, G, hSG, hTG => by
    intro e he
    rw [RForest.bare_cons] at hW he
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
    rw [List.flatMap_append, List.mem_append] at he
    rw [RForest.ptoks]
    rcases he with he | he
    · exact (RTree.ptoks_readouts t acc s W S L _ hB hn.1 hacc hWt (fun h => ⟨(hLR h).1, by subst h; rfl⟩) wS hcA
        G hSG (fun b hb => hTG b (by simp [RForest.oatoms, hb])) e he).mono
        (fun a ha => List.mem_append_left _ ha) (fun a ha => by simp [RForest.readoutsKND, ha])
    · exact (RForest.ptoks_readouts (.cons t' rest) acc (t.bare acc s).2 W S _ R (fun h => by cases h) hB₁
        (RForest.nodesBelow_mono hl₁ _ hn.2) (fun P hP => by have := hacc P hP; omega) hW
        (fun h => ⟨by subst h; rfl, (hLR h).2⟩) wS hcB G hSG
        (fun b hb => hTG b (by rw [RForest.oatoms, List.mem_append]; exact .inr hb)) e he).mono
        (fun a ha => List.mem_append_right _ (List.mem_cons_of_mem _ ha))
        (fun a ha => by
          simp only [RForest.readoutsKND, List.mem_append] at ha ⊢
          exact .inr ha)
end

/-! ## The bends of a readout leaf -/

section Pairs

variable {Pd : PlusData} (Cat : PlusCatalogue Pd)

/-- **The bends read from the letter `off` are those read from `0`, moved.** -/
theorem readoutPairs_off (r : Record) : ∀ (d p off : ℕ),
    Record.readoutPairs Cat r p d off = (Record.readoutPairs Cat r p d 0).map fun ij => (off + ij.1, off + ij.2)
  | 0, _, _ => by simp [Record.readoutPairs]
  | d + 1, p, off => by
    simp only [Record.readoutPairs]
    split
    · split
      · rename_i l x _ dx z _
        rw [readoutPairs_off r d z (off + _), readoutPairs_off r d z (0 + _)]
        simp only [List.map_append, List.map_map, Function.comp_def, Nat.zero_add]
        congr 1
        · refine List.map_congr_left fun i hi => ?_
          simp only [List.mem_range] at hi
          simp only [Prod.mk.injEq, true_and]
          omega
        · refine List.map_congr_left fun ij _ => ?_
          simp only [Prod.mk.injEq]
          omega
      · rfl
    · rfl

/-- The bends depend only on the program. -/
theorem readoutPairs_congr {r r' : Record} (h : r'.program = r.program) :
    Record.readoutPairs Cat r' = Record.readoutPairs Cat r := by
  funext p d off
  induction d generalizing p off with
  | zero => rfl
  | succ d ih =>
    simp only [Record.readoutPairs, Record.itemLen, h, ih]

/-- **The bends of a readout leaf that absorbed a stack** `X` around the readout `Z`: the letters of `X^∨` bent to
those of `X`, then the bends of `Z` moved past `X^∨`. -/
theorem readoutPairs_absorb (r : Record) {z z₀ P d : ℕ} (h₁ : nodeAt r.program z = .cat (z - 1) P)
    (h₂ : nodeAt r.program (z - 1) = .cat (z - 2) z₀) :
    Record.readoutPairs Cat r z (d + 1) 0 =
      ((List.range (Record.itemLen Cat r P)).map fun i =>
        (i, Record.itemLen Cat r (z - 2) + Record.itemLen Cat r z₀ + Record.itemLen Cat r P - 1 - i)) ++
      (Record.readoutPairs Cat r z₀ d 0).map fun ij =>
        (Record.itemLen Cat r (z - 2) + ij.1, Record.itemLen Cat r (z - 2) + ij.2) := by
  rw [Record.readoutPairs, h₁]
  simp only
  rw [h₂]
  simp only [Nat.zero_add]
  rw [readoutPairs_off]

end Pairs


end SymPlGH.Paper.Section14Record
