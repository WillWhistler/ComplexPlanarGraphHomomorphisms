module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexAtoms

/-!
# The items of a cleared tree with the atoms they spell (Theorem 14.10, Lemma 14.23, Lemma 14.39)

The clearing of a tree below a stack (`RTree.bare`) writes chains whose items spell atoms of the old contour and
halves of cups (`RTree.bare_TA`). Here every token of the contour of the cleared tree is given with the atoms it
spells (`RTree.ptoks`): an item with its run of atoms (the halves of the cups with the near sides of their stacks,
`PAtom`), a corner or a gap with itself. The tokens are the contour of the cleared tree (`RTree.ptoks_fst`), the
atoms they spell, in turn, are the atoms of the clearing between the atoms of the two sides of the stack
(`RTree.ptoks_atoms`), and every item spells its string (`RTree.ptoks_words`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- The first half of the cup of a stack, with its near sides (none without a stack). -/
def cupHalfA (S : List CAtom) : Option ℕ → List PAtom
  | some P => [.cupA P S]
  | none => []

/-- The second half of the cup of a stack, with its near sides (none without a stack). -/
def cupHalfB (S : List CAtom) : Option ℕ → List PAtom
  | some P => [.cupB P S]
  | none => []

theorem junctionP_eq (S : List CAtom) (acc : Option ℕ) :
    junctionP S acc = cupHalfA S acc ++ .gapM acc :: cupHalfB S acc := by
  cases acc <;> rfl

mutual
/-- **The contour of a cleared tree with the atoms of its tokens**, below a stack with the near sides `S`, the first
item spelling the atoms `L` before its own, the last item the atoms `R` after its own. -/
def RTree.ptoks : List CAtom → List PAtom → List PAtom → Option ℕ → RTree → BState → List (CTok × List PAtom)
  | _, _, _, none, .equality .nil, _ => []
  | _, L, R, some P, .equality .nil, s => [(.item ⟨s.2, some false, P⟩, L), (.item ⟨s.2, some true, P⟩, R)]
  | S, L, R, acc, .equality (.cons t rest), s => RForest.ptoks S L R acc (.cons t rest) s
  | S, L, R, acc, .crossing key p inv c, s =>
    RTree.ptoks (S ++ [.old ⟨key, some false, p⟩ inv]) (L ++ [.old ⟨key, some false, p⟩ inv])
      ([.old ⟨key, some true, p⟩ inv] ++ R) (some (pushNode s.1 acc p inv).1) c ((pushNode s.1 acc p inv).2, s.2)
  | _, _, _, none, .readout key _ z _, _ => [(.item ⟨key, none, z⟩, [.old ⟨key, none, z⟩ false])]
  | _, L, R, some _, .readout key _ z _, s =>
    [(.item ⟨s.2, none, s.1.length + 2⟩, L ++ [.old ⟨key, none, z⟩ false] ++ R)]
  | _, _, _, none, .corner c, _ => [(.corner c, [.corner c])]
  | _, L, R, some P, .corner c, s =>
    [(.item ⟨s.2, some false, P⟩, L), (.corner c, [.corner c]), (.item ⟨s.2, some true, P⟩, R)]

/-- The contour of a cleared forest with the atoms of its tokens. -/
def RForest.ptoks : List CAtom → List PAtom → List PAtom → Option ℕ → RForest → BState → List (CTok × List PAtom)
  | _, _, _, _, .nil, _ => []
  | S, L, R, acc, .cons t .nil, s => RTree.ptoks S L R acc t s
  | S, L, R, acc, .cons t (.cons t' rest), s =>
    RTree.ptoks S L (cupHalfA S acc) acc t s ++
      (.gap acc, [.gapM acc]) :: RForest.ptoks S (cupHalfB S acc) R acc (.cons t' rest) (RTree.bare acc t s).2
end

mutual
/-- **The tokens are the contour of the cleared tree.** -/
theorem RTree.ptoks_fst : ∀ (S : List CAtom) (L R : List PAtom) (acc : Option ℕ) (t : RTree) (s : BState),
    (t.ptoks S L R acc s).map Prod.fst = chainToks (t.bare acc s).1 (t.bareGaps acc s)
  | _, _, _, none, .equality .nil, _ => by simp [RTree.ptoks, RTree.bare, RTree.bareGaps, chainToks, RTree.toks, RForest.toks]
  | _, _, _, some P, .equality .nil, _ => by
    simp [RTree.ptoks, RTree.bare, RTree.bareGaps, chainToks, RTree.toks, RForest.toks]
  | S, L, R, acc, .equality (.cons t rest), s => by
    rw [RTree.ptoks, RForest.ptoks_fst, RTree.bare_equality_cons]
    rfl
  | S, L, R, acc, .crossing key p inv c, s => by
    rw [RTree.ptoks, RTree.ptoks_fst, RTree.bare_crossing]
    rfl
  | _, _, _, none, .readout _ _ _ _, _ => by simp [RTree.ptoks, RTree.bare, RTree.bareGaps, chainToks, RTree.toks]
  | _, _, _, some _, .readout _ _ _ _, _ => by simp [RTree.ptoks, RTree.bare, RTree.bareGaps, chainToks, RTree.toks]
  | _, _, _, none, .corner _, _ => by simp [RTree.ptoks, RTree.bare, RTree.bareGaps, chainToks, RTree.toks]
  | _, _, _, some _, .corner _, _ => by simp [RTree.ptoks, RTree.bare, RTree.bareGaps, chainToks, RTree.toks]

theorem RForest.ptoks_fst : ∀ (S : List CAtom) (L R : List PAtom) (acc : Option ℕ) (cs : RForest) (s : BState),
    (cs.ptoks S L R acc s).map Prod.fst = chainToks (cs.bare acc s).1 (cs.bareGaps acc s)
  | _, _, _, _, .nil, _ => by simp [RForest.ptoks, RForest.bare, RForest.bareGaps, chainToks]
  | S, L, R, acc, .cons t .nil, s => by
    rw [RForest.ptoks, RTree.ptoks_fst, RForest.bare_cons]
    simp [RForest.bare, RForest.bareGaps]
  | S, L, R, acc, .cons t (.cons t' rest), s => by
    rw [RForest.ptoks, RForest.bare_cons]
    simp only [RForest.bareGaps, List.map_append, List.map_cons, RTree.ptoks_fst, RForest.ptoks_fst]
    rw [chainToks_append _ _ _ _ _ (RTree.bare_ne_nil t acc s)
      (RForest.bare_ne_nil _ acc _ (fun h => by cases h)) (RTree.bareGaps_length t acc s)]
end

mutual
/-- **The atoms the tokens spell, in turn**: the atoms `L`, the atoms of the clearing, the atoms `R`. -/
theorem RTree.ptoks_atoms : ∀ (S : List CAtom) (L R : List PAtom) (acc : Option ℕ) (t : RTree) (s : BState),
    (acc = none → L = [] ∧ R = []) →
    (t.ptoks S L R acc s).flatMap Prod.snd = L ++ t.midP S acc s ++ R
  | _, _, _, none, .equality .nil, _, h => by obtain ⟨rfl, rfl⟩ := h rfl; rfl
  | _, _, _, some P, .equality .nil, _, _ => by simp [RTree.ptoks, RTree.midP]
  | S, L, R, acc, .equality (.cons t rest), s, h => by
    rw [RTree.ptoks, RTree.midP]; exact RForest.ptoks_atoms S L R acc (.cons t rest) s (fun h => by cases h) h
  | S, L, R, acc, .crossing key p inv c, s, _ => by
    rw [RTree.ptoks, RTree.midP, RTree.ptoks_atoms _ _ _ _ c _ (fun h => by cases h)]
    simp [List.append_assoc]
  | _, _, _, none, .readout _ _ _ _, _, h => by obtain ⟨rfl, rfl⟩ := h rfl; simp [RTree.ptoks, RTree.midP]
  | _, _, _, some _, .readout _ _ _ _, _, _ => by simp [RTree.ptoks, RTree.midP]
  | _, _, _, none, .corner _, _, h => by obtain ⟨rfl, rfl⟩ := h rfl; simp [RTree.ptoks, RTree.midP]
  | _, _, _, some _, .corner _, _, _ => by simp [RTree.ptoks, RTree.midP]

theorem RForest.ptoks_atoms : ∀ (S : List CAtom) (L R : List PAtom) (acc : Option ℕ) (cs : RForest) (s : BState),
    cs ≠ .nil → (acc = none → L = [] ∧ R = []) →
    (cs.ptoks S L R acc s).flatMap Prod.snd = L ++ cs.midP S acc s ++ R
  | _, _, _, _, .nil, _, hn, _ => absurd rfl hn
  | S, L, R, acc, .cons t .nil, s, _, h => by
    rw [RForest.ptoks, RForest.midP]; exact RTree.ptoks_atoms S L R acc t s h
  | S, L, R, acc, .cons t (.cons t' rest), s, _, h => by
    rw [RForest.ptoks, RForest.midP, List.flatMap_append, List.flatMap_cons,
      RTree.ptoks_atoms S L _ acc t s (fun e => ⟨(h e).1, by subst e; rfl⟩),
      RForest.ptoks_atoms S _ R acc _ _ (fun h => by cases h) (fun e => ⟨by subst e; rfl, (h e).2⟩), junctionP_eq]
    simp [List.append_assoc]
end

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- The string of a list of atoms with stacks. -/
abbrev patomsWord (ws : WordProgram) (A : List PAtom) : Word := atomsWord ws (A.map PAtom.erase)

theorem patomsWord_append (ws : WordProgram) (A B : List PAtom) :
    patomsWord ws (A ++ B) = patomsWord ws A ++ patomsWord ws B := by
  simp [patomsWord, atomsWord_append]

/-- An item token spells its string with letter atoms. -/
def PSpells (ws : WordProgram) (tk : CTok × List PAtom) : Prop :=
  ∀ it, tk.1 = .item it → patomsWord ws tk.2 = itemWordS ws it false ∧ ∀ a ∈ tk.2, a.erase.IsLetter

mutual
/-- **Every item of the cleared tree spells its string.** -/
theorem RTree.ptoks_words : ∀ (t : RTree) (acc : Option ℕ) (s : BState) (W : WordProgram) (S : List CAtom)
    (L R : List PAtom),
    Backward s.1 → t.NodesBelow s.1.length → (∀ P, acc = some P → P < s.1.length) →
    (∃ more, W = (t.bare acc s).2.1 ++ more) → (acc = none → L = [] ∧ R = []) →
    (∀ a ∈ L, a.erase.IsLetter) → (∀ a ∈ R, a.erase.IsLetter) →
    patomsWord W L = WordNode.dualWord (accWord W acc) → patomsWord W R = accWord W acc →
    ∀ tk ∈ t.ptoks S L R acc s, PSpells W tk
  | .equality .nil, none, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [RTree.ptoks]
  | .equality .nil, some P, s, W, S, L, R, _, _, _, _, _, hL, hR, wL, wR => by
    intro tk htk it hit
    simp only [RTree.ptoks, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at htk
    rcases htk with rfl | rfl <;> simp only [CTok.item.injEq] at hit <;> subst hit
    · exact ⟨by simp [itemWordS, crossWord, wL, accWord], hL⟩
    · exact ⟨by simp [itemWordS, crossWord, wR, accWord], hR⟩
  | .equality (.cons t rest), acc, s, W, S, L, R, hB, hn, hacc, hW, hLR, hL, hR, wL, wR => by
    rw [RTree.bare_equality_cons] at hW
    rw [RTree.ptoks]
    exact RForest.ptoks_words (.cons t rest) acc s W S L R (fun h => by cases h) hB hn hacc hW hLR hL hR wL wR
  | .crossing key p inv c, acc, s, W, S, L, R, hB, hn, hacc, hW, _, hL, hR, wL, wR => by
    obtain ⟨hpe, hB₁, hlt, hw, -⟩ := pushNode_spec hB acc inv hn.1 hacc
    have hl : s.1.length ≤ (pushNode s.1 acc p inv).2.length := by obtain ⟨m, hm⟩ := hpe; rw [hm]; simp
    rw [RTree.bare_crossing] at hW
    have hc := RTree.bare_ext c (some (pushNode s.1 acc p inv).1) ((pushNode s.1 acc p inv).2, s.2) hB₁
      (RTree.nodesBelow_mono hl c hn.2) (fun P hP => by cases hP; exact hlt)
    have hW₁ : ∃ more, W = (pushNode s.1 acc p inv).2 ++ more := ext_trans hW hc.2.1
    have hW₀ : ∃ more, W = s.1 ++ more := ext_trans hW₁ hpe
    have ePn : W.word (pushNode s.1 acc p inv).1 = crossWord W p inv ++ accWord W acc := by
      rw [word_ext hW₁ hlt, hw, accWord_ext hW₀ hacc]
      simp [crossWord, word_ext hW₀ hn.1]
    rw [RTree.ptoks]
    refine RTree.ptoks_words c _ _ W _ _ _ hB₁ (RTree.nodesBelow_mono hl c hn.2) (fun P hP => by cases hP; exact hlt)
      hW (fun h => by cases h) ?_ ?_ ?_ ?_
    · intro a ha; simp only [List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · exact hL a ha
      · trivial
    · intro a ha; simp only [List.mem_append, List.mem_singleton] at ha
      rcases ha with rfl | ha
      · trivial
      · exact hR a ha
    · rw [patomsWord_append, wL]; simp [atomsWord, CAtom.word, PAtom.erase, itemWordS, accWord, ePn]
    · rw [patomsWord_append, wR]; simp [atomsWord, CAtom.word, PAtom.erase, itemWordS, accWord, ePn]
  | .readout key k z d, none, s, W, S, L, R, _, _, _, _, _, _, _, _, _ => by
    intro tk htk it hit
    simp only [RTree.ptoks, List.mem_singleton] at htk
    subst htk; simp only [CTok.item.injEq] at hit; subst hit
    exact ⟨by simp [atomsWord, CAtom.word, PAtom.erase, itemWordS], by simp [PAtom.erase, CAtom.IsLetter]⟩
  | .readout key k z d, some P, s, W, S, L, R, hB, hn, hacc, hW, _, hL, hR, wL, wR => by
    have hP := hacc P rfl
    have hz : z < s.1.length := hn
    simp only [RTree.bare] at hW
    have hw := word_absorbNodes s.1 P z false hP hz
    have hW₀ : ∃ more, W = s.1 ++ more := ext_trans hW ⟨absorbNodes s.1 P z false, rfl⟩
    have e : W.word (s.1.length + 2) = WordNode.dualWord (W.word P) ++ W.word z ++ W.word P := by
      rw [word_ext hW (by simp [absorbNodes]), hw, word_ext hW₀ hP, word_ext hW₀ hz]
      simp [crossWord]
    intro tk htk it hit
    simp only [RTree.ptoks, List.mem_singleton] at htk
    subst htk; simp only [CTok.item.injEq] at hit; subst hit
    refine ⟨?_, ?_⟩
    · rw [patomsWord_append, patomsWord_append, wL, wR]
      simp [itemWordS, atomsWord, CAtom.word, PAtom.erase, e, accWord]
    · intro a ha
      simp only [List.mem_append, List.mem_singleton] at ha
      rcases ha with (ha | rfl) | ha
      · exact hL a ha
      · trivial
      · exact hR a ha
  | .corner c, none, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    intro tk htk it hit
    simp only [RTree.ptoks, List.mem_singleton] at htk
    subst htk; simp at hit
  | .corner c, some P, s, W, S, L, R, _, _, _, _, _, hL, hR, wL, wR => by
    intro tk htk it hit
    simp only [RTree.ptoks, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at htk
    rcases htk with rfl | rfl | rfl <;> simp only [CTok.item.injEq, reduceCtorEq] at hit
    · subst hit; exact ⟨by simp [itemWordS, crossWord, wL, accWord], hL⟩
    · subst hit; exact ⟨by simp [itemWordS, crossWord, wR, accWord], hR⟩

theorem RForest.ptoks_words : ∀ (cs : RForest) (acc : Option ℕ) (s : BState) (W : WordProgram) (S : List CAtom)
    (L R : List PAtom),
    cs ≠ .nil → Backward s.1 → cs.NodesBelow s.1.length → (∀ P, acc = some P → P < s.1.length) →
    (∃ more, W = (cs.bare acc s).2.1 ++ more) → (acc = none → L = [] ∧ R = []) →
    (∀ a ∈ L, a.erase.IsLetter) → (∀ a ∈ R, a.erase.IsLetter) →
    patomsWord W L = WordNode.dualWord (accWord W acc) → patomsWord W R = accWord W acc →
    ∀ tk ∈ cs.ptoks S L R acc s, PSpells W tk
  | .nil, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _ => absurd rfl h
  | .cons t .nil, acc, s, W, S, L, R, _, hB, hn, hacc, hW, hLR, hL, hR, wL, wR => by
    rw [RForest.bare_cons] at hW
    simp only [RForest.bare, List.append_nil] at hW
    rw [RForest.ptoks]
    exact RTree.ptoks_words t acc s W S L R hB hn.1 hacc hW hLR hL hR wL wR
  | .cons t (.cons t' rest), acc, s, W, S, L, R, _, hB, hn, hacc, hW, hLR, hL, hR, wL, wR => by
    rw [RForest.bare_cons] at hW
    obtain ⟨hB₁, hm₁, -⟩ := RTree.bare_ext t acc s hB hn.1 hacc
    have hl₁ : s.1.length ≤ (t.bare acc s).2.1.length := by obtain ⟨m, hm⟩ := hm₁; rw [hm]; simp
    have hrest := RForest.bare_ext (.cons t' rest) acc (t.bare acc s).2 hB₁ (RForest.nodesBelow_mono hl₁ _ hn.2)
      (fun P hP => by have := hacc P hP; omega)
    have hWt : ∃ more, W = (t.bare acc s).2.1 ++ more := ext_trans hW hrest.2.1
    have hJ₁ : ∀ a ∈ cupHalfA S acc, a.erase.IsLetter := by
      cases acc <;> simp [cupHalfA, PAtom.erase, CAtom.IsLetter]
    have hJ₂ : ∀ a ∈ cupHalfB S acc, a.erase.IsLetter := by
      cases acc <;> simp [cupHalfB, PAtom.erase, CAtom.IsLetter]
    have wJ₁ : patomsWord W (cupHalfA S acc) = accWord W acc := by
      cases acc <;> simp [cupHalfA, atomsWord, PAtom.erase, CAtom.word, accWord]
    have wJ₂ : patomsWord W (cupHalfB S acc) = WordNode.dualWord (accWord W acc) := by
      cases acc <;> simp [cupHalfB, atomsWord, PAtom.erase, CAtom.word, accWord, WordNode.dualWord]
    intro tk htk
    rw [RForest.ptoks] at htk
    simp only [List.mem_append, List.mem_cons] at htk
    rcases htk with htk | rfl | htk
    · exact RTree.ptoks_words t acc s W S L _ hB hn.1 hacc hWt (fun h => ⟨(hLR h).1, by subst h; rfl⟩) hL hJ₁ wL wJ₁
        tk htk
    · intro it hit; cases hit
    · exact RForest.ptoks_words (.cons t' rest) acc (t.bare acc s).2 W S _ R (fun h => by cases h) hB₁
        (RForest.nodesBelow_mono hl₁ _ hn.2) (fun P hP => by have := hacc P hP; omega) hW
        (fun h => ⟨by subst h; rfl, (hLR h).2⟩) hJ₂ hR wJ₂ wR tk htk
end

end SymPlGH.Paper.Section14Record
