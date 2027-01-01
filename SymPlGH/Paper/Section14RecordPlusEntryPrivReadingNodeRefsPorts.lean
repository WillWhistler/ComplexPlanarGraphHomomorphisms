module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingNodeRefsKit
public import SymPlGH.Paper.Section14RecordPlusCupPorts
public import SymPlGH.Paper.Section14RecordPlusRunsChainResidual

/-!
# The nodes read by the oracle table of `D⁺` (Section 14.10, Lemma 14.47; proof of Lemma 14.23)

The ports of the cups and caps of `D⁺` stand below the duals (`Record.plusWith_cupsLow`): at a flattened node, the
empty node or the leaf of a letter of the catalogue. A leaf of a letter is a literal letter node of one letter
(`plusProgram_getD_letter`), so a cup or a cap on it reads its leaf of its own. Hence the oracle table of `D⁺` at a word
node reads only nodes of the decorated program of the strings, the empty node, or the leaf of its own of the word node
(`refsSat_wordTurnAt_plus`); and the words of these nodes are read alike as soon as the starts of their letters are
found (`refsSat_refWordAgrees_plus`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

theorem cupsBelow_of_mem_wordNodes {n : ℕ} {S : CouponSignature n} (mc m : ℕ) :
    ∀ (c : CExpr S) (off o : ℕ), CupsBelow mc m c → ∀ e ∈ wordNodesFrom c off o,
      (∀ q, e.2.2 = .cup q → q.1 < mc) ∧ ∀ q, e.2.2 = .cap q → q.1 < mc
  | .comp f g, off, o, h, e, he => by
      rcases List.mem_append.mp he with he | he
      · exact cupsBelow_of_mem_wordNodes mc m f _ _ h.1 e he
      · exact cupsBelow_of_mem_wordNodes mc m g _ _ h.2 e he
  | .tensor f g, off, o, h, e, he => by
      rcases List.mem_append.mp he with he | he
      · exact cupsBelow_of_mem_wordNodes mc m f _ _ h.1 e he
      · exact cupsBelow_of_mem_wordNodes mc m g _ _ h.2 e he
  | .table _ _ _, _, _, _, e, he => by
      rw [List.mem_singleton.mp he]; simp
  | .identity _, _, _, _, e, he => by
      rw [List.mem_singleton.mp he]; simp
  | .cup w, _, _, h, e, he => by
      rw [List.mem_singleton.mp he]
      refine ⟨fun q hq => ?_, fun q hq => ?_⟩ <;> simp only [CExpr.cup.injEq, reduceCtorEq] at hq
      subst hq; exact h
  | .cap w, _, _, h, e, he => by
      rw [List.mem_singleton.mp he]
      refine ⟨fun q hq => ?_, fun q hq => ?_⟩ <;> simp only [CExpr.cap.injEq, reduceCtorEq] at hq
      subst hq; exact h
  | .occ _, _, _, _, e, he => absurd he List.not_mem_nil
  | .read _, _, _, _, e, he => absurd he List.not_mem_nil
  | .select _, _, _, _, e, he => absurd he List.not_mem_nil

section Plus

variable {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word) (K : RecordKit) (r : Record)

/-- **The nodes between the empty node and the duals are the letters of the catalogue.** -/
theorem plusProgram_getD_letter (ws : WordProgram) {q : ℕ} (h0 : Cat.n0 ws < q) (h1 : q < Cat.n1 ws) :
    ∃ c o, (Cat.plusProgram ws).getD q .empty = .letter c o := by
  obtain ⟨i, rfl⟩ : ∃ i, q = (Cat.flat ws ++ [WordNode.empty]).length + i :=
    ⟨q - (Cat.n0 ws + 1), by simp only [List.length_append, List.length_singleton, PlusCatalogue.n0] at h0 ⊢; omega⟩
  have hi : i < Cat.letters.length := by
    simp only [PlusCatalogue.n1, PlusCatalogue.n0, List.length_append, List.length_singleton] at h1; omega
  refine ⟨(Cat.letters[i]'hi).1, (Cat.letters[i]'hi).2, ?_⟩
  obtain ⟨rest, e⟩ : ∃ rest, Cat.plusProgram ws = (Cat.flat ws ++ [WordNode.empty]) ++
      (Cat.letters.map (fun a : Letter => WordNode.letter a.1 a.2) ++ rest) :=
    ⟨List.map WordNode.dual (List.range (Cat.n1 ws)) ++ (List.flatMap (Cat.catNodes ws) (List.range (Cat.n1 ws)) ++
        List.flatMap (Cat.transNodes ws) (List.range (Cat.n1 ws))),
      by simp [PlusCatalogue.plusProgram, PlusCatalogue.plusProgram0, List.append_assoc]⟩
  rw [e, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simpa using hi), List.getElem?_map, List.getElem?_eq_getElem hi]
  rfl

/-- **A cup or a cap on a port below the duals reads a node of the strings, the empty node or its leaf of its
own.** -/
theorem segNode_low {base off : ℕ} {q : ℕ × Bool} (hq : q.1 < Cat.n1 r.program) :
    segNode (Cat.plusProgram r.program) base off q = base + off ∨
      segNode (Cat.plusProgram r.program) base off q < Cat.n0 r.program ∨
      segNode (Cat.plusProgram r.program) base off q = Cat.n0 r.program := by
  unfold segNode
  split_ifs with h
  · exact Or.inl rfl
  · rcases Nat.lt_trichotomy q.1 (Cat.n0 r.program) with hl | he | hg
    · exact Or.inr (Or.inl hl)
    · exact Or.inr (Or.inr he)
    · exfalso
      obtain ⟨c, o, hg'⟩ := plusProgram_getD_letter Cat r.program hg hq
      apply h
      refine ⟨?_, word_letter_len _ hg'⟩
      unfold isLitNode
      rw [hg']

/-- **The oracle table of `D⁺` at a word node reads only nodes of the strings, the empty node or the leaf of its own
of the word node.** -/
theorem refsSat_wordTurnAt_plus (hwt : r.WellTyped K) (hcov : r.Covered Cat K) {e : ℕ × ℕ × CExpr P.R.signature}
    (he : e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0) (base : ℕ) :
    RefsSat (fun j => j < Cat.n0 r.program ∨ j = base + e.1 ∨ j = Cat.n0 r.program)
      (wordTurnAt (Cat.plusProgram r.program) Cat.transLabel base e.1 e.2.2 : DecoSel P.R ℕ) := by
  have hC := Record.plusWith_cupsLow Cat (Record.runStarts Cat K r) K r hwt hcov
  obtain ⟨hcup, hcap⟩ := cupsBelow_of_mem_wordNodes _ _ _ 0 0 hC e he
  have hs : ∀ q : ℕ × Bool, q.1 < Cat.n1 r.program → ∀ b,
      RefsSat (fun j => j < Cat.n0 r.program ∨ j = base + e.1 ∨ j = Cat.n0 r.program)
        (cupSegs [(segNode (Cat.plusProgram r.program) base e.1 q, b, e.1)] : DecoSel P.R ℕ) := by
    intro q hq b
    have h := segNode_low Cat r (base := base) (off := e.1) hq
    unfold cupSegs
    refine refsSat_catAll _ _ ?_
    simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl) <;> exact (h.elim (fun h => Or.inr (Or.inl h)) fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h)))
  obtain ⟨k, o, N⟩ := e
  cases N with
  | cup q => exact hs q (hcup q rfl) _
  | cap q => exact hs q (hcap q rfl) _
  | table l s t =>
      simp only [wordTurnAt]
      split_ifs
      · exact Or.inr (Or.inl rfl)
      · trivial
  | _ => trivial

/-- **The letters of the words of the strings carry the labels of the starts of their letter nodes**: a letter of
the word of a node of the strings carries the label of the start found for a letter node of the flattened program. -/
theorem label_word_plusP0R_flatNode (hf : ∀ ws, Cat.flat ws = flatD wl ws) {j : ℕ} (hj : j < Cat.n0 r.program)
    {t : DecoLetter} (ht : t ∈ (Record.plusP0R Cat wl K r).word j) :
    ∃ X < Cat.n0 r.program, Record.isLetterNode Cat K r X = true ∧
      t.2.1 = (Record.startLabel Cat K r ((Record.startSeed Cat K r X).getD (0, 0)), 0) := by
  have hn0 : Cat.n0 r.program = (decoFlat wl (Record.plusLab Cat wl K r) r.program).length := by
    rw [length_decoFlat_flatD, ← hf]; rfl
  have hj' : j < (decoFlat wl (Record.plusLab Cat wl K r) r.program).length := by rw [← hn0]; exact hj
  unfold Record.plusP0R Record.plusDecoProgram plusDeco at ht
  rw [List.append_assoc, DecoProgram.word_append _ _ hj'] at ht
  obtain ⟨p, hp, -, hl⟩ := exists_letterNode_of_mem_word _ j t ht
  obtain ⟨X, hX, hgX⟩ := List.mem_iff_getElem.mp hp
  have hXn : X < Cat.n0 r.program := by rw [hn0]; exact hX
  have hXf : X < (flatD wl r.program).length := by rw [← n0_eq_flatD hf]; exact hXn
  have hlet : Record.isLetterNode Cat K r X = true := by
    unfold Record.isLetterNode
    rw [tws_getD_spell hf hXf, ← eraseDecorated_decoFlat wl (Record.plusLab Cat wl K r) r.program]
    unfold eraseDecorated
    rw [List.getD_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_eq_getElem hX, hgX]
    rfl
  obtain ⟨i, hi, c, o, hgi, m, hm, hXe⟩ := Record.letterNode_spell (K := K) hf hXn hlet
  have hlab := Record.plusDeco_spell_label (Cat := Cat) (K := K) (r := r) (wl := wl) hi hgi hm dfltDecoLetter
  rw [← hXe] at hlab
  have hw : (Record.plusDecoProgram Cat wl K r).word X = [(p.1, p.2, [])] := by
    unfold Record.plusDecoProgram plusDeco
    rw [DecoProgram.word_append _ _ hX]
    exact word_letter_at _ _ _ (by rw [List.getElem?_eq_getElem hX, hgX])
  rw [hw] at hlab
  simp only [List.getD_cons_zero] at hlab
  refine ⟨X, hXn, hlet, ?_⟩
  rw [hl, hlab]
  have hsp : Record.spellNode wl r i ((flatLetter wl (c, o)).length - 1 - m) = X := by
    rw [hXe]
    unfold Record.spellNode flatBlockStart
    rw [hgi]
    simp only
    have : (flatLetter wl (c, o)).length - 1 - ((flatLetter wl (c, o)).length - 1 - m) = m := by omega
    rw [this]
  unfold Record.plusLab
  rw [hsp]

/-- **The label of the start found for a letter node is the label of a variable of `D⁺`.** -/
theorem varLabel_startSeed (X : ℕ) (h : (Record.startSeed Cat K r X).isSome) :
    ((Record.startLabel Cat K r ((Record.startSeed Cat K r X).getD (0, 0)), 0) : ℕ × ℕ).2 = 0 ∧
      ∃ x, (x, ((Record.startLabel Cat K r ((Record.startSeed Cat K r X).getD (0, 0)), 0) : ℕ × ℕ).1) ∈
        varLetters (Record.plusD Cat K r) 0 0 := by
  refine ⟨rfl, ?_⟩
  obtain ⟨x₀, hx⟩ := Option.isSome_iff_exists.mp h
  unfold Record.startSeed at hx
  obtain ⟨⟨x₁, steps⟩, hw, rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨w, -, hn⟩ := Option.bind_eq_some_iff.mp hw
  refine ⟨x₁, ?_⟩
  have hl : (Record.startSeed Cat K r X).getD (0, 0) = x₁ := by
    unfold Record.startSeed; rw [hw]; rfl
  simp only [hl]
  exact Record.isVarLetter_spec (isVarLetter_of_normStart Cat K r hn)

/-- **The words of the strings, of the empty node and of the leaves of their own read by the oracle table of `D⁺` are
read alike** when the starts of the letters of the spellings and of the leaf of its own of the word node are found and
the readings agree at the labels of the variables of `D⁺` and on the decorations. -/
theorem refsSat_refWordAgrees_plus {H G : Type}
    (hwt : r.WellTyped K) (hcov : r.Covered Cat K) {e : ℕ × ℕ × CExpr P.R.signature}
    (he : e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0)
    {varOf : ℕ → ℕ} {st st' : ℕ × ℕ → H × Fin P.R.letters} {D₀ D₀' : DecoReading P.R} {pv pv' : ℕ → G}
    (hS : ∀ x v, (x, v) ∈ varLetters (Record.plusD Cat K r) 0 0 → st' (varOf v, 0) = st (v, 0) ∧
      ∀ a, (D₀'.start (varOf v, 0) a).val = (D₀.start (v, 0) a).val)
    (hf : ∀ ws, Cat.flat ws = flatD wl ws)
    (hseed : ∀ X < Cat.n0 r.program, Record.isLetterNode Cat K r X = true → (Record.startSeed Cat K r X).isSome)
    (hextra : (Record.extraSeed Cat K r e).isSome)
    (hdec : ∀ j, ∀ t ∈ (Record.plusP0R Cat wl K r).word j, ∀ h ∈ t.2.2, pv' h = pv h) :
    RefsSat (RefWordAgrees (Record.plusP0R Cat wl K r) varOf st st' D₀ D₀' pv pv')
      (wordTurnAt (Cat.plusProgram r.program) Cat.transLabel (Record.plusDecoProgram Cat wl K r).length e.1 e.2.2 :
        DecoSel P.R ℕ) := by
  have hflat := hf r.program
  refine refsSat_mono ?_ _ (refsSat_wordTurnAt_plus Cat K r hwt hcov he _)
  intro j hj
  refine refWordAgrees_of_varLabels (fun v => ∃ x, (x, v) ∈ varLetters (Record.plusD Cat K r) 0 0)
    (fun v ⟨x, hx⟩ => hS x v hx) (fun t ht => ?_) (hdec j)
  rcases hj with hj | hj | hj
  · obtain ⟨X, hX, hlet, hl⟩ := label_word_plusP0R_flatNode Cat wl K r hf hj ht
    rw [hl]
    exact varLabel_startSeed Cat K r X (hseed X hX hlet)
  · subst hj
    rw [label_word_plusP0R_extra Cat wl K r he ht]
    exact varLabel_wordExtraLab Cat K r e hextra
  · exfalso
    subst hj
    have hw := word_eraseDecorated (Record.plusP0R Cat wl K r) (Cat.n0 r.program)
    rw [eraseDecorated_plusP0R Cat wl K r hflat, WordProgram.word_append _ _ (by
      have := Cat.le_length_plusProgram r.program
      have := PlusCatalogue.n0_lt_n1 (Cat := Cat) (ws := r.program); omega)] at hw
    have h0 : (Cat.plusProgram r.program).word (Cat.n0 r.program) = [] := Cat.word_emptyAddr r.program
    rw [h0] at hw
    have := List.map_eq_nil_iff.mp hw
    rw [this] at ht
    cases ht

end Plus

end SymPlGH.Paper.Section14Record
