module

public import SymPlGH.Even.Direct.Typed.TypedDecoProgram
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoRecord

/-!
# The typed words of a relabelled copy of a decorated program (Section 14.10, Lemma 14.47; Lemma 14.37)

When the first nodes of a decorated program are those of another one with their labels read by `fl`, node by node at
the same addresses, every word of these nodes is the word of the other program relabelled
(`word_relabel_prefix`), and so is its typed decorated word at every lift (`typedDecoWord_relabel_prefix`): the typed
copy reads the letters of the words, which the relabelling keeps, and names every decoration by the typed address of
its own node, which is the same in both programs. A letter node has the typed decorated word of its letter
(`typedDecoWord_of_letter`), so two letter nodes with the same letter, the second label the first relabelled, have
related typed words (`typedCorr_of_letter`). Related nodes have related typed decorated words of their ports in both
orientations (`TypedCorr.portWord`, `TypedCorr.decoWordAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

theorem relabelLetterD_dual (fl : ℕ × ℕ → ℕ × ℕ) (t : DecoLetter) :
    relabelLetterD fl (DecoLetter.dual t) = DecoLetter.dual (relabelLetterD fl t) := rfl

theorem relabelLetterD_decorate (fl : ℕ × ℕ → ℕ × ℕ) (h : ℕ) (t : DecoLetter) :
    relabelLetterD fl (DecoLetter.decorate h t) = DecoLetter.decorate h (relabelLetterD fl t) := rfl

theorem map_fst_relabelLetterD (fl : ℕ × ℕ → ℕ × ℕ) (w : DecoWord) :
    (w.map (relabelLetterD fl)).map Prod.fst = w.map Prod.fst := by
  rw [List.map_map]; rfl

theorem map_reverse_dual_relabel (fl : ℕ × ℕ → ℕ × ℕ) (w : DecoWord) :
    (w.map (relabelLetterD fl)).reverse.map DecoLetter.dual = (w.reverse.map DecoLetter.dual).map (relabelLetterD fl) := by
  simp only [List.map_reverse, List.map_map]; rfl

/-- **The words of the relabelled first nodes are the relabelled words**: when the first `N` nodes of `P'` are those
of `P` with their labels read by `fl`. -/
theorem word_relabel_prefix (fl : ℕ × ℕ → ℕ × ℕ) (P P' : DecoProgram) (N : ℕ)
    (hN : ∀ i < N, P'.node i = relabelDeco fl (P.node i)) :
    ∀ i < N, P'.word i = (P.word i).map (relabelLetterD fl) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rw [DecoProgram.word_eq_node P' i, DecoProgram.word_eq_node P i, hN i hi, ← read_relabelDeco]
    congr 1
    funext j
    split_ifs with hj
    · exact ih j hj (by omega)
    · rfl

section Typed

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R n H) (lo : Letter → Fin n) (tl : Letter → H → Letter)

theorem typedDecoWord_of_empty {P : DecoProgram} {i : ℕ} (h : P.node i = .empty) (l : H) :
    typedDecoWord T lo tl P i l = [] := by
  rw [typedDecoWord, h]

/-- **A letter node has the typed decorated word of its letter.** -/
theorem typedDecoWord_of_letter {P : DecoProgram} {i : ℕ} {p : Letter × (ℕ × ℕ)} (h : P.node i = .letter p)
    (l : H) : typedDecoWord T lo tl P i l = [(tl p.1 l, p.2, [])] := by
  rw [typedDecoWord, h]

theorem typedDecoWord_of_cat {P : DecoProgram} {i j k : ℕ} (h : P.node i = .cat j k) (l : H) :
    typedDecoWord T lo tl P i l =
      (if _ : j < i then typedDecoWord T lo tl P j l else []) ++
        (if _ : k < i then typedDecoWord T lo tl P k (wordPerm T.σ ((decoWordBefore P i j).map lo) * l) else []) := by
  rw [typedDecoWord, h]

theorem typedDecoWord_of_dual {P : DecoProgram} {i j : ℕ} (h : P.node i = .dual j) (l : H) :
    typedDecoWord T lo tl P i l =
      (if _ : j < i then typedDecoWord T lo tl P j ((wordPerm T.σ (((P.word j).map Prod.fst).map lo))⁻¹ * l)
        else []).reverse.map DecoLetter.dual := by
  rw [typedDecoWord, h]

theorem typedDecoWord_of_deco {P : DecoProgram} {i g j : ℕ} (h : P.node i = .deco g j) (l : H) :
    typedDecoWord T lo tl P i l =
      (if _ : j < i then typedDecoWord T lo tl P j l else []).map (DecoLetter.decorate (typedAddr i l)) := by
  rw [typedDecoWord, h]

/-- **The typed decorated words of the relabelled first nodes are the relabelled typed decorated words**, at every
lift: the decorations are named by the typed addresses of the same nodes. -/
theorem typedDecoWord_relabel_prefix (fl : ℕ × ℕ → ℕ × ℕ) (P P' : DecoProgram) (N : ℕ)
    (hN : ∀ i < N, P'.node i = relabelDeco fl (P.node i)) :
    ∀ i < N, ∀ l : H, typedDecoWord T lo tl P' i l = (typedDecoWord T lo tl P i l).map (relabelLetterD fl) := by
  have hw := word_relabel_prefix fl P P' N hN
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi l
    have hn := hN i hi
    cases hP : P.node i with
    | empty =>
        rw [hP] at hn
        rw [typedDecoWord_of_empty T lo tl hn, typedDecoWord_of_empty T lo tl hP]; rfl
    | letter p =>
        rw [hP] at hn
        rw [typedDecoWord_of_letter T lo tl hn, typedDecoWord_of_letter T lo tl hP]; rfl
    | cat j k =>
        rw [hP] at hn
        have hb : decoWordBefore P' i j = decoWordBefore P i j := by
          unfold decoWordBefore
          split_ifs with hj
          · rw [hw j (by omega), map_fst_relabelLetterD]
          · rfl
        rw [typedDecoWord_of_cat T lo tl hn, typedDecoWord_of_cat T lo tl hP, hb, List.map_append]
        congr 1
        · by_cases hj : j < i
          · rw [dif_pos hj, dif_pos hj, ih j hj (by omega)]
          · rw [dif_neg hj, dif_neg hj]; rfl
        · by_cases hk : k < i
          · rw [dif_pos hk, dif_pos hk, ih k hk (by omega)]
          · rw [dif_neg hk, dif_neg hk]; rfl
    | dual j =>
        rw [hP] at hn
        rw [typedDecoWord_of_dual T lo tl hn, typedDecoWord_of_dual T lo tl hP]
        by_cases hj : j < i
        · rw [dif_pos hj, dif_pos hj, hw j (by omega), map_fst_relabelLetterD, ih j hj (by omega),
            map_reverse_dual_relabel]
        · rw [dif_neg hj, dif_neg hj]; rfl
    | deco g j =>
        rw [hP] at hn
        rw [typedDecoWord_of_deco T lo tl hn, typedDecoWord_of_deco T lo tl hP]
        by_cases hj : j < i
        · rw [dif_pos hj, dif_pos hj, ih j hj (by omega), List.map_map, List.map_map]; rfl
        · rw [dif_neg hj, dif_neg hj]; rfl

/-- **Two nodes with related words and related typed decorated words**: the word of the node `j'` of `P'` is the word
of the node `j` of `P` relabelled by `fl`, and so is its typed decorated word at every lift. -/
def TypedCorr (fl : ℕ × ℕ → ℕ × ℕ) (P' P : DecoProgram) (j' j : ℕ) : Prop :=
  P'.word j' = (P.word j).map (relabelLetterD fl) ∧
    ∀ l : H, typedDecoWord T lo tl P' j' l = (typedDecoWord T lo tl P j l).map (relabelLetterD fl)

/-- **Relabelled first nodes are related to themselves.** -/
theorem typedCorr_of_prefix (fl : ℕ × ℕ → ℕ × ℕ) (P P' : DecoProgram) (N : ℕ)
    (hN : ∀ i < N, P'.node i = relabelDeco fl (P.node i)) {i : ℕ} (hi : i < N) :
    TypedCorr T lo tl fl P' P i i :=
  ⟨word_relabel_prefix fl P P' N hN i hi, typedDecoWord_relabel_prefix T lo tl fl P P' N hN i hi⟩

theorem word_of_letter {P : DecoProgram} {i : ℕ} {p : Letter × (ℕ × ℕ)} (h : P.node i = .letter p) :
    P.word i = [(p.1, p.2, [])] := by
  rw [DecoProgram.word_eq_node, h]; rfl

/-- **Two letter nodes of the same letter, the second label the first relabelled, are related.** -/
theorem typedCorr_of_letter (fl : ℕ × ℕ → ℕ × ℕ) {P P' : DecoProgram} {j j' : ℕ} {a : Letter} {b : ℕ × ℕ}
    (h : P.node j = .letter (a, b)) (h' : P'.node j' = .letter (a, fl b)) : TypedCorr T lo tl fl P' P j' j := by
  refine ⟨?_, fun l => ?_⟩
  · rw [word_of_letter h, word_of_letter h']; rfl
  · rw [typedDecoWord_of_letter T lo tl h, typedDecoWord_of_letter T lo tl h']; rfl

/-- **The decorations of a typed decorated word are typed addresses of decoration nodes at or below the node.** -/
theorem decos_typedDecoWord (P : DecoProgram) : ∀ (i : ℕ) (l : H) (t : DecoLetter), t ∈ typedDecoWord T lo tl P i l →
    ∀ h ∈ t.2.2, ∃ i' ≤ i, ∃ (g j : ℕ) (l' : H), P.node i' = .deco g j ∧ h = typedAddr i' l' := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro l t ht h hh
    cases hP : P.node i with
    | empty => rw [typedDecoWord_of_empty T lo tl hP] at ht; simp at ht
    | letter p => rw [typedDecoWord_of_letter T lo tl hP] at ht; simp only [List.mem_singleton] at ht; subst ht; simp at hh
    | cat j k =>
        rw [typedDecoWord_of_cat T lo tl hP] at ht
        rcases List.mem_append.mp ht with ht | ht
        · by_cases hj : j < i
          · rw [dif_pos hj] at ht
            obtain ⟨i', hi', g, j', l', h1, h2⟩ := ih j hj l t ht h hh
            exact ⟨i', by omega, g, j', l', h1, h2⟩
          · rw [dif_neg hj] at ht; simp at ht
        · by_cases hk : k < i
          · rw [dif_pos hk] at ht
            obtain ⟨i', hi', g, j', l', h1, h2⟩ := ih k hk _ t ht h hh
            exact ⟨i', by omega, g, j', l', h1, h2⟩
          · rw [dif_neg hk] at ht; simp at ht
    | dual j =>
        rw [typedDecoWord_of_dual T lo tl hP] at ht
        by_cases hj : j < i
        · rw [dif_pos hj] at ht
          obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
          obtain ⟨i', hi', g, j', l', h1, h2⟩ := ih j hj _ t0 (List.mem_reverse.mp ht0) h hh
          exact ⟨i', by omega, g, j', l', h1, h2⟩
        · rw [dif_neg hj] at ht; simp at ht
    | deco g j =>
        rw [typedDecoWord_of_deco T lo tl hP] at ht
        by_cases hj : j < i
        · rw [dif_pos hj] at ht
          obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
          rcases List.mem_cons.mp hh with hh | hh
          · exact ⟨i, le_refl i, g, j, l, hP, hh⟩
          · obtain ⟨i', hi', g', j', l', h1, h2⟩ := ih j hj l t0 ht0 h hh
            exact ⟨i', by omega, g', j', l', h1, h2⟩
        · rw [dif_neg hj] at ht; simp at ht

/-- **The decorations of a typed port word are typed addresses of decoration nodes at or below the node.** -/
theorem decos_typedDecoPortWord (P : DecoProgram) (i : ℕ) (b : Bool) (l : H) (t : DecoLetter)
    (ht : t ∈ typedDecoPortWord T lo tl P i b l) :
    ∀ h ∈ t.2.2, ∃ i' ≤ i, ∃ (g j : ℕ) (l' : H), P.node i' = .deco g j ∧ h = typedAddr i' l' := by
  cases b
  · simp only [typedDecoPortWord, Bool.false_eq_true, ↓reduceIte] at ht
    obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
    exact decos_typedDecoWord T lo tl P i _ t0 (List.mem_reverse.mp ht0)
  · simp only [typedDecoPortWord, ↓reduceIte] at ht
    exact decos_typedDecoWord T lo tl P i l t ht

/-- **A letter node has no decorations in its typed port words.** -/
theorem decos_typedDecoPortWord_letter {P : DecoProgram} {i : ℕ} {p : Letter × (ℕ × ℕ)} (hP : P.node i = .letter p)
    (b : Bool) (l : H) (t : DecoLetter) (ht : t ∈ typedDecoPortWord T lo tl P i b l) : t.2.2 = [] := by
  cases b
  · simp only [typedDecoPortWord, Bool.false_eq_true, ↓reduceIte, typedDecoWord_of_letter T lo tl hP] at ht
    simp only [List.reverse_singleton, List.map_cons, List.map_nil, List.mem_singleton] at ht
    subst ht; rfl
  · simp only [typedDecoPortWord, ↓reduceIte, typedDecoWord_of_letter T lo tl hP, List.mem_singleton] at ht
    subst ht; rfl

variable {T lo tl}

/-- **Related nodes have related ports**, in both orientations. -/
theorem TypedCorr.decoWordAt {fl : ℕ × ℕ → ℕ × ℕ} {P' P : DecoProgram} {j' j : ℕ}
    (h : TypedCorr T lo tl fl P' P j' j) (b : Bool) :
    _root_.SymPlGH.Evaluation.Odd.Record.decoWordAt P' j' b =
      (_root_.SymPlGH.Evaluation.Odd.Record.decoWordAt P j b).map (relabelLetterD fl) := by
  cases b
  · simp only [_root_.SymPlGH.Evaluation.Odd.Record.decoWordAt, Bool.false_eq_true, ↓reduceIte, h.1]
    exact map_reverse_dual_relabel fl _
  · simp only [_root_.SymPlGH.Evaluation.Odd.Record.decoWordAt, ↓reduceIte, h.1]

/-- **Related nodes have related typed decorated words of their ports**, in both orientations and at every lift. -/
theorem TypedCorr.portWord {fl : ℕ × ℕ → ℕ × ℕ} {P' P : DecoProgram} {j' j : ℕ}
    (h : TypedCorr T lo tl fl P' P j' j) (b : Bool) (l : H) :
    typedDecoPortWord T lo tl P' j' b l = (typedDecoPortWord T lo tl P j b l).map (relabelLetterD fl) := by
  cases b
  · simp only [typedDecoPortWord, Bool.false_eq_true, ↓reduceIte, h.1, map_fst_relabelLetterD, h.2]
    exact map_reverse_dual_relabel fl _
  · simp only [typedDecoPortWord, ↓reduceIte, h.2]

end Typed

end SymPlGH.Paper.Section14Record
