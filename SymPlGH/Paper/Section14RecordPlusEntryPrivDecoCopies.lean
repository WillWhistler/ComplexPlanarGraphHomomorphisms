module

public import SymPlGH.Paper.Section14RecordPlusEntrySlotFlowTurns

/-!
# The labelled copies of the words of the island entries (Section 14.10, Lemma 14.47; Lemma 14.37)

A word `W` is copied at an address `b` with its letters labelled and decorated one by one (`copyBlock`): the letter `k`
with the label `lab k`, then its decoration at its own address `b + 2k + 1`, and the concatenations of the decorated
letters from the left. Its letter `k` under its decoration is read at `copyLetter b k`, the whole word at `copyTop b m`
(`word_copyLetter`, `word_copyTop`). The copies of a list of words are written one after the other (`copiesFrom`), the
copy of the word at the offset `off` at `copyBase b ws off` (`word_copiesFrom_letter`, `word_copiesFrom_top`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## One copy -/

/-- **The copy of a word at the address `b`**, with the labels `lab`: for every letter `k` the letter with its label
and its decoration at its own address, then the concatenations of the decorated letters from the left; the empty word
for no letter. -/
def copyBlock (lab : ℕ → ℕ × ℕ) (b : ℕ) (W : Word) : DecoProgram :=
  if W.length = 0 then [.empty] else
    (List.range (2 * W.length)).map (fun a => if a % 2 = 0 then .letter (W.getD (a / 2) (0, false), lab (a / 2))
        else .deco (b + a) (b + a - 1)) ++
      (List.range (W.length - 1)).map fun k =>
        .cat (if k = 0 then b + 1 else b + 2 * W.length + k - 1) (b + 2 * k + 3)

/-- The number of nodes of the copy of a word of `m` letters. -/
def copyLen (m : ℕ) : ℕ := if m = 0 then 1 else 3 * m - 1

theorem length_copyBlock (lab : ℕ → ℕ × ℕ) (b : ℕ) (W : Word) : (copyBlock lab b W).length = copyLen W.length := by
  unfold copyBlock copyLen
  split_ifs with h
  · rfl
  · simp; omega

/-- The address of the letter `k` of a copy at `b` under its decoration. -/
def copyLetter (b k : ℕ) : ℕ := b + 2 * k + 1

/-- The address of the whole copy at `b` of a word of `m` letters. -/
def copyTop (b m : ℕ) : ℕ := if m = 0 then b else if m = 1 then b + 1 else b + 3 * m - 2

/-- The decorated letter `k` of a copy at `b`. -/
def copyDL (lab : ℕ → ℕ × ℕ) (b : ℕ) (W : Word) (k : ℕ) : DecoLetter :=
  (W.getD k (0, false), lab k, [copyLetter b k])

section Words

variable (lab : ℕ → ℕ × ℕ) (W : Word) (P R : DecoProgram)

theorem node_copyBlock_letter {k : ℕ} (hk : k < W.length) :
    DecoProgram.node (P ++ copyBlock lab P.length W ++ R) (P.length + 2 * k) = .letter (W.getD k (0, false), lab k) := by
  unfold DecoProgram.node copyBlock
  have hW : W.length ≠ 0 := by omega
  rw [if_neg hW, List.append_assoc, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
    List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by simp; omega)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  simp [Nat.mul_mod_right, Nat.mul_div_cancel_left k (show 0 < 2 by omega)]

theorem node_copyBlock_deco {k : ℕ} (hk : k < W.length) :
    DecoProgram.node (P ++ copyBlock lab P.length W ++ R) (copyLetter P.length k) =
      .deco (copyLetter P.length k) (P.length + 2 * k) := by
  unfold DecoProgram.node copyBlock copyLetter
  have hW : W.length ≠ 0 := by omega
  rw [if_neg hW, List.append_assoc, List.getD_append_right _ _ _ _ (by omega),
    show P.length + 2 * k + 1 - P.length = 2 * k + 1 by omega,
    List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by simp; omega)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  simp only [Option.map_some, Option.getD_some]
  rw [if_neg (by omega)]
  congr 1 <;> omega

theorem node_copyBlock_cat {k : ℕ} (hk : k + 1 < W.length) :
    DecoProgram.node (P ++ copyBlock lab P.length W ++ R) (P.length + 2 * W.length + k) =
      .cat (if k = 0 then P.length + 1 else P.length + 2 * W.length + k - 1) (copyLetter P.length (k + 1)) := by
  unfold DecoProgram.node copyBlock copyLetter
  have hW : W.length ≠ 0 := by omega
  rw [if_neg hW, List.append_assoc, List.getD_append_right _ _ _ _ (by omega),
    show P.length + 2 * W.length + k - P.length = 2 * W.length + k by omega,
    List.getD_append _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by simp),
    List.length_map, List.length_range, Nat.add_sub_cancel_left]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  simp only [Option.map_some, Option.getD_some]
  congr 1

theorem word_copyBlock_letter {k : ℕ} (hk : k < W.length) :
    DecoProgram.word (P ++ copyBlock lab P.length W ++ R) (P.length + 2 * k) = [(W.getD k (0, false), lab k, [])] := by
  rw [DecoProgram.word_eq_node, node_copyBlock_letter lab W P R hk]
  rfl

/-- **The letter `k` of a copy is read under its decoration** at `copyLetter`. -/
theorem word_copyLetter {k : ℕ} (hk : k < W.length) :
    DecoProgram.word (P ++ copyBlock lab P.length W ++ R) (copyLetter P.length k) = [copyDL lab P.length W k] := by
  rw [DecoProgram.word_eq_node, node_copyBlock_deco lab W P R hk]
  simp only [DecoNode.read, copyLetter, show P.length + 2 * k < P.length + 2 * k + 1 by omega, if_true]
  rw [word_copyBlock_letter lab W P R hk]
  rfl

theorem word_copyBlock_cat : ∀ (k : ℕ), k + 1 < W.length →
    DecoProgram.word (P ++ copyBlock lab P.length W ++ R) (P.length + 2 * W.length + k) =
      (List.range (k + 2)).map (copyDL lab P.length W)
  | 0, hk => by
      rw [DecoProgram.word_eq_node, node_copyBlock_cat lab W P R hk]
      have e0 := word_copyLetter lab W P R (k := 0) (by omega)
      have e1 := word_copyLetter lab W P R (k := 1) (by omega)
      simp only [DecoNode.read, ↓reduceIte]
      rw [if_pos (show P.length + 1 < P.length + 2 * W.length + 0 by omega),
        if_pos (show copyLetter P.length (0 + 1) < P.length + 2 * W.length + 0 by simp only [copyLetter]; omega)]
      rw [show P.length + 1 = copyLetter P.length 0 by simp [copyLetter], e0, e1]
      rfl
  | k + 1, hk => by
      rw [DecoProgram.word_eq_node, node_copyBlock_cat lab W P R hk]
      have ih := word_copyBlock_cat k (by omega)
      have e1 := word_copyLetter lab W P R (k := k + 1 + 1) (by omega)
      simp only [DecoNode.read, show k + 1 ≠ 0 by omega, ↓reduceIte]
      rw [if_pos (show P.length + 2 * W.length + (k + 1) - 1 < P.length + 2 * W.length + (k + 1) by omega),
        if_pos (show copyLetter P.length (k + 1 + 1) < P.length + 2 * W.length + (k + 1) by
          simp only [copyLetter]; omega)]
      rw [show P.length + 2 * W.length + (k + 1) - 1 = P.length + 2 * W.length + k by omega, ih, e1,
        List.range_succ (n := k + 2)]
      simp

/-- **The whole copy is read at `copyTop`**: its decorated letters in order. -/
theorem word_copyTop :
    DecoProgram.word (P ++ copyBlock lab P.length W ++ R) (copyTop P.length W.length) =
      (List.range W.length).map (copyDL lab P.length W) := by
  unfold copyTop
  split_ifs with h0 h1
  · rw [DecoProgram.word_eq_node]
    unfold DecoProgram.node copyBlock
    rw [if_pos h0, List.append_assoc, List.getD_append_right _ _ _ _ (by omega), Nat.sub_self]
    simp [h0, DecoNode.read]
  · have e := word_copyLetter lab W P R (k := 0) (by omega)
    simp only [copyLetter, Nat.mul_zero, Nat.add_zero] at e
    rw [e, h1]
    rfl
  · have e := word_copyBlock_cat lab W P R (W.length - 2) (by omega)
    rw [show P.length + 2 * W.length + (W.length - 2) = P.length + 3 * W.length - 2 by omega,
      show W.length - 2 + 2 = W.length by omega] at e
    exact e

theorem map_fst_copyDL : (List.range W.length).map (fun k => (copyDL lab P.length W k).1) = W := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp [copyDL, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

end Words

/-! ## The copies of a list of words -/

/-- **The copies of a list of words** written one after the other from the address `b`, each word `W` at the offset
`off` copied with the labels `lab off`. -/
def copiesFrom (lab : ℕ → ℕ → ℕ × ℕ) : ℕ → List (ℕ × Word) → DecoProgram
  | _, [] => []
  | b, (off, W) :: rest => copyBlock (lab off) b W ++ copiesFrom lab (b + copyLen W.length) rest

/-- **The address of the copy of the word at the offset `off`.** -/
def copyBase : ℕ → List (ℕ × Word) → ℕ → ℕ
  | b, [], _ => b
  | b, (off', W) :: rest, off => if off' = off then b else copyBase (b + copyLen W.length) rest off

theorem copies_split (lab : ℕ → ℕ → ℕ × ℕ) :
    ∀ (b : ℕ) (cs : List (ℕ × Word)) (off : ℕ) (W : Word), (off, W) ∈ cs → (cs.map Prod.fst).Nodup →
      ∃ A R, copiesFrom lab b cs = A ++ copyBlock (lab off) (copyBase b cs off) W ++ R ∧
        b + A.length = copyBase b cs off
  | _, [], _, _, h, _ => by simp at h
  | b, (off', W') :: rest, off, W, h, hnd => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      by_cases ho : off' = off
      · subst ho
        have hW : W' = W := by
          rcases List.mem_cons.mp h with h | h
          · simp only [Prod.mk.injEq] at h; exact h.2.symm
          · exact absurd (List.mem_map.mpr ⟨_, h, rfl⟩) hnd.1
        subst hW
        refine ⟨[], copiesFrom lab (b + copyLen W'.length) rest, ?_, ?_⟩
        · simp [copiesFrom, copyBase]
        · simp [copyBase]
      · have h' : (off, W) ∈ rest := by
          rcases List.mem_cons.mp h with h | h
          · simp only [Prod.mk.injEq] at h; exact absurd h.1.symm ho
          · exact h
        obtain ⟨A, R, hAR, hb⟩ := copies_split lab (b + copyLen W'.length) rest off W h' hnd.2
        refine ⟨copyBlock (lab off') b W' ++ A, R, ?_, ?_⟩
        · simp only [copiesFrom, hAR, copyBase, if_neg ho, List.append_assoc]
        · simp only [copyBase, if_neg ho, List.length_append, length_copyBlock]
          omega

/-- **The letter `k` of the copy of the word at the offset `off` is read under its decoration.** -/
theorem word_copiesFrom_letter (lab : ℕ → ℕ → ℕ × ℕ) (P R : DecoProgram) (cs : List (ℕ × Word))
    (hnd : (cs.map Prod.fst).Nodup) {off : ℕ} {W : Word} (h : (off, W) ∈ cs) {k : ℕ} (hk : k < W.length) :
    DecoProgram.word (P ++ copiesFrom lab P.length cs ++ R) (copyLetter (copyBase P.length cs off) k) =
      [copyDL (lab off) (copyBase P.length cs off) W k] := by
  obtain ⟨A, R', hAR, hb⟩ := copies_split lab P.length cs off W h hnd
  have hP : (P ++ A).length = copyBase P.length cs off := by rw [List.length_append]; exact hb
  rw [hAR, show P ++ (A ++ copyBlock (lab off) (copyBase P.length cs off) W ++ R') ++ R =
    (P ++ A) ++ copyBlock (lab off) (P ++ A).length W ++ (R' ++ R) by rw [hP]; simp]
  rw [← hP]
  exact word_copyLetter (lab off) W (P ++ A) (R' ++ R) hk

/-- **The copy of the word at the offset `off` is read at its top.** -/
theorem word_copiesFrom_top (lab : ℕ → ℕ → ℕ × ℕ) (P R : DecoProgram) (cs : List (ℕ × Word))
    (hnd : (cs.map Prod.fst).Nodup) {off : ℕ} {W : Word} (h : (off, W) ∈ cs) :
    DecoProgram.word (P ++ copiesFrom lab P.length cs ++ R) (copyTop (copyBase P.length cs off) W.length) =
      (List.range W.length).map (copyDL (lab off) (copyBase P.length cs off) W) := by
  obtain ⟨A, R', hAR, hb⟩ := copies_split lab P.length cs off W h hnd
  have hP : (P ++ A).length = copyBase P.length cs off := by rw [List.length_append]; exact hb
  rw [hAR, show P ++ (A ++ copyBlock (lab off) (copyBase P.length cs off) W ++ R') ++ R =
    (P ++ A) ++ copyBlock (lab off) (P ++ A).length W ++ (R' ++ R) by rw [hP]; simp]
  rw [← hP]
  exact word_copyTop (lab off) W (P ++ A) (R' ++ R)

end SymPlGH.Paper.Section14Record
