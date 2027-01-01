module

public import SymPlGH.Paper.Section14PlusDiscFamilyTokens

/-!
# Cutting a symbolic string at a letter (Lemma 14.36)

A symbolic string is a list of ports of a word program. It is cut after `n` letters without spelling it: a port that
the cut falls strictly inside is replaced by the ports of the two parts of its node, a concatenation by its two
parts and a dual by the dual of its part (the parts of a node are earlier nodes; a later node reads as empty), down
to the cut (`splitF`, `splitL`). The two lists of ports spell the first `n` letters and the rest (`splitL_spell`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner

/-! ## The words of a node from the words of its parts -/

/-- The word read at an address by a node, from the earlier nodes only. -/
def earlierWord (W : WordProgram) (i j : ℕ) : Word := if j < i then W.word j else []

theorem readsFrom_getD_lt (acc : List Word) (ws : WordProgram) {j : ℕ} (hj : j < acc.length) :
    (WordProgram.readsFrom acc ws).getD j [] = acc.getD j [] := by
  obtain ⟨more, h⟩ := WordProgram.readsFrom_prefix acc ws
  rw [h, List.getD_append _ _ _ _ hj]

/-- **The word of a node is read from the words of the earlier nodes.** -/
theorem sdisc_word_eq_read (W : WordProgram) {i : ℕ} (hi : i < W.length) :
    W.word i = (W.getD i .empty).read (earlierWord W i) := by
  have e := WordProgram.readsFrom_append [] (W.take i) (W.drop i)
  rw [List.take_append_drop] at e
  have hR : (WordProgram.readsFrom [] (W.take i)).length = i := by
    rw [WordProgram.length_readsFrom]; simp; omega
  have hdrop : W.drop i = W.getD i .empty :: W.drop (i + 1) := by
    rw [List.getD_eq_getElem _ _ hi, List.drop_eq_getElem_cons hi]
  have hearly : ∀ j, (WordProgram.readsFrom [] (W.take i)).getD j [] = earlierWord W i j := by
    intro j
    unfold earlierWord
    split_ifs with hj
    · unfold WordProgram.word WordProgram.reads
      rw [e]; exact (readsFrom_getD_lt _ _ (by rw [hR]; exact hj)).symm
    · rw [List.getD_eq_default]; rw [hR]; omega
  unfold WordProgram.word WordProgram.reads
  rw [e, hdrop, WordProgram.readsFrom, readsFrom_getD_lt _ _ (by simp [hR]),
    List.getD_append_right _ _ _ _ (by rw [hR]), hR, Nat.sub_self]
  simp only [List.getD_cons_zero]
  congr 1
  funext j
  exact hearly j

/-! ## The parts of a port -/

variable (W : WordProgram)

/-- The letters spelled by a list of ports. -/
def spellP (l : List (ℕ × Bool)) : Word := l.flatMap (portWordAt W)

/-- The number of letters of a port. -/
def pLen (q : ℕ × Bool) : ℕ := (portWordAt W q).length

/-- A part of a node, if it is an earlier node. -/
def partIf (i z : ℕ) (c : Bool) : List (ℕ × Bool) := if z < i then [(z, c)] else []

/-- **The ports of the parts of a port**: of a concatenation its two parts (in reverse order for the dual), of a
dual its part flipped. -/
def childPorts (q : ℕ × Bool) : List (ℕ × Bool) :=
  match W.getD q.1 .empty with
  | .cat x y => if q.2 then partIf q.1 y true ++ partIf q.1 x true else partIf q.1 x false ++ partIf q.1 y false
  | .dual x => partIf q.1 x (!q.2)
  | _ => [q]

variable {W}

theorem spellP_partIf (i z : ℕ) (c : Bool) :
    spellP W (partIf i z c) = portWordAt W (z, c) ∧ z < i ∨ spellP W (partIf i z c) = [] ∧ ¬ z < i := by
  unfold partIf; split_ifs with h <;> simp [spellP, h]

theorem spellP_partIf_eq (i z : ℕ) (c : Bool) :
    spellP W (partIf i z c) = if c then WordNode.dualWord (earlierWord W i z) else earlierWord W i z := by
  unfold partIf earlierWord
  split_ifs with h1 h2 h2 <;> simp [spellP, portWordAt, h2, WordNode.dualWord]

theorem spellP_append (a b : List (ℕ × Bool)) : spellP W (a ++ b) = spellP W a ++ spellP W b := by
  simp [spellP]

/-- **The parts of a port spell the port.** -/
theorem spellP_childPorts (q : ℕ × Bool) (hq : q.1 < W.length) : spellP W (childPorts W q) = portWordAt W q := by
  obtain ⟨i, b⟩ := q
  have hw := sdisc_word_eq_read W hq
  unfold childPorts portWordAt
  simp only at hw ⊢
  rcases hn : W.getD i .empty with _ | ⟨a, o⟩ | ⟨x, y⟩ | x <;> rw [hn] at hw <;> simp only [WordNode.read] at hw
  · simp [spellP, portWordAt, hw, WordNode.dualWord]
  · cases b <;> simp [spellP, portWordAt, hw]
  · cases b <;> simp [spellP_append, spellP_partIf_eq, hw, WordNode.dualWord_append]
  · cases b <;> simp [spellP_partIf_eq, hw, SymPlGH.Record.Direct.dualWord_dualWord]

theorem mem_partIf {i z : ℕ} {c : Bool} {u : ℕ × Bool} (h : u ∈ partIf i z c) : u.1 < i := by
  unfold partIf at h; split_ifs at h with hz <;> simp_all

theorem childPorts_lt (q : ℕ × Bool) (hq : q.1 < W.length) (hlen : 2 ≤ pLen W q) :
    ∀ c ∈ childPorts W q, c.1 < q.1 := by
  obtain ⟨i, b⟩ := q
  have hw := sdisc_word_eq_read W hq
  unfold childPorts
  simp only
  rcases hn : W.getD i .empty with _ | ⟨a, o⟩ | ⟨x, y⟩ | x
  · rw [hn] at hw; simp [pLen, portWordAt, hw, WordNode.read, WordNode.dualWord] at hlen
  · rw [hn] at hw; cases b <;> simp [pLen, portWordAt, hw, WordNode.read, WordNode.dualWord] at hlen
  · intro c hc
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append] at hc <;>
      rcases hc with hc | hc <;> exact mem_partIf hc
  · intro c hc
    exact mem_partIf hc

/-! ## The cut -/

variable (W)

/-- **The cut of a list of ports after `n` letters**, with the cut of a port given by `g`. -/
def splitL (g : ℕ × Bool → ℕ → List (ℕ × Bool) × List (ℕ × Bool)) :
    List (ℕ × Bool) → ℕ → List (ℕ × Bool) × List (ℕ × Bool)
  | [], _ => ([], [])
  | q :: rest, n =>
      if n < pLen W q then ((g q n).1, (g q n).2 ++ rest)
      else ((splitL g rest (n - pLen W q)).1.cons q, (splitL g rest (n - pLen W q)).2)

/-- **The cut of a port after `n` letters**, with `f` levels of parts. -/
def splitF : ℕ → ℕ × Bool → ℕ → List (ℕ × Bool) × List (ℕ × Bool)
  | 0, q, _ => ([q], [])
  | f + 1, q, n =>
      if pLen W q ≤ n then ([q], []) else if n = 0 then ([], [q]) else splitL W (splitF f) (childPorts W q) n

variable {W}

theorem splitL_spell (g : ℕ × Bool → ℕ → List (ℕ × Bool) × List (ℕ × Bool)) :
    ∀ (l : List (ℕ × Bool)) (n : ℕ),
      (∀ q ∈ l, ∀ m < pLen W q, spellP W (g q m).1 = (portWordAt W q).take m ∧
        spellP W (g q m).2 = (portWordAt W q).drop m) →
      spellP W (splitL W g l n).1 = (spellP W l).take n ∧ spellP W (splitL W g l n).2 = (spellP W l).drop n
  | [], n, _ => by simp [splitL, spellP]
  | q :: rest, n, hg => by
      have hsp : spellP W (q :: rest) = portWordAt W q ++ spellP W rest := by simp [spellP]
      rw [hsp, splitL]
      split_ifs with h
      · obtain ⟨h1, h2⟩ := hg q List.mem_cons_self n h
        refine ⟨h1.trans ?_, ?_⟩
        · rw [List.take_append_of_le_length (by simp [pLen] at h; omega)]
        · rw [spellP_append, h2, List.drop_append_of_le_length (by simp [pLen] at h; omega)]
      · obtain ⟨ih1, ih2⟩ := splitL_spell g rest (n - pLen W q) (fun q' hq' => hg q' (List.mem_cons_of_mem _ hq'))
        have hle : (portWordAt W q).length ≤ n := by simp [pLen] at h; omega
        refine ⟨?_, ?_⟩
        · simp only
          rw [show spellP W ((splitL W g rest (n - pLen W q)).1.cons q) =
            portWordAt W q ++ spellP W (splitL W g rest (n - pLen W q)).1 by simp [spellP], ih1,
            List.take_append, List.take_of_length_le hle]
          simp [pLen]
        · rw [ih2, List.drop_append, List.drop_of_length_le hle]
          simp [pLen]

/-- **The cut of a port after fewer letters than it has is spelled by the two parts**, with enough levels. -/
theorem splitF_spell : ∀ (f : ℕ) (q : ℕ × Bool), q.1 < f → ∀ m < pLen W q,
    spellP W (splitF W f q m).1 = (portWordAt W q).take m ∧ spellP W (splitF W f q m).2 = (portWordAt W q).drop m
  | 0, _, hq, _, _ => by omega
  | f + 1, q, hq, m, hm => by
      rw [splitF]
      simp only [show ¬ (pLen W q ≤ m) from by omega, ↓reduceIte]
      split_ifs with h0
      · subst h0; simp [spellP]
      · have hW : q.1 < W.length := by
          by_contra hc
          have : W.word q.1 = [] := by
            simp only [WordProgram.word]; rw [List.getD_eq_default]; rw [WordProgram.reads_length]; omega
          obtain ⟨i, b⟩ := q
          simp [pLen, portWordAt, this, WordNode.dualWord] at hm
        have hchild := childPorts_lt q hW (by omega)
        have := splitL_spell (W := W) (splitF W f) (childPorts W q) m
          (fun c hc m' hm' => splitF_spell f c (by have := hchild c hc; omega) m' hm')
        rwa [spellP_childPorts q hW] at this

variable (W)

/-- **The cut of a symbolic string after `n` letters**: the first part and the rest. -/
def sSplit (w : List (ℕ × Bool)) (n : ℕ) : List (ℕ × Bool) × List (ℕ × Bool) := splitL W (splitF W W.length) w n

variable {W}

/-- **The two parts of the cut spell the first `n` letters and the rest.** -/
theorem sSplit_spell (w : List (ℕ × Bool)) (n : ℕ) :
    spellP W (sSplit W w n).1 = (spellP W w).take n ∧ spellP W (sSplit W w n).2 = (spellP W w).drop n := by
  refine splitL_spell _ w n fun q _ m hm => splitF_spell W.length q ?_ m hm
  by_contra hc
  have : W.word q.1 = [] := by
    simp only [WordProgram.word]; rw [List.getD_eq_default]; rw [WordProgram.reads_length]; omega
  obtain ⟨i, b⟩ := q
  simp [pLen, portWordAt, this, WordNode.dualWord] at hm

end SymPlGH.Paper.Section14Record
