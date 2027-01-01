module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexNewOccDefs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormMergeOcc
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexNodes

/-!
# The new nodes of the clearing in the program (Theorem 14.10, Lemma 14.23)

The occurrences of a new node `q` (one not below `n₀`) in the nodes written by the clearing: a node `P` of a stack
has at most one occurrence of each new node (`Lin`); after one more crossing the stack node contains every new node
the stack node before contains, and the nodes just written (`pushNode_occ`); the readout leaf absorbing a stack
contains each of its three new nodes once, and a new node of the stack twice, in the dual of the stack and in the
stack (`absorb_occ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (ws : WordProgram) (n₀ : ℕ)

/-- The occurrences of `q` in the node `n` read by the flag `b`. -/
abbrev occN (q n : ℕ) (b : Bool) : List (ℕ × Bool) :=
  portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws n, b)

/-- **The node `n` has at most one occurrence of each new node.** -/
def LinN (n : ℕ) : Prop :=
  ∀ q, n₀ ≤ q → q < ws.length → ∀ kd kd', kd ∈ occN Cat ws q n false → kd' ∈ occN Cat ws q n false → kd = kd'

/-- The node `q` occurs in the node `n`. -/
def SubN (q n : ℕ) : Prop := ∃ kd, kd ∈ occN Cat ws q n false

/-- The mirror of an occurrence in the node `n`. -/
def mirrorN (q n : ℕ) (kd : ℕ × Bool) : ℕ × Bool :=
  (plusLen Cat ws n - kd.1 - plusLen Cat ws q, !kd.2)

theorem occN_true (q n : ℕ) : occN Cat ws q n true = (occN Cat ws q n false).map (mirrorN Cat ws q n) := by
  simp [occN, portOccs, mirrorN, plusLen]

variable {Cat ws} (hF : Cat.FlatCat) (hb : Backward ws)
include hF hb

theorem occN_lt {q n : ℕ} (hq : q < ws.length) (hn : n < q) (b : Bool) : occN Cat ws q n b = [] :=
  portOccs_of_lt _ ((hF ws hb n (by omega) q hq).2.2 hn)

theorem occN_cat {i a c q : ℕ} (hi : i < ws.length) (hq : q < ws.length) (hn : ws.getD i .empty = .cat a c) :
    occN Cat ws q i false = (if i = q then [(0, false)] else []) ++ occN Cat ws q a false ++
      (occN Cat ws q c false).map fun kd => (kd.1 + plusLen Cat ws a, kd.2) :=
  (hF ws hb i hi q hq).1 a c hn

theorem occN_dual {i a q : ℕ} (hi : i < ws.length) (hq : q < ws.length) (hn : ws.getD i .empty = .dual a) :
    occN Cat ws q i false = (if i = q then [(0, false)] else []) ++ occN Cat ws q a true :=
  (hF ws hb i hi q hq).2.1 a hn

omit hF hb in
theorem getD_ext_append' {s more : WordProgram} (h : ∃ m, ws = (s ++ more) ++ m) {i : ℕ} (hi : i < more.length) :
    ws.getD (s.length + i) .empty = more.getD i .empty ∧ s.length + i < ws.length := by
  obtain ⟨m, rfl⟩ := h
  refine ⟨?_, by simp; omega⟩
  rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
    List.getD_append _ _ _ _ hi]

omit hF hb in
theorem mem_shift {l : List (ℕ × Bool)} {d : ℕ} {kd : ℕ × Bool} :
    kd ∈ l.map (fun kd => (kd.1 + d, kd.2)) ↔ d ≤ kd.1 ∧ (kd.1 - d, kd.2) ∈ l := by
  constructor
  · rintro h
    obtain ⟨kd', h', rfl⟩ := List.mem_map.mp h
    simpa using h'
  · rintro ⟨hle, h⟩
    refine List.mem_map.mpr ⟨_, h, ?_⟩
    obtain ⟨k, b⟩ := kd
    simp only [Prod.mk.injEq, and_true] at hle ⊢
    omega

/-- **One more crossing on a stack**: the node of the stack after it has at most one occurrence of each new node,
contains the new nodes of the stack before and the nodes just written, and no other new node written before. -/
theorem pushNode_occ {s : WordProgram} {acc : Option ℕ} {p : ℕ} {inv : Bool}
    (hW : ∃ m, ws = (pushNode s acc p inv).2 ++ m) (hn₀ : n₀ ≤ s.length) (hp : p < n₀)
    (hacc : ∀ P, acc = some P → P < s.length) (hLin : ∀ P, acc = some P → LinN Cat ws n₀ P) :
    LinN Cat ws n₀ (pushNode s acc p inv).1 ∧
    (∀ q, n₀ ≤ q → q < ws.length → ∀ P, acc = some P → SubN Cat ws q P → SubN Cat ws q (pushNode s acc p inv).1) ∧
    (∀ q, s.length ≤ q → q < (pushNode s acc p inv).2.length → SubN Cat ws q (pushNode s acc p inv).1) ∧
    (∀ q, n₀ ≤ q → q < s.length → q < ws.length → (∀ P, acc = some P → ¬ SubN Cat ws q P) →
      ¬ SubN Cat ws q (pushNode s acc p inv).1) := by
  rcases acc with _ | P <;> cases inv
  · -- no stack, the crossing forwards: the node of the crossing
    have e : ∀ q, n₀ ≤ q → q < ws.length → occN Cat ws q p false = [] := fun q h1 h2 => occN_lt hF hb h2 (by omega) _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro q h1 h2 kd kd' a _; simp [pushNode, e q h1 h2] at a
    · intro _ _ _ P h _; cases h
    · intro q h1 h2; simp [pushNode] at h2; omega
    · intro q h1 _ h3 _ ⟨kd, h⟩; simp [pushNode, e q h1 h3] at h
  · -- no stack, the crossing the other way: its dual
    obtain ⟨hn, hl⟩ := getD_ext_append' (s := s) (more := [.dual p]) (by simpa [pushNode] using hW) (i := 0) (by simp)
    simp only [Nat.add_zero, List.getD_cons_zero] at hn hl
    have e : ∀ q, n₀ ≤ q → q < ws.length → occN Cat ws q s.length false =
        (if s.length = q then [(0, false)] else []) := by
      intro q h1 h2
      rw [occN_dual hF hb hl h2 hn, occN_lt hF hb h2 (by omega), List.append_nil]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro q h1 h2 kd kd' a b
      simp only [pushNode] at a b
      rw [e q h1 h2] at a b
      split_ifs at a b <;> simp_all
    · intro _ _ _ P h _; cases h
    · intro q h1 h2
      simp only [pushNode, List.length_append, List.length_singleton] at h2 ⊢
      have hq : q = s.length := by omega
      subst hq
      exact ⟨(0, false), by rw [e _ (by omega) hl]; simp⟩
    · intro q h1 h2 h3 _ ⟨kd, h⟩
      simp only [pushNode] at h
      rw [e q h1 h3, if_neg (by omega)] at h
      simp at h
  · -- a stack, the crossing forwards: a concatenation
    obtain ⟨hn, hl⟩ := getD_ext_append' (s := s) (more := [.cat p P]) (by simpa [pushNode] using hW) (i := 0) (by simp)
    simp only [Nat.add_zero, List.getD_cons_zero] at hn hl
    have hP := hacc P rfl
    have e : ∀ q, n₀ ≤ q → q < ws.length → occN Cat ws q s.length false =
        (if s.length = q then [(0, false)] else []) ++
          (occN Cat ws q P false).map fun kd => (kd.1 + plusLen Cat ws p, kd.2) := by
      intro q h1 h2
      rw [occN_cat hF hb hl h2 hn, occN_lt hF hb h2 (by omega), List.append_nil]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro q h1 h2 kd kd' a b
      simp only [pushNode] at a b
      rw [e q h1 h2] at a b
      by_cases hq : s.length = q
      · subst hq
        rw [occN_lt hF hb h2 hP] at a b
        simp at a b; rw [a, b]
      · rw [if_neg hq, List.nil_append, mem_shift] at a b
        obtain ⟨ha1, ha2⟩ := a
        obtain ⟨hb1, hb2⟩ := b
        have := hLin P rfl q h1 h2 _ _ ha2 hb2
        simp only [Prod.mk.injEq] at this
        exact Prod.ext (by omega) this.2
    · intro q h1 h2 P' hP' ⟨kd, h⟩
      cases hP'
      have hqP : q ≤ P := by
        by_contra hc
        rw [occN_lt hF hb h2 (by omega)] at h; simp at h
      refine ⟨(kd.1 + plusLen Cat ws p, kd.2), ?_⟩
      simp only [pushNode]
      rw [e q h1 h2, if_neg (by omega)]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨kd, h, rfl⟩)
    · intro q h1 h2
      simp only [pushNode, List.length_append, List.length_singleton] at h2 ⊢
      have hq : q = s.length := by omega
      subst hq
      exact ⟨(0, false), by rw [e _ (by omega) hl]; simp⟩
    · intro q h1 h2 h3 hns ⟨kd, h⟩
      simp only [pushNode] at h
      rw [e q h1 h3, if_neg (by omega), List.nil_append] at h
      obtain ⟨kd', h', -⟩ := List.mem_map.mp h
      exact hns P rfl ⟨kd', h'⟩
  · -- a stack, the crossing the other way: a dual and a concatenation
    obtain ⟨hn₁, hl₁⟩ := getD_ext_append' (s := s) (more := [.dual p, .cat s.length P])
      (by simpa [pushNode] using hW) (i := 0) (by simp)
    obtain ⟨hn₂, hl₂⟩ := getD_ext_append' (s := s) (more := [.dual p, .cat s.length P])
      (by simpa [pushNode] using hW) (i := 1) (by simp)
    simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ] at hn₁ hl₁ hn₂ hl₂
    have hP := hacc P rfl
    have eD : ∀ q, n₀ ≤ q → q < ws.length → occN Cat ws q s.length false =
        (if s.length = q then [(0, false)] else []) := by
      intro q h1 h2
      rw [occN_dual hF hb hl₁ h2 hn₁, occN_lt hF hb h2 (by omega), List.append_nil]
    have e : ∀ q, n₀ ≤ q → q < ws.length → occN Cat ws q (s.length + 1) false =
        (if s.length + 1 = q then [(0, false)] else []) ++ (if s.length = q then [(0, false)] else []) ++
          (occN Cat ws q P false).map fun kd => (kd.1 + plusLen Cat ws s.length, kd.2) := by
      intro q h1 h2
      rw [occN_cat hF hb hl₂ h2 hn₂, eD q h1 h2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro q h1 h2 kd kd' a b
      simp only [pushNode] at a b
      rw [e q h1 h2] at a b
      by_cases hq : s.length + 1 = q
      · subst hq
        rw [occN_lt hF hb h2 (n := P) (by omega), if_neg (show ¬ s.length = s.length + 1 by omega)] at a b
        simp at a b; rw [a, b]
      · by_cases hq' : s.length = q
        · subst hq'
          rw [occN_lt hF hb h2 hP, if_neg hq] at a b
          simp at a b; rw [a, b]
        · rw [if_neg hq, if_neg hq', List.nil_append, List.nil_append, mem_shift] at a b
          obtain ⟨ha1, ha2⟩ := a
          obtain ⟨hb1, hb2⟩ := b
          have := hLin P rfl q h1 h2 _ _ ha2 hb2
          simp only [Prod.mk.injEq] at this
          exact Prod.ext (by omega) this.2
    · intro q h1 h2 P' hP' ⟨kd, h⟩
      cases hP'
      have hqP : q ≤ P := by
        by_contra hc
        rw [occN_lt hF hb h2 (by omega)] at h; simp at h
      refine ⟨(kd.1 + plusLen Cat ws s.length, kd.2), ?_⟩
      simp only [pushNode]
      rw [e q h1 h2, if_neg (by omega), if_neg (by omega)]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨kd, h, rfl⟩)
    · intro q h1 h2
      simp only [pushNode, List.length_append, List.length_cons, List.length_nil] at h2 ⊢
      by_cases hq : q = s.length + 1
      · subst hq; exact ⟨(0, false), by rw [e _ (by omega) hl₂]; simp⟩
      · have hq' : q = s.length := by omega
        subst hq'
        exact ⟨(0, false), by rw [e _ (by omega) hl₁]; simp⟩
    · intro q h1 h2 h3 hns ⟨kd, h⟩
      simp only [pushNode] at h
      rw [e q h1 h3, if_neg (by omega), if_neg (by omega), List.nil_append, List.nil_append] at h
      obtain ⟨kd', h', -⟩ := List.mem_map.mp h
      exact hns P rfl ⟨kd', h'⟩

/-- **The readout leaf absorbing a stack** (its node `s.length + 2`): a new node of the stack occurs in the dual of
the stack and in the stack; each of the three new nodes once; no other new node. -/
theorem absorb_occ {s : WordProgram} {P z : ℕ} (hW : ∃ m, ws = (s ++ absorbNodes s P z false) ++ m)
    (hn₀ : n₀ ≤ s.length) (hz : z < n₀) (hP : P < s.length) :
    (∀ q, n₀ ≤ q → q < ws.length → q ≠ s.length → q ≠ s.length + 1 → q ≠ s.length + 2 → ∀ kd,
      kd ∈ occN Cat ws q (s.length + 2) false ↔ kd ∈ occN Cat ws q P true ∨
        (plusLen Cat ws (s.length + 1) ≤ kd.1 ∧ (kd.1 - plusLen Cat ws (s.length + 1), kd.2) ∈ occN Cat ws q P false)) ∧
    (∀ q, (q = s.length ∨ q = s.length + 1 ∨ q = s.length + 2) → q < ws.length → ∀ kd kd',
      kd ∈ occN Cat ws q (s.length + 2) false → kd' ∈ occN Cat ws q (s.length + 2) false → kd = kd') := by
  have g := fun i (hi : i < 3) => getD_ext_append' (s := s) (more := absorbNodes s P z false) hW (i := i)
    (by simp [absorbNodes]; omega)
  obtain ⟨hn0, hl0⟩ := g 0 (by omega)
  obtain ⟨hn1, hl1⟩ := g 1 (by omega)
  obtain ⟨hn2, hl2⟩ := g 2 (by omega)
  simp only [absorbNodes, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, List.getD_cons_zero,
    List.getD_cons_succ] at hn0 hn1 hn2
  have e0 : ∀ q, q < ws.length → occN Cat ws q s.length false =
      (if s.length = q then [(0, false)] else []) ++ occN Cat ws q P true := fun q hq => occN_dual hF hb hl0 hq hn0
  have e1 : ∀ q, q < ws.length → occN Cat ws q (s.length + 1) false =
      (if s.length + 1 = q then [(0, false)] else []) ++ occN Cat ws q s.length false ++
        (occN Cat ws q z false).map fun kd => (kd.1 + plusLen Cat ws s.length, kd.2) :=
    fun q hq => occN_cat hF hb hl1 hq hn1
  have e2 : ∀ q, q < ws.length → occN Cat ws q (s.length + 2) false =
      (if s.length + 2 = q then [(0, false)] else []) ++ occN Cat ws q (s.length + 1) false ++
        (occN Cat ws q P false).map fun kd => (kd.1 + plusLen Cat ws (s.length + 1), kd.2) :=
    fun q hq => occN_cat hF hb hl2 hq hn2
  refine ⟨?_, ?_⟩
  · intro q h1 h2 hq0 hq1 hq2 kd
    rw [e2 q h2, e1 q h2, e0 q h2, occN_lt hF hb h2 (n := z) (by omega), if_neg (Ne.symm hq2),
      if_neg (Ne.symm hq1), if_neg (Ne.symm hq0)]
    simp only [List.nil_append, List.map_nil, List.append_nil, List.mem_append, mem_shift]
  · intro q hq h2 kd kd' a b
    rw [e2 q h2, e1 q h2, e0 q h2, occN_lt hF hb h2 (n := z) (by omega)] at a b
    rcases hq with rfl | rfl | rfl
    · rw [occN_lt hF hb h2 (n := P) hP true, occN_lt hF hb h2 (n := P) hP false] at a b
      simp at a b; rw [a, b]
    · rw [occN_lt hF hb h2 (n := P) (by omega) true, occN_lt hF hb h2 (n := P) (by omega) false] at a b
      simp at a b; rw [a, b]
    · rw [occN_lt hF hb h2 (n := P) (by omega) true, occN_lt hF hb h2 (n := P) (by omega) false] at a b
      simp at a b; rw [a, b]

end SymPlGH.Paper.Section14Record
