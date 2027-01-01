module

public import SymPlGH.Paper.Section14RecordPlusRunsChain

/-!
# The boundaries of a compressed expression by spans (Section 14.10, Lemma 14.47; Lemma 14.23)

The letters read by the source and the target of a compressed expression (`runSrc`, `runTgt`) are found without
listing them, from the lengths of the ports alone: the number of letters of each side (`spanSrcLen`, `spanTgtLen`),
the letter at a place (`spanSrcAt`, `spanTgtAt`), and the places of a letter, at most two at a bend
(`spanSrcIdx`, `spanTgtIdx`). Each is a recursion over the expression, its leaves read as spans of consecutive
letters of their ports (`spanSrcAt_eq`, `mem_spanSrcIdx`, and the same for the targets).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Spans

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

/-- **The number of letters of the source.** -/
def spanSrcLen : CExpr S → ℕ
  | .occ k => (S.input k).length
  | .read _ => 1
  | .select ls => ls.length
  | .table _ s _ => (portWordAt ws s).length
  | .identity w => (portWordAt ws w).length
  | .cup _ => 0
  | .cap w => (portWordAt ws w).length + (portWordAt ws w).length
  | .comp f _ => spanSrcLen f
  | .tensor f g => spanSrcLen f + spanSrcLen g

/-- **The number of letters of the target.** -/
def spanTgtLen : CExpr S → ℕ
  | .occ k => (S.output k).length
  | .read _ => 1
  | .select ls => ls.length
  | .table _ _ t => (portWordAt ws t).length
  | .identity w => (portWordAt ws w).length
  | .cup w => (portWordAt ws w).length + (portWordAt ws w).length
  | .cap _ => 0
  | .comp _ g => spanTgtLen g
  | .tensor f g => spanTgtLen f + spanTgtLen g

theorem span_length_lettersAt (o m : ℕ) (b : Bool) : (lettersAt o m b).length = m := by simp [lettersAt]

theorem spanSrcLen_eq : ∀ (c : CExpr S) (o : ℕ), (runSrc ws c o).length = spanSrcLen ws c
  | .comp f _, o => spanSrcLen_eq f o
  | .tensor f g, o => by simp [runSrc, spanSrcLen, spanSrcLen_eq f, spanSrcLen_eq g]
  | .occ _, _ | .read _, _ | .select _, _ | .table _ _ _, _ | .identity _, _ | .cup _, _ | .cap _, _ => by
      simp [runSrc, spanSrcLen, lettersAt]

theorem spanTgtLen_eq : ∀ (c : CExpr S) (o : ℕ), (runTgt ws c o).length = spanTgtLen ws c
  | .comp _ g, _ => spanTgtLen_eq g _
  | .tensor f g, o => by simp [runTgt, spanTgtLen, spanTgtLen_eq f, spanTgtLen_eq g]
  | .occ _, _ | .read _, _ | .select _, _ | .table _ _ _, _ | .identity _, _ | .cup _, _ | .cap _, _ => by
      simp [runTgt, spanTgtLen, lettersAt]

/-- The letter at the place `k` of a span of `m` letters of the leaf `o`, read with the flag `b`. -/
def spanAt (o m : ℕ) (b : Bool) (k : ℕ) : Option ((ℕ × ℕ) × Bool) := if k < m then some ((o, k), b) else none

/-- The letter at the place `k` of a span of `m` letters of the leaf `o`, read backwards, with the flag `b`. -/
def spanAtRev (o m : ℕ) (b : Bool) (k : ℕ) : Option ((ℕ × ℕ) × Bool) :=
  if k < m then some ((o, m - 1 - k), b) else none

theorem span_lettersAt_getElem? (o m : ℕ) (b : Bool) (k : ℕ) : (lettersAt o m b)[k]? = spanAt o m b k := by
  unfold lettersAt spanAt
  split
  · simp [*]
  · simp; omega

theorem span_lettersAt_rev_getElem? (o m : ℕ) (b : Bool) (k : ℕ) :
    (lettersAt o m b).reverse[k]? = spanAtRev o m b k := by
  unfold spanAtRev
  split
  · rw [List.getElem?_reverse (by simpa [span_length_lettersAt] using ‹k < m›), span_lettersAt_getElem?, span_length_lettersAt]
    unfold spanAt; rw [if_pos (by omega)]
  · rw [List.getElem?_eq_none (by simp [span_length_lettersAt]; omega)]

/-- **The letter at the place `k` of the source.** -/
def spanSrcAt : CExpr S → ℕ → ℕ → Option ((ℕ × ℕ) × Bool)
  | .occ k', o, k => spanAt o (S.input k').length false k
  | .read _, o, k => spanAt o 1 false k
  | .select ls, o, k => spanAt o ls.length false k
  | .table _ s _, o, k => spanAt o (portWordAt ws s).length false k
  | .identity w, o, k => spanAt o (portWordAt ws w).length false k
  | .cup _, _, _ => none
  | .cap w, o, k => if k < (portWordAt ws w).length then spanAtRev o (portWordAt ws w).length true k
      else spanAt o (portWordAt ws w).length false (k - (portWordAt ws w).length)
  | .comp f _, o, k => spanSrcAt f o k
  | .tensor f g, o, k => if k < spanSrcLen ws f then spanSrcAt f o k
      else spanSrcAt g (o + leafCount f) (k - spanSrcLen ws f)

/-- **The letter at the place `k` of the target.** -/
def spanTgtAt : CExpr S → ℕ → ℕ → Option ((ℕ × ℕ) × Bool)
  | .occ k', o, k => if k < (S.output k').length then some ((o, (S.input k').length + k), false) else none
  | .read _, o, k => if k < 1 then some ((o, 1), false) else none
  | .select ls, o, k => if k < ls.length then some ((o, ls.length + k), false) else none
  | .table _ s t, o, k => if k < (portWordAt ws t).length then some ((o, (portWordAt ws s).length + k), false)
      else none
  | .identity w, o, k => spanAt o (portWordAt ws w).length false k
  | .cup w, o, k => if k < (portWordAt ws w).length then spanAt o (portWordAt ws w).length false k
      else spanAtRev o (portWordAt ws w).length true (k - (portWordAt ws w).length)
  | .cap _, _, _ => none
  | .comp f g, o, k => spanTgtAt g (o + leafCount f) k
  | .tensor f g, o, k => if k < spanTgtLen ws f then spanTgtAt f o k
      else spanTgtAt g (o + leafCount f) (k - spanTgtLen ws f)

theorem getElem?_append_split {α : Type} (l l' : List α) (k : ℕ) :
    (l ++ l')[k]? = if k < l.length then l[k]? else l'[k - l.length]? := by
  split
  · exact List.getElem?_append_left ‹_›
  · exact List.getElem?_append_right (by omega)

theorem range_map_getElem? (m : ℕ) (f : ℕ → (ℕ × ℕ) × Bool) (k : ℕ) :
    ((List.range m).map f)[k]? = if k < m then some (f k) else none := by
  split
  · simp [*]
  · simp; omega

theorem spanSrcAt_eq : ∀ (c : CExpr S) (o k : ℕ), spanSrcAt ws c o k = (runSrc ws c o)[k]?
  | .comp f _, o, k => spanSrcAt_eq f o k
  | .tensor f g, o, k => by
      simp only [spanSrcAt, runSrc, getElem?_append_split, spanSrcLen_eq, spanSrcAt_eq f, spanSrcAt_eq g]
  | .occ _, o, k | .read _, o, k | .select _, o, k | .table _ _ _, o, k | .identity _, o, k => by
      simp only [spanSrcAt, runSrc, span_lettersAt_getElem?]
  | .cup _, o, k => by simp [spanSrcAt, runSrc]
  | .cap w, o, k => by
      simp only [spanSrcAt, runSrc, getElem?_append_split, List.length_reverse, span_length_lettersAt,
        span_lettersAt_rev_getElem?, span_lettersAt_getElem?]

theorem spanTgtAt_eq : ∀ (c : CExpr S) (o k : ℕ), spanTgtAt ws c o k = (runTgt ws c o)[k]?
  | .comp f g, o, k => spanTgtAt_eq g _ k
  | .tensor f g, o, k => by
      simp only [spanTgtAt, runTgt, getElem?_append_split, spanTgtLen_eq, spanTgtAt_eq f, spanTgtAt_eq g]
  | .occ _, o, k | .select _, o, k | .table _ _ _, o, k => by
      simp only [spanTgtAt, runTgt, range_map_getElem?]
  | .read _, o, k => by
      simp only [spanTgtAt, runTgt]
      rcases k with _ | k <;> simp
  | .identity _, o, k => by simp only [spanTgtAt, runTgt, span_lettersAt_getElem?]
  | .cap _, o, k => by simp [spanTgtAt, runTgt]
  | .cup w, o, k => by
      simp only [spanTgtAt, runTgt, getElem?_append_split, span_length_lettersAt, span_lettersAt_rev_getElem?,
        span_lettersAt_getElem?]

/-! ## The places of a letter -/

/-- The places of the letter `x` in a span of `m` letters of the leaf `o`. -/
def spanIdx (o m : ℕ) (b : Bool) (x : ℕ × ℕ) : List (ℕ × Bool) :=
  if x.1 = o ∧ x.2 < m then [(x.2, b)] else []

/-- The places of the letter `x` in a span of `m` letters of the leaf `o`, read backwards. -/
def spanIdxRev (o m : ℕ) (b : Bool) (x : ℕ × ℕ) : List (ℕ × Bool) :=
  if x.1 = o ∧ x.2 < m then [(m - 1 - x.2, b)] else []

/-- The places of the letter `x` in the target letters `(o, a + k)`, `k < m`, of a leaf. -/
def spanIdxOff (o a m : ℕ) (x : ℕ × ℕ) : List (ℕ × Bool) :=
  if x.1 = o ∧ a ≤ x.2 ∧ x.2 < a + m then [(x.2 - a, false)] else []

/-- **The places of a letter in the source**, with their flags. -/
def spanSrcIdx : CExpr S → ℕ → ℕ × ℕ → List (ℕ × Bool)
  | .occ k', o, x => spanIdx o (S.input k').length false x
  | .read _, o, x => spanIdx o 1 false x
  | .select ls, o, x => spanIdx o ls.length false x
  | .table _ s _, o, x => spanIdx o (portWordAt ws s).length false x
  | .identity w, o, x => spanIdx o (portWordAt ws w).length false x
  | .cup _, _, _ => []
  | .cap w, o, x => spanIdxRev o (portWordAt ws w).length true x ++
      (spanIdx o (portWordAt ws w).length false x).map fun kb => (kb.1 + (portWordAt ws w).length, kb.2)
  | .comp f _, o, x => spanSrcIdx f o x
  | .tensor f g, o, x => spanSrcIdx f o x ++
      (spanSrcIdx g (o + leafCount f) x).map fun kb => (kb.1 + spanSrcLen ws f, kb.2)

/-- **The places of a letter in the target**, with their flags. -/
def spanTgtIdx : CExpr S → ℕ → ℕ × ℕ → List (ℕ × Bool)
  | .occ k', o, x => spanIdxOff o (S.input k').length (S.output k').length x
  | .read _, o, x => spanIdxOff o 1 1 x
  | .select ls, o, x => spanIdxOff o ls.length ls.length x
  | .table _ s t, o, x => spanIdxOff o (portWordAt ws s).length (portWordAt ws t).length x
  | .identity w, o, x => spanIdx o (portWordAt ws w).length false x
  | .cup w, o, x => spanIdx o (portWordAt ws w).length false x ++
      (spanIdxRev o (portWordAt ws w).length true x).map fun kb => (kb.1 + (portWordAt ws w).length, kb.2)
  | .cap _, _, _ => []
  | .comp f g, o, x => spanTgtIdx g (o + leafCount f) x
  | .tensor f g, o, x => spanTgtIdx f o x ++
      (spanTgtIdx g (o + leafCount f) x).map fun kb => (kb.1 + spanTgtLen ws f, kb.2)

theorem mem_spanIdx (o m : ℕ) (b : Bool) (x : ℕ × ℕ) (k : ℕ) (b' : Bool) :
    (k, b') ∈ spanIdx o m b x ↔ spanAt o m b k = some (x, b') := by
  obtain ⟨x1, x2⟩ := x
  unfold spanIdx spanAt
  constructor
  · intro h
    split at h
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rename_i hc
      obtain ⟨rfl, hc⟩ := hc
      simp [hc]
    · simp at h
  · intro h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      simp [*]
    · simp at h

theorem mem_spanIdxRev (o m : ℕ) (b : Bool) (x : ℕ × ℕ) (k : ℕ) (b' : Bool) :
    (k, b') ∈ spanIdxRev o m b x ↔ spanAtRev o m b k = some (x, b') := by
  obtain ⟨x1, x2⟩ := x
  unfold spanIdxRev spanAtRev
  constructor
  · intro h
    split at h
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rename_i hc
      obtain ⟨rfl, hc⟩ := hc
      rw [if_pos (by omega)]
      simp only [Option.some.injEq, Prod.mk.injEq, true_and, and_true]
      omega
    · simp at h
  · intro h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      rw [if_pos (by omega)]
      simp only [List.mem_singleton, Prod.mk.injEq, and_true]
      omega
    · simp at h

theorem mem_spanIdxOff (o a m : ℕ) (x : ℕ × ℕ) (k : ℕ) (b' : Bool) :
    (k, b') ∈ spanIdxOff o a m x ↔ (if k < m then some ((o, a + k), false) else none) = some (x, b') := by
  obtain ⟨x1, x2⟩ := x
  unfold spanIdxOff
  constructor
  · intro h
    split at h
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rename_i hc
      obtain ⟨rfl, h1, h2⟩ := hc
      rw [if_pos (by omega)]
      simp only [Option.some.injEq, Prod.mk.injEq, true_and, and_true]
      omega
    · simp at h
  · intro h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      rw [if_pos (by omega)]
      simp only [List.mem_singleton, Prod.mk.injEq, and_true]
      omega
    · simp at h

theorem mem_shift_iff (l : List (ℕ × Bool)) (d k : ℕ) (b : Bool) :
    (k, b) ∈ l.map (fun kb => (kb.1 + d, kb.2)) ↔ d ≤ k ∧ (k - d, b) ∈ l := by
  simp only [List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨k', b'⟩, h, rfl, rfl⟩
    simpa using h
  · rintro ⟨hd, h⟩
    exact ⟨(k - d, b), h, by omega, rfl⟩

theorem spanAt_lt {o m : ℕ} {b : Bool} {k : ℕ} {y : (ℕ × ℕ) × Bool} (h : spanAt o m b k = some y) : k < m := by
  unfold spanAt at h; split at h <;> simp_all

theorem spanAtRev_lt {o m : ℕ} {b : Bool} {k : ℕ} {y : (ℕ × ℕ) × Bool} (h : spanAtRev o m b k = some y) :
    k < m := by
  unfold spanAtRev at h; split at h <;> simp_all

theorem spanSrcAt_lt : ∀ (c : CExpr S) (o k : ℕ) {y : (ℕ × ℕ) × Bool}, spanSrcAt ws c o k = some y →
    k < spanSrcLen ws c := by
  intro c o k y h
  have h' := h
  rw [spanSrcAt_eq] at h'
  rw [← spanSrcLen_eq ws c o]
  exact (List.getElem?_eq_some_iff.mp h').1

theorem spanTgtAt_lt : ∀ (c : CExpr S) (o k : ℕ) {y : (ℕ × ℕ) × Bool}, spanTgtAt ws c o k = some y →
    k < spanTgtLen ws c := by
  intro c o k y h
  have h' := h
  rw [spanTgtAt_eq] at h'
  rw [← spanTgtLen_eq ws c o]
  exact (List.getElem?_eq_some_iff.mp h').1

/-- **The places of a letter in the source** are the places where the source reads it. -/
theorem mem_spanSrcIdx : ∀ (c : CExpr S) (o : ℕ) (x : ℕ × ℕ) (k : ℕ) (b : Bool),
    (k, b) ∈ spanSrcIdx ws c o x ↔ spanSrcAt ws c o k = some (x, b)
  | .comp f _, o, x, k, b => mem_spanSrcIdx f o x k b
  | .tensor f g, o, x, k, b => by
      simp only [spanSrcIdx, spanSrcAt, List.mem_append, mem_shift_iff, mem_spanSrcIdx f, mem_spanSrcIdx g]
      constructor
      · rintro (h | ⟨hd, h⟩)
        · rw [if_pos (spanSrcAt_lt ws f o k h)]; exact h
        · rcases Nat.lt_or_ge k (spanSrcLen ws f) with hk | hk
          · omega
          · rw [if_neg (by omega)]; exact h
      · intro h
        split at h
        · exact Or.inl h
        · exact Or.inr ⟨by omega, h⟩
  | .occ _, o, x, k, b | .read _, o, x, k, b | .select _, o, x, k, b | .table _ _ _, o, x, k, b
  | .identity _, o, x, k, b => by simp only [spanSrcIdx, spanSrcAt, mem_spanIdx]
  | .cup _, o, x, k, b => by simp [spanSrcIdx, spanSrcAt]
  | .cap w, o, x, k, b => by
      simp only [spanSrcIdx, spanSrcAt, List.mem_append, mem_shift_iff, mem_spanIdx, mem_spanIdxRev]
      constructor
      · rintro (h | ⟨hd, h⟩)
        · rw [if_pos (spanAtRev_lt h)]; exact h
        · rw [if_neg (by have := spanAt_lt h; omega)]
          exact h
      · intro h
        split at h
        · exact Or.inl h
        · exact Or.inr ⟨by omega, h⟩

/-- **The places of a letter in the target** are the places where the target reads it. -/
theorem mem_spanTgtIdx : ∀ (c : CExpr S) (o : ℕ) (x : ℕ × ℕ) (k : ℕ) (b : Bool),
    (k, b) ∈ spanTgtIdx ws c o x ↔ spanTgtAt ws c o k = some (x, b)
  | .comp _ g, o, x, k, b => mem_spanTgtIdx g _ x k b
  | .tensor f g, o, x, k, b => by
      simp only [spanTgtIdx, spanTgtAt, List.mem_append, mem_shift_iff, mem_spanTgtIdx f, mem_spanTgtIdx g]
      constructor
      · rintro (h | ⟨hd, h⟩)
        · rw [if_pos (spanTgtAt_lt ws f o k h)]; exact h
        · rcases Nat.lt_or_ge k (spanTgtLen ws f) with hk | hk
          · omega
          · rw [if_neg (by omega)]; exact h
      · intro h
        split at h
        · exact Or.inl h
        · exact Or.inr ⟨by omega, h⟩
  | .occ _, o, x, k, b | .select _, o, x, k, b | .table _ _ _, o, x, k, b => by
      simp only [spanTgtIdx, spanTgtAt, mem_spanIdxOff]
  | .read _, o, x, k, b => by
      simp only [spanTgtIdx, spanTgtAt, mem_spanIdxOff, Nat.add_comm 1 k]
      rcases k with _ | k <;> simp
  | .identity _, o, x, k, b => by simp only [spanTgtIdx, spanTgtAt, mem_spanIdx]
  | .cap _, o, x, k, b => by simp [spanTgtIdx, spanTgtAt]
  | .cup w, o, x, k, b => by
      simp only [spanTgtIdx, spanTgtAt, List.mem_append, mem_shift_iff, mem_spanIdx, mem_spanIdxRev]
      constructor
      · rintro (h | ⟨hd, h⟩)
        · rw [if_pos (spanAt_lt h)]; exact h
        · rw [if_neg (by have := spanAtRev_lt h; omega)]
          exact h
      · intro h
        split at h
        · exact Or.inl h
        · exact Or.inr ⟨by omega, h⟩

end Spans

end SymPlGH.Paper.Section14Record
