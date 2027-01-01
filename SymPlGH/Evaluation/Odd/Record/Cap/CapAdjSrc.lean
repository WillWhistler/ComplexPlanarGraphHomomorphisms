module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapLegRead
public import SymPlGH.Evaluation.Odd.Record.TermAdjointValue
public import SymPlGH.Evaluation.Odd.Record.Cap.CapLocalPos

@[expose] public section

attribute [local simp] Function.swap

/-!
# The label positions of an adjoint expression read from the labels of the expression

Lemma 15.23 (the mirror half reads the inverse twists). Every label position of the adjoint
expression `adjExpr A e` either copies a position of `e`, the slot permutation inverted where marked, or carries the
label `1` of a new identity, or is free (an inner label of an adjoint coupon) (`adjSrcN`). On codes the adjoint
labels satisfy these copies (`srcOK_adjLabels`), on kinds the copies are kinds of `e` (`srcOK_adjKinds`), and the
labels of the adjoint expression whose codes satisfy the copies are exactly the adjoint labels
(`exists_adjLabels_of_srcOK`), each once (`adjLabels_injective`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

/-- The source of a label position of an adjoint expression: a copy of a position (inverted when the flag is set),
the label `1`, or free. -/
inductive AdjSrc where
  | copy (p : ℕ) (b : Bool)
  | one
  | free

/-- A source with its copied position shifted. -/
def AdjSrc.shift (k : ℕ) : AdjSrc → AdjSrc
  | .copy p b => .copy (k + p) b
  | .one => .one
  | .free => .free

/-- A shifted source that is a copy comes from a copy at the unshifted position. -/
theorem AdjSrc.shift_eq_copy {k p : ℕ} {b : Bool} {s : AdjSrc} (h : s.shift k = .copy p b) :
    ∃ p', s = .copy p' b ∧ p = k + p' := by
  cases s with
  | copy p' b' => cases h; exact ⟨p', rfl, rfl⟩
  | one => cases h
  | free => cases h

/-- A shifted source that is the unit was the unit. -/
theorem AdjSrc.shift_eq_one {k : ℕ} {s : AdjSrc} (h : s.shift k = .one) : s = .one := by
  cases s with
  | copy _ _ => cases h
  | one => rfl
  | free => cases h

/-- **A list satisfies the sources** relative to a list `cE`: a copied position carries `f b` of the copied entry, a
position of label `1` carries `o`. -/
def SrcOK {α : Type} (f : Bool → α → α) (o dflt : α) (s : ℕ → AdjSrc) (n : ℕ) (cE c : List α) : Prop :=
  (∀ i p b, i < n → s i = .copy p b → c.getD i dflt = f b (cE.getD p dflt)) ∧
    ∀ i, i < n → s i = .one → c.getD i dflt = o

/-- The sources of a composite `f ; g` read on its adjoint `g† ; f†`. -/
def srcComp (a k : ℕ) (sg sf : ℕ → AdjSrc) (i : ℕ) : AdjSrc :=
  if i = 0 then .copy 0 true else if i - 1 < a then (sg (i - 1)).shift (1 + k) else (sf (i - 1 - a)).shift 1

/-- The sources of a tensor product `f ⊗ g` read on its adjoint `(f† ⊗ 1) ; (1 ⊗ g†)`. -/
def srcTensor (a k : ℕ) (sf sg : ℕ → AdjSrc) (i : ℕ) : AdjSrc :=
  if i = 0 then .copy 0 true else if i = 1 then .copy 1 true else if i < 2 + a then (sf (i - 2)).shift 1
  else if i = 2 + a then .one else if i = 3 + a then .copy (1 + k) true else if i = 4 + a then .one
  else (sg (i - (5 + a))).shift (1 + k)

section Lists

variable {α : Type} {f : Bool → α → α} {o dflt : α}

/-- Reading `x :: (c1 ++ c2)` at `1 + i` inside `c1`. -/
theorem getD_cons_append_left {x : α} {c1 c2 : List α} {i : ℕ} (hi : i < c1.length) :
    (x :: (c1 ++ c2)).getD (1 + i) dflt = c1.getD i dflt := by
  rw [show 1 + i = i + 1 by omega, List.getD_cons_succ, List.getD_append _ _ _ _ hi]

/-- Reading `x :: (c1 ++ c2)` at `1 + |c1| + i` inside `c2`. -/
theorem getD_cons_append_right {x : α} {c1 c2 : List α} (i : ℕ) :
    (x :: (c1 ++ c2)).getD (1 + c1.length + i) dflt = c2.getD i dflt := by
  rw [show 1 + c1.length + i = (c1.length + i) + 1 by omega, List.getD_cons_succ,
    List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]

/-- The source condition for a composite splits into the conditions for the factors. -/
theorem srcOK_comp_iff {a k n2 : ℕ} {sg sf : ℕ → AdjSrc} {y x : α} {cf cg c1 c2 : List α}
    (hk : cf.length = k) (ha : c1.length = a) (hsf : ∀ i p b, i < n2 → sf i = .copy p b → p < k) :
    SrcOK f o dflt (srcComp a k sg sf) (1 + a + n2) (y :: (cf ++ cg)) (x :: (c1 ++ c2)) ↔
      x = f true y ∧ SrcOK f o dflt sg a cg c1 ∧ SrcOK f o dflt sf n2 cf c2 := by
  subst hk ha
  have s0 : srcComp c1.length cf.length sg sf 0 = .copy 0 true := by simp [srcComp]
  have sl : ∀ i, i < c1.length → srcComp c1.length cf.length sg sf (1 + i) = (sg i).shift (1 + cf.length) := by
    intro i hi
    simp only [srcComp, show 1 + i ≠ 0 by omega, ↓reduceIte, show 1 + i - 1 = i by omega, hi]
  have sr : ∀ i, srcComp c1.length cf.length sg sf (1 + c1.length + i) = (sf i).shift 1 := by
    intro i
    simp only [srcComp, show 1 + c1.length + i ≠ 0 by omega, ↓reduceIte, show 1 + c1.length + i - 1 = c1.length + i by
      omega, show ¬ (c1.length + i < c1.length) by omega, Nat.add_sub_cancel_left]
  constructor
  · rintro ⟨hc, ho⟩
    refine ⟨?_, ⟨fun i p b hi hs => ?_, fun i hi hs => ?_⟩, ⟨fun i p b hi hs => ?_, fun i hi hs => ?_⟩⟩
    · simpa using hc 0 0 true (by omega) s0
    · have h := hc (1 + i) (1 + cf.length + p) b (by omega) (by rw [sl i hi, hs]; rfl)
      rwa [getD_cons_append_left hi, getD_cons_append_right] at h
    · have h := ho (1 + i) (by omega) (by rw [sl i hi, hs]; rfl)
      rwa [getD_cons_append_left hi] at h
    · have h := hc (1 + c1.length + i) (1 + p) b (by omega) (by rw [sr i, hs]; rfl)
      rwa [getD_cons_append_right, getD_cons_append_left (hsf i p b hi hs)] at h
    · have h := ho (1 + c1.length + i) (by omega) (by rw [sr i, hs]; rfl)
      rwa [getD_cons_append_right] at h
  · rintro ⟨rfl, ⟨hgc, hgo⟩, ⟨hfc, hfo⟩⟩
    refine ⟨fun i p b hi hs => ?_, fun i hi hs => ?_⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hpos
      · rw [s0] at hs
        cases hs
        simp
      obtain ⟨i, rfl⟩ : ∃ i', i = 1 + i' := ⟨i - 1, by omega⟩
      by_cases hil : i < c1.length
      · rw [sl i hil] at hs
        obtain ⟨p', hs', rfl⟩ := AdjSrc.shift_eq_copy hs
        rw [getD_cons_append_left hil, getD_cons_append_right]
        exact hgc i p' b hil hs'
      · obtain ⟨i, rfl⟩ : ∃ i', i = c1.length + i' := ⟨i - c1.length, by omega⟩
        rw [← Nat.add_assoc, sr i] at hs
        obtain ⟨p', hs', rfl⟩ := AdjSrc.shift_eq_copy hs
        rw [← Nat.add_assoc, getD_cons_append_right, getD_cons_append_left (hsf i p' b (by omega) hs')]
        exact hfc i p' b (by omega) hs'
    · rcases Nat.eq_zero_or_pos i with rfl | hpos
      · rw [s0] at hs; cases hs
      obtain ⟨i, rfl⟩ : ∃ i', i = 1 + i' := ⟨i - 1, by omega⟩
      by_cases hil : i < c1.length
      · rw [sl i hil] at hs
        rw [getD_cons_append_left hil]
        exact hgo i hil (AdjSrc.shift_eq_one hs)
      · obtain ⟨i, rfl⟩ : ∃ i', i = c1.length + i' := ⟨i - c1.length, by omega⟩
        rw [← Nat.add_assoc, sr i] at hs
        rw [← Nat.add_assoc, getD_cons_append_right]
        exact hfo i (by omega) (AdjSrc.shift_eq_one hs)

/-- The entries of the adjoint list of a tensor product. -/
theorem getD_tensorAdj {x b1 o1 b2 o2 : α} {c1 c2 : List α} :
    (x :: ((b1 :: (c1 ++ [o1])) ++ (b2 :: ([o2] ++ c2)))).getD 0 dflt = x ∧
    (x :: ((b1 :: (c1 ++ [o1])) ++ (b2 :: ([o2] ++ c2)))).getD 1 dflt = b1 ∧
    (∀ i, i < c1.length → (x :: ((b1 :: (c1 ++ [o1])) ++ (b2 :: ([o2] ++ c2)))).getD (2 + i) dflt = c1.getD i dflt) ∧
    (x :: ((b1 :: (c1 ++ [o1])) ++ (b2 :: ([o2] ++ c2)))).getD (2 + c1.length) dflt = o1 ∧
    (x :: ((b1 :: (c1 ++ [o1])) ++ (b2 :: ([o2] ++ c2)))).getD (3 + c1.length) dflt = b2 ∧
    (x :: ((b1 :: (c1 ++ [o1])) ++ (b2 :: ([o2] ++ c2)))).getD (4 + c1.length) dflt = o2 ∧
    ∀ i, (x :: ((b1 :: (c1 ++ [o1])) ++ (b2 :: ([o2] ++ c2)))).getD (5 + c1.length + i) dflt = c2.getD i dflt := by
  have hl : (b1 :: (c1 ++ [o1])).length = c1.length + 2 := by simp
  refine ⟨rfl, rfl, fun i hi => ?_, ?_, ?_, ?_, fun i => ?_⟩
  · rw [show 2 + i = (i + 1) + 1 by omega, List.getD_cons_succ, List.getD_append _ _ _ _ (by rw [hl]; omega),
      List.getD_cons_succ, List.getD_append _ _ _ _ hi]
  · rw [show 2 + c1.length = (c1.length + 1) + 1 by omega, List.getD_cons_succ,
      List.getD_append _ _ _ _ (by rw [hl]; omega), List.getD_cons_succ,
      List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
    rfl
  · rw [show 3 + c1.length = (c1.length + 2) + 1 by omega, List.getD_cons_succ,
      List.getD_append_right _ _ _ _ (by rw [hl]), hl, Nat.sub_self]
    rfl
  · rw [show 4 + c1.length = (c1.length + 3) + 1 by omega, List.getD_cons_succ,
      List.getD_append_right _ _ _ _ (by rw [hl]; omega), hl, show c1.length + 3 - (c1.length + 2) = 0 + 1 by omega,
      List.getD_cons_succ]
    rfl
  · rw [show 5 + c1.length + i = (c1.length + 4 + i) + 1 by omega, List.getD_cons_succ,
      List.getD_append_right _ _ _ _ (by rw [hl]; omega), hl,
      show c1.length + 4 + i - (c1.length + 2) = (i + 1) + 1 by omega, List.getD_cons_succ]
    simp

/-- The source condition for a tensor product splits into the conditions for the factors. -/
theorem srcOK_tensor_iff {a k n2 : ℕ} {sf sg : ℕ → AdjSrc} {y x b1 o1 b2 o2 : α} {cf cg c1 c2 : List α}
    (hk : cf.length = k) (hk0 : 0 < k) (ha : c1.length = a)
    (hsf : ∀ i p b, i < a → sf i = .copy p b → p < k) :
    SrcOK f o dflt (srcTensor a k sf sg) (1 + (1 + a + 1) + (1 + 1 + n2)) (y :: (cf ++ cg))
      (x :: ((b1 :: (c1 ++ [o1])) ++ (b2 :: ([o2] ++ c2)))) ↔
      x = f true y ∧ b1 = f true (cf.getD 0 dflt) ∧ o1 = o ∧ b2 = f true (cg.getD 0 dflt) ∧ o2 = o ∧
        SrcOK f o dflt sf a cf c1 ∧ SrcOK f o dflt sg n2 cg c2 := by
  subst hk ha
  obtain ⟨g0, g1, gl, go1, gb2, go2, gr⟩ :=
    getD_tensorAdj (dflt := dflt) (x := x) (b1 := b1) (o1 := o1) (b2 := b2) (o2 := o2) (c1 := c1) (c2 := c2)
  have e1 : (y :: (cf ++ cg)).getD 1 dflt = cf.getD 0 dflt := by
    have := getD_cons_append_left (dflt := dflt) (x := y) (c2 := cg) (i := 0) hk0
    simpa using this
  have e2 : (y :: (cf ++ cg)).getD (1 + cf.length) dflt = cg.getD 0 dflt := by
    simpa using getD_cons_append_right (dflt := dflt) (x := y) (c1 := cf) (c2 := cg) 0
  have s0 : srcTensor c1.length cf.length sf sg 0 = .copy 0 true := by simp [srcTensor]
  have s1 : srcTensor c1.length cf.length sf sg 1 = .copy 1 true := by simp [srcTensor]
  have sl : ∀ i, i < c1.length → srcTensor c1.length cf.length sf sg (2 + i) = (sf i).shift 1 := by
    intro i hi
    simp only [srcTensor, show 2 + i ≠ 0 by omega, show 2 + i ≠ 1 by omega, ↓reduceIte,
      show 2 + i < 2 + c1.length by omega, show 2 + i - 2 = i by omega]
  have so1 : srcTensor c1.length cf.length sf sg (2 + c1.length) = .one := by
    simp only [srcTensor, show 2 + c1.length ≠ 0 by omega, show 2 + c1.length ≠ 1 by omega, ↓reduceIte,
      lt_irrefl]
  have sb2 : srcTensor c1.length cf.length sf sg (3 + c1.length) = .copy (1 + cf.length) true := by
    simp only [srcTensor, show 3 + c1.length ≠ 0 by omega, show 3 + c1.length ≠ 1 by omega, ↓reduceIte,
      show ¬ (3 + c1.length < 2 + c1.length) by omega, show 3 + c1.length ≠ 2 + c1.length by omega]
  have so2 : srcTensor c1.length cf.length sf sg (4 + c1.length) = .one := by
    simp only [srcTensor, show 4 + c1.length ≠ 0 by omega, show 4 + c1.length ≠ 1 by omega, ↓reduceIte,
      show ¬ (4 + c1.length < 2 + c1.length) by omega, show 4 + c1.length ≠ 2 + c1.length by omega,
      show 4 + c1.length ≠ 3 + c1.length by omega]
  have sr : ∀ i, srcTensor c1.length cf.length sf sg (5 + c1.length + i) = (sg i).shift (1 + cf.length) := by
    intro i
    simp only [srcTensor, show 5 + c1.length + i ≠ 0 by omega, show 5 + c1.length + i ≠ 1 by omega, ↓reduceIte,
      show ¬ (5 + c1.length + i < 2 + c1.length) by omega, show 5 + c1.length + i ≠ 2 + c1.length by omega,
      show 5 + c1.length + i ≠ 3 + c1.length by omega, show 5 + c1.length + i ≠ 4 + c1.length by omega,
      show 5 + c1.length + i - (5 + c1.length) = i by omega]
  constructor
  · rintro ⟨hc, ho⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ⟨fun i p b hi hs => ?_, fun i hi hs => ?_⟩, ⟨fun i p b hi hs => ?_, fun i hi hs => ?_⟩⟩
    · have h := hc 0 0 true (by omega) s0
      rwa [g0] at h
    · have h := hc 1 1 true (by omega) s1
      rwa [g1, e1] at h
    · have h := ho (2 + c1.length) (by omega) so1
      rwa [go1] at h
    · have h := hc (3 + c1.length) (1 + cf.length) true (by omega) sb2
      rwa [gb2, e2] at h
    · have h := ho (4 + c1.length) (by omega) so2
      rwa [go2] at h
    · have h := hc (2 + i) (1 + p) b (by omega) (by rw [sl i hi, hs]; rfl)
      rwa [gl i hi, getD_cons_append_left (hsf i p b hi hs)] at h
    · have h := ho (2 + i) (by omega) (by rw [sl i hi, hs]; rfl)
      rwa [gl i hi] at h
    · have h := hc (5 + c1.length + i) (1 + cf.length + p) b (by omega) (by rw [sr i, hs]; rfl)
      rwa [gr i, getD_cons_append_right] at h
    · have h := ho (5 + c1.length + i) (by omega) (by rw [sr i, hs]; rfl)
      rwa [gr i] at h
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, ⟨hfc, hfo⟩, ⟨hgc, hgo⟩⟩
    refine ⟨fun i p b hi hs => ?_, fun i hi hs => ?_⟩
    · rcases Nat.lt_or_ge i 2 with h2 | h2
      · interval_cases i
        · rw [s0] at hs; cases hs; rw [g0]; rfl
        · rw [s1] at hs; cases hs; rw [g1, e1]
      obtain ⟨i, rfl⟩ : ∃ i', i = 2 + i' := ⟨i - 2, by omega⟩
      by_cases hil : i < c1.length
      · rw [sl i hil] at hs
        obtain ⟨p', hs', rfl⟩ := AdjSrc.shift_eq_copy hs
        rw [gl i hil, getD_cons_append_left (hsf i p' b hil hs')]
        exact hfc i p' b hil hs'
      · rcases Nat.lt_or_ge i (c1.length + 3) with h3 | h3
        · have : i = c1.length ∨ i = c1.length + 1 ∨ i = c1.length + 2 := by omega
          rcases this with rfl | rfl | rfl
          · rw [so1] at hs; cases hs
          · rw [show 2 + (c1.length + 1) = 3 + c1.length by omega, sb2] at hs
            cases hs
            rw [show 2 + (c1.length + 1) = 3 + c1.length by omega, gb2, e2]
          · rw [show 2 + (c1.length + 2) = 4 + c1.length by omega, so2] at hs; cases hs
        · obtain ⟨i, rfl⟩ : ∃ i', i = c1.length + 3 + i' := ⟨i - (c1.length + 3), by omega⟩
          rw [show 2 + (c1.length + 3 + i) = 5 + c1.length + i by omega, sr i] at hs
          obtain ⟨p', hs', rfl⟩ := AdjSrc.shift_eq_copy hs
          rw [show 2 + (c1.length + 3 + i) = 5 + c1.length + i by omega, gr i, getD_cons_append_right]
          exact hgc i p' b (by omega) hs'
    · rcases Nat.lt_or_ge i 2 with h2 | h2
      · interval_cases i
        · rw [s0] at hs; cases hs
        · rw [s1] at hs; cases hs
      obtain ⟨i, rfl⟩ : ∃ i', i = 2 + i' := ⟨i - 2, by omega⟩
      by_cases hil : i < c1.length
      · rw [sl i hil] at hs
        rw [gl i hil]
        exact hfo i hil (AdjSrc.shift_eq_one hs)
      · rcases Nat.lt_or_ge i (c1.length + 3) with h3 | h3
        · have : i = c1.length ∨ i = c1.length + 1 ∨ i = c1.length + 2 := by omega
          rcases this with rfl | rfl | rfl
          · exact go1
          · rw [show 2 + (c1.length + 1) = 3 + c1.length by omega, sb2] at hs; cases hs
          · rw [show 2 + (c1.length + 2) = 4 + c1.length by omega, go2]
        · obtain ⟨i, rfl⟩ : ∃ i', i = c1.length + 3 + i' := ⟨i - (c1.length + 3), by omega⟩
          rw [show 2 + (c1.length + 3 + i) = 5 + c1.length + i by omega, sr i] at hs
          rw [show 2 + (c1.length + 3 + i) = 5 + c1.length + i by omega, gr i]
          exact hgo i (by omega) (AdjSrc.shift_eq_one hs)

/-- The copy positions of the sources of a composite are in range. -/
theorem srcComp_lt {a k kg n2 : ℕ} {sg sf : ℕ → AdjSrc} (hg : ∀ i p b, i < a → sg i = .copy p b → p < kg)
    (hf : ∀ i p b, i < n2 → sf i = .copy p b → p < k) {i p : ℕ} {b : Bool} (hi : i < 1 + a + n2)
    (hs : srcComp a k sg sf i = .copy p b) : p < 1 + k + kg := by
  unfold srcComp at hs
  split_ifs at hs with h0 h1
  · cases hs; omega
  · obtain ⟨p', hs', rfl⟩ := AdjSrc.shift_eq_copy hs
    have := hg _ _ _ h1 hs'; omega
  · obtain ⟨p', hs', rfl⟩ := AdjSrc.shift_eq_copy hs
    have := hf _ _ _ (by omega) hs'; omega

/-- The copy positions of the sources of a tensor product are in range. -/
theorem srcTensor_lt {a k kg n2 : ℕ} {sf sg : ℕ → AdjSrc} (hk : 1 ≤ k) (hkg : 1 ≤ kg)
    (hf : ∀ i p b, i < a → sf i = .copy p b → p < k) (hg : ∀ i p b, i < n2 → sg i = .copy p b → p < kg)
    {i p : ℕ} {b : Bool} (hi : i < 1 + (1 + a + 1) + (1 + 1 + n2))
    (hs : srcTensor a k sf sg i = .copy p b) : p < 1 + k + kg := by
  unfold srcTensor at hs
  split_ifs at hs with h0 h1 h2 h3 h4 h5
  · cases hs; omega
  · cases hs; omega
  · obtain ⟨p', hs', rfl⟩ := AdjSrc.shift_eq_copy hs
    have := hf _ _ _ (by omega) hs'; omega
  · cases hs; omega
  · obtain ⟨p', hs', rfl⟩ := AdjSrc.shift_eq_copy hs
    have := hg _ _ _ (by omega) hs'; omega

end Lists

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (A : R.TermAdjoints laws)
variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

/-- **Sources of the adjoint expressions of the coupons**: the positions of the adjoint expression of a coupon
copy its label (inverted) or are free, and the labels satisfying the copies are the adjoint labels, each once. -/
structure AdjSources where
  cs : ∀ k, A.good k → ℕ → AdjSrc
  lt : ∀ k hk i p b, i < Expr.arity (A.expr k hk) → cs k hk i = .copy p b → p < 1
  codes : ∀ k hk g w, SrcOK (R.maskCode code) (code 1) (code 1) (cs k hk) (Expr.arity (A.expr k hk)) [code g]
    (Expr.encode code hr (A.expr k hk) (A.labels k hk g w))
  kinds : ∀ k hk, SrcOK (fun _ κ => κ) 0 0 (cs k hk) (Expr.arity (A.expr k hk)) [0] (Expr.kindIdx (A.expr k hk))
  surj : ∀ k hk g ℓ', SrcOK (R.maskCode code) (code 1) (code 1) (cs k hk) (Expr.arity (A.expr k hk)) [code g]
    (Expr.encode code hr (A.expr k hk) ℓ') → ∃ w, ℓ' = A.labels k hk g w
  labels_inj : ∀ k hk g, Function.Injective (A.labels k hk g)

variable {A code hr} (S : AdjSources A code hr)

/-- **The sources of the label positions of the adjoint expression.** -/
def adjSrcN : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), A.Good e → ℕ → AdjSrc
  | _, _, .coupon k, h => S.cs k h
  | _, _, .id _, _ => fun i => if i = 0 then .copy 0 true else .free
  | _, _, .read _, _ => fun i => if i = 0 then .copy 0 true else if i = 1 then .copy 1 false else .free
  | _, _, .comp f g, h => srcComp (Expr.arity (adjExpr A g h.2)) (Expr.arity f) (adjSrcN g h.2)
      (adjSrcN f h.1)
  | _, _, .tensor f g, h => srcTensor (Expr.arity (adjExpr A f h.1)) (Expr.arity f) (adjSrcN f h.1) (adjSrcN g h.2)

/-- The copied positions are positions of the expression. -/
theorem adjSrcN_lt : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (h : A.Good e) (i p : ℕ) (b : Bool),
    i < Expr.arity (adjExpr A e h) → adjSrcN S e h i = .copy p b → p < Expr.arity e
  | _, _, .coupon k, h, i, p, b, hi, hs => S.lt k h i p b hi hs
  | _, _, .id _, _, i, p, b, _, hs => by
    simp only [adjSrcN] at hs
    split_ifs at hs; cases hs; simp [Expr.arity]
  | _, _, .read _, _, i, p, b, _, hs => by
    simp only [adjSrcN] at hs
    split_ifs at hs <;> cases hs <;> simp [Expr.arity]
  | _, _, .comp f g, h, i, p, b, hi, hs => by
    have := srcComp_lt (fun i p b hi hs => adjSrcN_lt g h.2 i p b hi hs) (fun i p b hi hs => adjSrcN_lt f h.1 i p b hi hs)
      hi hs
    simp only [Expr.arity] at this ⊢; omega
  | _, _, .tensor f g, h, i, p, b, hi, hs => by
    have := srcTensor_lt (R.arity_pos f) (R.arity_pos g) (fun i p b hi hs => adjSrcN_lt f h.1 i p b hi hs)
      (fun i p b hi hs => adjSrcN_lt g h.2 i p b hi hs) hi hs
    simp only [Expr.arity] at this ⊢; omega

/-- **The adjoint labels satisfy the copies on codes.** -/
theorem srcOK_adjLabels : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (h : A.Good e)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (x : adjInner A e h),
    SrcOK (R.maskCode code) (code 1) (code 1) (adjSrcN S e h) (Expr.arity (adjExpr A e h))
      (Expr.encode code hr e ℓ) (Expr.encode code hr (adjExpr A e h) (adjLabels A e h ℓ x))
  | _, _, .coupon k, h, g, x => S.codes k h g x
  | _, _, .id _, _, g, _ => by
    refine ⟨fun i p b hi hs => ?_, fun i hi hs => ?_⟩
    · simp only [adjExpr, Expr.arity] at hi
      obtain rfl : i = 0 := by omega
      simp only [adjSrcN, ↓reduceIte, AdjSrc.copy.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      simp [maskCode, adjExpr, adjLabels, Expr.encode, Expr.invCodeG_code]
    · simp only [adjExpr, Expr.arity] at hi
      obtain rfl : i = 0 := by omega
      simp [adjSrcN] at hs
  | _, _, .read _, _, ℓ, _ => by
    refine ⟨fun i p b hi hs => ?_, fun i hi hs => ?_⟩
    · simp only [adjExpr, Expr.arity] at hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · simp only [adjSrcN, ↓reduceIte, AdjSrc.copy.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        simp [maskCode, adjExpr, adjLabels, Expr.encode, Expr.invCodeG_code]
      · simp only [adjSrcN, one_ne_zero, ↓reduceIte, AdjSrc.copy.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        simp [maskCode, adjExpr, adjLabels, Expr.encode]
    · simp only [adjExpr, Expr.arity] at hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [adjSrcN] at hs
  | _, _, .comp f g, h, ℓ, x => by
    refine (srcOK_comp_iff (Expr.length_encode code hr f ℓ.2.1) (Expr.length_encode code hr _ _)
      (fun i p b hi hs => adjSrcN_lt S f h.1 i p b hi hs)).2 ⟨?_, srcOK_adjLabels g h.2 ℓ.2.2 x.2,
        srcOK_adjLabels f h.1 ℓ.2.1 x.1⟩
    change code ℓ.1⁻¹ = R.maskCode code true (code ℓ.1)
    simp [maskCode, Expr.invCodeG_code]
  | _, _, .tensor f g, h, ℓ, x => by
    refine (srcOK_tensor_iff (Expr.length_encode code hr f ℓ.2.1) (R.arity_pos f) (Expr.length_encode code hr _ _)
      (fun i p b hi hs => adjSrcN_lt S f h.1 i p b hi hs)).2 ⟨?_, ?_, rfl, ?_, rfl,
        srcOK_adjLabels f h.1 ℓ.2.1 x.1, srcOK_adjLabels g h.2 ℓ.2.2 x.2⟩
    · change code ℓ.1⁻¹ = R.maskCode code true (code ℓ.1)
      simp [maskCode, Expr.invCodeG_code]
    · change code (R.topLabel f ℓ.2.1)⁻¹ = R.maskCode code true ((Expr.encode code hr f ℓ.2.1).getD 0 (code 1))
      rw [R.encode_getD_zero code hr f ℓ.2.1 (code 1)]
      simp [maskCode, Expr.invCodeG_code]
    · change code (R.topLabel g ℓ.2.2)⁻¹ = R.maskCode code true ((Expr.encode code hr g ℓ.2.2).getD 0 (code 1))
      rw [R.encode_getD_zero code hr g ℓ.2.2 (code 1)]
      simp [maskCode, Expr.invCodeG_code]

/-- The first kind index of an expression is `0`. -/
theorem getD_kindIdx_zero {u v : List (Fin R.letters)} (e : Expr R.signature u v) :
    (Expr.kindIdx e).getD 0 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, R.kindIdx_head e]
  rfl

/-- **The copies on kinds.** -/
theorem srcOK_adjKinds : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (h : A.Good e),
    SrcOK (fun _ κ => κ) 0 0 (adjSrcN S e h) (Expr.arity (adjExpr A e h)) (Expr.kindIdx e)
      (Expr.kindIdx (adjExpr A e h))
  | _, _, .coupon k, h => S.kinds k h
  | _, _, .id _, _ => by
    refine ⟨fun i p b hi hs => ?_, fun i hi hs => ?_⟩
    · simp only [adjExpr, Expr.arity] at hi
      obtain rfl : i = 0 := by omega
      simp only [adjSrcN, ↓reduceIte, AdjSrc.copy.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      rfl
    · simp only [adjExpr, Expr.arity] at hi
      obtain rfl : i = 0 := by omega
      simp [adjSrcN] at hs
  | _, _, .read _, _ => by
    refine ⟨fun i p b hi hs => ?_, fun i hi hs => ?_⟩
    · simp only [adjExpr, Expr.arity] at hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · simp only [adjSrcN, ↓reduceIte, AdjSrc.copy.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        rfl
      · simp only [adjSrcN, one_ne_zero, ↓reduceIte, AdjSrc.copy.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        rfl
    · simp only [adjExpr, Expr.arity] at hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [adjSrcN] at hs
  | _, _, .comp f g, h => by
    refine (srcOK_comp_iff (Expr.length_kindIdx f) (Expr.length_kindIdx _)
      (fun i p b hi hs => adjSrcN_lt S f h.1 i p b hi hs)).2 ⟨rfl, srcOK_adjKinds g h.2, srcOK_adjKinds f h.1⟩
  | _, _, .tensor f g, h => by
    refine (srcOK_tensor_iff (Expr.length_kindIdx f) (R.arity_pos f) (Expr.length_kindIdx _)
      (fun i p b hi hs => adjSrcN_lt S f h.1 i p b hi hs)).2 ⟨rfl, (getD_kindIdx_zero f).symm, rfl,
        (getD_kindIdx_zero g).symm, rfl, srcOK_adjKinds f h.1, srcOK_adjKinds g h.2⟩

/-- **The inverted copies are slot permutations.** -/
theorem adjSrcN_perm : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (h : A.Good e) (i p : ℕ),
    i < Expr.arity (adjExpr A e h) → adjSrcN S e h i = .copy p true → (Expr.kindIdx e).getD p 0 = 0
  | _, _, .coupon k, h, i, p, hi, hs => by
    cases p <;> rfl
  | _, _, .id _, _, i, p, _, _ => by
    cases p <;> rfl
  | _, _, .read _, _, i, p, _, hs => by
    simp only [adjSrcN] at hs
    split_ifs at hs <;> cases hs
    rfl
  | _, _, .comp f g, h, i, p, hi, hs => by
    change (0 :: (Expr.kindIdx f ++ Expr.kindIdx g)).getD p 0 = 0
    unfold adjSrcN srcComp at hs
    split_ifs at hs with h0 h1
    · cases hs; rfl
    · obtain ⟨p', hs', rfl⟩ := AdjSrc.shift_eq_copy hs
      rw [← Expr.length_kindIdx f, getD_cons_append_right]
      exact adjSrcN_perm g h.2 _ p' h1 hs'
    · obtain ⟨p', hs', rfl⟩ := AdjSrc.shift_eq_copy hs
      have hi' : i - 1 - Expr.arity (adjExpr A g h.2) < Expr.arity (adjExpr A f h.1) := by
        simp only [adjExpr, Expr.arity] at hi; omega
      rw [getD_cons_append_left (by rw [Expr.length_kindIdx]; exact adjSrcN_lt S f h.1 _ p' true hi' hs')]
      exact adjSrcN_perm f h.1 _ p' hi' hs'
  | _, _, .tensor f g, h, i, p, hi, hs => by
    change (0 :: (Expr.kindIdx f ++ Expr.kindIdx g)).getD p 0 = 0
    unfold adjSrcN srcTensor at hs
    split_ifs at hs with h0 h1 h2 h3 h4 h5
    · cases hs; rfl
    · cases hs
      have h1 := getD_cons_append_left (dflt := (0 : Fin (R.letters + 1))) (x := 0) (c2 := Expr.kindIdx g) (i := 0)
        (show 0 < (Expr.kindIdx f).length by rw [Expr.length_kindIdx]; exact R.arity_pos f)
      exact h1.trans (getD_kindIdx_zero f)
    · obtain ⟨p', hs', rfl⟩ := AdjSrc.shift_eq_copy hs
      rw [getD_cons_append_left (by rw [Expr.length_kindIdx]; exact adjSrcN_lt S f h.1 _ p' true (by omega) hs')]
      exact adjSrcN_perm f h.1 _ p' (by omega) hs'
    · cases hs
      rw [← Expr.length_kindIdx f, show 1 + (Expr.kindIdx f).length = 1 + (Expr.kindIdx f).length + 0 by rfl,
        getD_cons_append_right]
      exact getD_kindIdx_zero g
    · obtain ⟨p', hs', rfl⟩ := AdjSrc.shift_eq_copy hs
      have hi' : i - (5 + Expr.arity (adjExpr A f h.1)) < Expr.arity (adjExpr A g h.2) := by
        simp only [adjExpr, Expr.arity] at hi; omega
      rw [← Expr.length_kindIdx f, getD_cons_append_right]
      exact adjSrcN_perm g h.2 _ p' hi' hs'

/-- **The labels satisfying the copies on codes are adjoint labels.** -/
theorem exists_adjLabels_of_srcOK : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (h : A.Good e)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (ℓ' : Expr.Labels R.Perms R.readerCount (adjExpr A e h)),
    SrcOK (R.maskCode code) (code 1) (code 1) (adjSrcN S e h) (Expr.arity (adjExpr A e h))
      (Expr.encode code hr e ℓ) (Expr.encode code hr (adjExpr A e h) ℓ') → ∃ x, ℓ' = adjLabels A e h ℓ x
  | _, _, .coupon k, h, g, ℓ', hs => S.surj k h g ℓ' hs
  | _, _, .id _, _, g, ℓ', hs => by
    have h0 := hs.1 0 0 true (by simp [adjExpr, Expr.arity]) (by simp [adjSrcN])
    change code ℓ' = Expr.invCodeG code (code g) at h0
    rw [Expr.invCodeG_code] at h0
    exact ⟨(), code.injective h0⟩
  | _, _, .read _, _, ℓ, ℓ', hs => by
    obtain ⟨a', r'⟩ := ℓ'
    have h0 := hs.1 0 0 true (by simp [adjExpr, Expr.arity]) (by simp [adjSrcN])
    have h1 := hs.1 1 1 false (by simp [adjExpr, Expr.arity]) (by simp [adjSrcN])
    change code a' = Expr.invCodeG code (code ℓ.1) at h0
    change Expr.readerLetter hr r' = Expr.readerLetter hr ℓ.2 at h1
    rw [Expr.invCodeG_code] at h0
    refine ⟨(), ?_⟩
    change (a', r') = (ℓ.1⁻¹, ℓ.2)
    have hr' : r' = ℓ.2 := Fin.ext (by simpa [Expr.readerLetter] using congrArg Fin.val h1)
    rw [code.injective h0, hr']
  | _, _, .comp f g, h, ℓ, ℓ', hs => by
    obtain ⟨a, lg, lf⟩ := ℓ'
    obtain ⟨ha, hg, hf⟩ := (srcOK_comp_iff (Expr.length_encode code hr f ℓ.2.1) (Expr.length_encode code hr _ _)
      (fun i p b hi hs => adjSrcN_lt S f h.1 i p b hi hs)).1 hs
    obtain ⟨xg, rfl⟩ := exists_adjLabels_of_srcOK g h.2 ℓ.2.2 lg hg
    obtain ⟨xf, rfl⟩ := exists_adjLabels_of_srcOK f h.1 ℓ.2.1 lf hf
    simp only [maskCode, ↓reduceIte, Expr.invCodeG_code] at ha
    obtain rfl := code.injective ha
    exact ⟨(xf, xg), rfl⟩
  | _, _, .tensor f g, h, ℓ, ℓ', hs => by
    obtain ⟨a, ⟨b1, lf, o1⟩, ⟨b2, o2, lg⟩⟩ := ℓ'
    obtain ⟨ha, hb1, ho1, hb2, ho2, hf, hg⟩ := (srcOK_tensor_iff (Expr.length_encode code hr f ℓ.2.1) (R.arity_pos f)
      (Expr.length_encode code hr _ _) (fun i p b hi hs => adjSrcN_lt S f h.1 i p b hi hs)).1 hs
    obtain ⟨xg, rfl⟩ := exists_adjLabels_of_srcOK g h.2 ℓ.2.2 lg hg
    obtain ⟨xf, rfl⟩ := exists_adjLabels_of_srcOK f h.1 ℓ.2.1 lf hf
    rw [R.encode_getD_zero code hr f ℓ.2.1 (code 1)] at hb1
    rw [R.encode_getD_zero code hr g ℓ.2.2 (code 1)] at hb2
    simp only [maskCode, ↓reduceIte, Expr.invCodeG_code] at ha hb1 hb2
    obtain rfl := code.injective ha
    obtain rfl := code.injective hb1
    obtain rfl := code.injective hb2
    obtain rfl := code.injective ho1
    obtain rfl := code.injective ho2
    exact ⟨(xf, xg), rfl⟩

include S in
/-- **Each adjoint labelling arises from one inner labelling.** -/
theorem adjLabels_injective : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (h : A.Good e)
    (ℓ : Expr.Labels R.Perms R.readerCount e), Function.Injective (adjLabels A e h ℓ)
  | _, _, .coupon k, h, g => S.labels_inj k h g
  | _, _, .id _, _, _ => fun _ _ _ => rfl
  | _, _, .read _, _, _ => fun _ _ _ => rfl
  | _, _, .comp f g, h, ℓ => by
    rintro ⟨xf, xg⟩ ⟨yf, yg⟩ hxy
    have h1 : adjLabels A g h.2 ℓ.2.2 xg = adjLabels A g h.2 ℓ.2.2 yg := congrArg (fun z => z.2.1) hxy
    have h2 : adjLabels A f h.1 ℓ.2.1 xf = adjLabels A f h.1 ℓ.2.1 yf := congrArg (fun z => z.2.2) hxy
    rw [adjLabels_injective g h.2 ℓ.2.2 h1, adjLabels_injective f h.1 ℓ.2.1 h2]
  | _, _, .tensor f g, h, ℓ => by
    rintro ⟨xf, xg⟩ ⟨yf, yg⟩ hxy
    have h1 : adjLabels A f h.1 ℓ.2.1 xf = adjLabels A f h.1 ℓ.2.1 yf := congrArg (fun z => z.2.1.2.1) hxy
    have h2 : adjLabels A g h.2 ℓ.2.2 xg = adjLabels A g h.2 ℓ.2.2 yg := congrArg (fun z => z.2.2.2.2) hxy
    rw [adjLabels_injective f h.1 ℓ.2.1 h1, adjLabels_injective g h.2 ℓ.2.2 h2]

/-- **The sources of the adjoint coupons from expressions with the adjoint value** (`TermAdjoints.ofValue`): the first
label copies the label of the coupon inverted, the others are free. -/
def AdjSources.ofValue (good : Fin R.signature.coupons → Prop)
    (V : ∀ k : Fin R.signature.coupons, good k → Expr R.signature (R.signature.output k) (R.signature.input k))
    (hV : ∀ k hk, Expr.value R.letterDim R.signatureMat (V k hk) = R.adj (R.signatureMat k)) :
    AdjSources (TermAdjoints.ofValue (laws := laws) good V hV) code hr where
  cs _ _ i := if i = 0 then .copy 0 true else .free
  lt _ _ i p b _ hs := by
    split_ifs at hs
    cases hs
    exact Nat.one_pos
  codes k hk g w := by
    refine ⟨fun i p b _ hs => ?_, fun i _ hs => ?_⟩
    · change (if i = 0 then AdjSrc.copy 0 true else AdjSrc.free) = _ at hs
      split_ifs at hs with h0
      cases hs
      subst h0
      change code g⁻¹ = R.maskCode code true (code g)
      simp [maskCode, Expr.invCodeG_code]
    · change (if i = 0 then AdjSrc.copy 0 true else AdjSrc.free) = _ at hs
      split_ifs at hs
  kinds k hk := by
    refine ⟨fun i p b _ hs => ?_, fun i _ hs => ?_⟩
    · change (if i = 0 then AdjSrc.copy 0 true else AdjSrc.free) = _ at hs
      split_ifs at hs with h0
      cases hs
      subst h0
      rfl
    · change (if i = 0 then AdjSrc.copy 0 true else AdjSrc.free) = _ at hs
      split_ifs at hs
  surj k hk g ℓ' hs := by
    obtain ⟨a, l1, l2⟩ := ℓ'
    have h0 := hs.1 0 0 true (by change 0 < 1 + _ + _; omega) (by simp)
    change code a = R.maskCode code true (code g) at h0
    simp only [maskCode, ↓reduceIte, Expr.invCodeG_code] at h0
    obtain rfl := code.injective h0
    exact ⟨(l1, l2), rfl⟩
  labels_inj k hk g := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [TermAdjoints.ofValue, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    rfl

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
