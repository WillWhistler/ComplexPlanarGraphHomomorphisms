module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreePrintOps

/-!
# The growth of the coded trees under one step

Lemma 15.24 (the two trees are printed in polynomial time).

A step of a coded tree at one position adds at most one token per position type and the new
position types (`length_substFTN_fst`, `length_substFTN_snd`), and its numbers stay below fixed
powers of two when the numbers it reads do (`okN_substFTN`). The node numbers are bounded by
`num_lt`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

/-- The numbers of a word lie below `2 ^ β`. -/
def OkN (β : ℕ) (l : List ℕ) : Prop := ∀ x ∈ l, x < 2 ^ β

/-- The bound `OkN` is monotone in the bit width. -/
theorem okN_mono {β β' : ℕ} (h : β ≤ β') {l : List ℕ} (hl : OkN β l) : OkN β' l :=
  fun x hx => lt_of_lt_of_le (hl x hx) (Nat.pow_le_pow_right (by omega) h)

/-- The bound `OkN` is closed under concatenation. -/
theorem okN_append {β : ℕ} {l l' : List ℕ} (h : OkN β l) (h' : OkN β l') : OkN β (l ++ l') := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · exact h' x hx

/-- The bound `OkN` is closed under prefixes. -/
theorem okN_take {β : ℕ} {l : List ℕ} (h : OkN β l) (n : ℕ) : OkN β (l.take n) :=
  fun x hx => h x (List.mem_of_mem_take hx)

/-- The bound `OkN` is closed under suffixes. -/
theorem okN_drop {β : ℕ} {l : List ℕ} (h : OkN β l) (n : ℕ) : OkN β (l.drop n) :=
  fun x hx => h x (List.mem_of_mem_drop hx)

/-- Every entry of a list satisfying `OkN β` is below `2 ^ β`. -/
theorem getD_lt_pow {β : ℕ} {l : List ℕ} (h : OkN β l) (i : ℕ) : l.getD i 0 < 2 ^ β := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => simp
  | some x => exact h x (List.mem_of_getElem? hi)

/-- **The node numbers are bounded.** -/
theorem num_lt {β B t a b c : ℕ} (ht : t ≤ 7) (ha : a < 2 ^ (β + 1)) (hb : b < 2 ^ β) (hc : c ≤ 2 ^ B) :
    2 * (t + 8 * (a + c * b)) + 1 < 2 ^ (β + B + 8) := by
  have hP : 1 ≤ 2 ^ β := Nat.one_le_two_pow
  have hQ : 1 ≤ 2 ^ B := Nat.one_le_two_pow
  have e1 : 2 ^ (β + 1) = 2 * 2 ^ β := by rw [pow_succ]; ring
  have e2 : 2 ^ (β + B + 8) = 256 * (2 ^ β * 2 ^ B) := by rw [pow_add, pow_add]; ring
  rw [e2]
  rw [e1] at ha
  have h1 : c * b ≤ 2 ^ B * 2 ^ β := Nat.mul_le_mul hc hb.le
  have h2 : 2 ^ β ≤ 2 ^ β * 2 ^ B := Nat.le_mul_of_pos_right _ hQ
  nlinarith

/-- The leaf rewriting keeps the tokens or writes those of a replacement. -/
theorem mem_leafGo (F : ℕ → Option (List ℕ)) :
    ∀ (i : ℕ) (l : List ℕ) (x : ℕ), x ∈ leafGo F i l → x ∈ l ∨ ∃ j X, F j = some X ∧ x ∈ X
  | _, [], _, h => by simp [leafGo] at h
  | i, t :: l, x, h => by
    simp only [leafGo] at h
    split_ifs at h with ht
    · rcases List.mem_append.mp h with h | h
      · cases hF : F i with
        | none =>
          rw [hF] at h
          simp at h
          exact Or.inl (by simp [h])
        | some X =>
          rw [hF] at h
          exact Or.inr ⟨i, X, hF, h⟩
      · rcases mem_leafGo F (i + 1) l x h with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h
    · rcases List.mem_cons.mp h with h | h
      · exact Or.inl (by simp [h])
      · rcases mem_leafGo F i l x h with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h

/-- Leaf rewriting from `i` with the substitution at `p` gives at most the original length, plus
    the slots from `i` on, plus the inserted length when `i ≤ p`. -/
theorem length_leafGo_substAt (tw : ℕ → ℕ) (p ν : ℕ) (N ts : List ℕ) :
    ∀ (i : ℕ) (l : List ℕ), (leafGo (substAt tw p ν N ts) i l).length ≤
      l.length + (ts.length - i) + (if i ≤ p then N.length else 0)
  | _, [] => by simp [leafGo]
  | i, t :: l => by
    have ih := length_leafGo_substAt tw p ν N ts (i + 1) l
    have ih' := length_leafGo_substAt tw p ν N ts i l
    by_cases ht : t % 2 = 0
    · simp only [leafGo, ht, ↓reduceIte, List.length_append, List.length_cons]
      by_cases hip : i = p
      · subst hip
        have hpc : ((substAt tw i ν N ts i).getD [t]).length = N.length + 1 := by simp [substAt]
        rw [ite_eq_right (by omega)] at ih
        rw [hpc, ite_eq_left le_rfl]
        omega
      · by_cases h2 : i < p ∧ i < ts.length
        · have hpc : ((substAt tw p ν N ts i).getD [t]).length = 2 := by
            simp only [substAt, hip, ite_false]
            rw [ite_eq_left h2]
            rfl
          rw [ite_eq_left (show i + 1 ≤ p by omega)] at ih
          rw [hpc, ite_eq_left (show i ≤ p by omega)]
          omega
        · have hpc : ((substAt tw p ν N ts i).getD [t]).length = 1 := by
            simp only [substAt, hip, ite_false]
            rw [ite_eq_right h2]
            rfl
          rw [hpc]
          split_ifs at ih ⊢ <;> omega
    · simp only [leafGo, ht, ↓reduceIte, List.length_cons]
      split_ifs at ih' ⊢ <;> omega

/-- **A step adds at most one token per position type and the new types.** -/
theorem length_substFTN_fst (tw : ℕ → ℕ) (p ν : ℕ) (N : List ℕ) (A : List ℕ × List ℕ) :
    (substFTN tw p ν N A).1.length ≤ A.1.length + A.2.length + N.length := by
  rw [substFTN_fst, leafWrap]
  have := length_leafGo_substAt tw p ν N A.2 0 A.1
  simp only [Nat.zero_le, ite_true, Nat.sub_zero] at this
  exact this

/-- The tree component after substitution grows by at most the inserted length. -/
theorem length_substFTN_snd (tw : ℕ → ℕ) (p ν : ℕ) (N : List ℕ) (A : List ℕ × List ℕ) :
    (substFTN tw p ν N A).2.length ≤ A.2.length + N.length := by
  simp only [substFTN, List.length_append, List.length_take, List.length_drop]
  omega

/-- **The numbers of a step stay below the bounds.** -/
theorem okN_substFTN {β γ : ℕ} (hγ : 2 ≤ γ) (tw : ℕ → ℕ) (p ν : ℕ) (N : List ℕ) (A : List ℕ × List ℕ)
    (htw : ∀ o, o < 2 ^ (β + 1) → 2 * tw o + 1 < 2 ^ (β + γ)) (hν : 2 * ν + 1 < 2 ^ (β + γ))
    (hN : OkN (β + 1) N) (h1 : OkN (β + γ) A.1) (h2 : OkN (β + 1) A.2) :
    OkN (β + γ) (substFTN tw p ν N A).1 ∧ OkN (β + 1) (substFTN tw p ν N A).2 := by
  have hdbl : ∀ x, x < 2 ^ (β + 1) → 2 * x < 2 ^ (β + γ) := by
    intro x hx
    have : 2 ^ (β + 1 + 1) ≤ 2 ^ (β + γ) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_succ] at this
    omega
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [substFTN_fst, leafWrap] at hx
    rcases mem_leafGo _ 0 A.1 x hx with hx | ⟨j, X, hF, hx⟩
    · exact h1 x hx
    · unfold substAt at hF
      split_ifs at hF with hj hj2
      · cases hF
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hν
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          exact hdbl y (hN y hy)
      · cases hF
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact htw _ (getD_lt_pow h2 j)
        · exact hdbl _ (getD_lt_pow h2 j)
  · simp only [substFTN]
    exact okN_append (okN_append (okN_take h2 p) hN) (okN_drop h2 (p + 1))

/-- The canonical types of a word of letters below `2 ^ β` lie below `2 ^ (β + 1)`. -/
theorem okN_canonN {β : ℕ} {V : List ℕ} (hV : OkN β V) : OkN (β + 1) (canonN V) := by
  intro x hx
  unfold canonN at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact Nat.two_pow_pos _
  · obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
    have := hV a ha
    have e : 2 ^ (β + 1) = 2 * 2 ^ β := by rw [pow_succ]; ring
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega

/-- The canonical list of `V` has length `2 |V| + 1`. -/
theorem length_canonN (V : List ℕ) : (canonN V).length = 2 * V.length + 1 := by
  unfold canonN
  induction V with
  | nil => rfl
  | cons a V ih => simp at ih ⊢; omega

end SymPlGH.Evaluation.Odd.Record
