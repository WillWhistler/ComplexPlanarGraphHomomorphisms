module

public import SymPlGH.Evaluation.Ordinary.Record.StrandStates
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The comparison of two states on a pair of adjacent legs

Lemma 12.8: for states `S_z`, `S_w` of the same width
and the pair of legs `i, i + 1`, the closed program `compareProg` has the value `tr(M_w M_z)`, with
`M(b, p) = Σ_{A,C} S(A b C) σ(S(A p C))` the reduced matrix on the pair (`value_compare`). It is the
state `S_z`, the rotation of `S_w` bringing the pair to the front inserted before the pair, the mirror of
the rotation of `S_w` bringing the pair to the end on the next legs, and the mirror of `S_z`: four
copies of the states, identity pairings only.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Strand

variable {K : Type} [CommRing K] {d : ℕ} [NeZero d] (par : Fin d → ZMod 2) (σ : K →+* K)

/-- A sum over tuples of length `m + n` splits as a double sum over the two parts. -/
theorem sum_ofFn_append (m n : ℕ) (f : List (Fin d) → K) :
    ∑ z : Fin (m + n) → Fin d, f (List.ofFn z) =
      ∑ x : Fin m → Fin d, ∑ y : Fin n → Fin d, f (List.ofFn x ++ List.ofFn y) := by
  rw [← (Fin.appendEquiv m n).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  show f (List.ofFn (Fin.append x y)) = _
  rw [List.ofFn_fin_append]

/-- A sum over tuples is invariant under equality of lengths. -/
theorem sum_ofFn_cast {m n : ℕ} (h : m = n) (f : List (Fin d) → K) :
    ∑ z : Fin m → Fin d, f (List.ofFn z) = ∑ z : Fin n → Fin d, f (List.ofFn z) := by
  subst h; rfl

/-- **Inserting a state** at the slot `i` of a state. -/
theorem run_insert (Q : List (Move K d)) (hQ : InRange Q 0) (i L : ℕ) (hi : i ≤ L) (Ψ : List (Fin d) → K)
    (hΨ : SupportedOn Ψ L) :
    run par (Q.map (shiftMove i)) Ψ = fun v => if v.length = L + widthOut Q 0 then
      stateOf par Q ((v.drop i).take (widthOut Q 0)) * Ψ (v.take i ++ (v.drop i).drop (widthOut Q 0)) else 0 := by
  rw [run_eq_sum_kern par _ Ψ hΨ]
  funext v
  have hk : ∀ x : Fin L → Fin d, kern par (Q.map (shiftMove i)) v (List.ofFn x) * Ψ (List.ofFn x) =
      if List.ofFn x = v.take i ++ (v.drop i).drop (widthOut Q 0) then
        (if v.length = L + widthOut Q 0 then stateOf par Q ((v.drop i).take (widthOut Q 0)) else 0) *
          Ψ (List.ofFn x) else 0 := by
    intro x
    have hxl : (List.ofFn x).length = L := by simp
    have key : (v.take i = (List.ofFn x).take i ∧ v.length = (List.ofFn x).length + widthOut Q 0 ∧
        (v.drop i).drop (widthOut Q 0) = (List.ofFn x).drop i) ↔
        (List.ofFn x = v.take i ++ (v.drop i).drop (widthOut Q 0) ∧ v.length = L + widthOut Q 0) := by
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨?_, by rw [h2, hxl]⟩
        rw [← List.take_append_drop i (List.ofFn x), ← h1, ← h3]
      · rintro ⟨hx, hv⟩
        have hti : (v.take i).length = i := by simp; omega
        refine ⟨by rw [hx, List.take_left' hti], by rw [hv, hxl], by rw [hx, List.drop_left' hti]⟩
    rw [kern_insert par Q hQ i (List.ofFn x) v (by simp; exact hi)]
    by_cases hc : v.take i = (List.ofFn x).take i ∧ v.length = (List.ofFn x).length + widthOut Q 0 ∧
        (v.drop i).drop (widthOut Q 0) = (List.ofFn x).drop i
    · obtain ⟨hx, hv⟩ := key.mp hc
      simp only [eq_true hc, eq_true hx, eq_true hv, ↓reduceIte]
    · have : ¬ (List.ofFn x = v.take i ++ (v.drop i).drop (widthOut Q 0) ∧ v.length = L + widthOut Q 0) :=
        fun h => hc (key.mpr h)
      by_cases hx : List.ofFn x = v.take i ++ (v.drop i).drop (widthOut Q 0)
      · have hv : ¬ v.length = L + widthOut Q 0 := fun hv => this ⟨hx, hv⟩
        simp only [eq_false hc, eq_true hx, eq_false hv, ↓reduceIte, zero_mul]
      · simp only [eq_false hc, eq_false hx, ↓reduceIte, zero_mul]
  simp only [hk]
  have hs := sum_ofFn_ite (K := K) (v.take i ++ (v.drop i).drop (widthOut Q 0)) L
    (fun l => (if v.length = L + widthOut Q 0 then stateOf par Q ((v.drop i).take (widthOut Q 0)) else 0) * Ψ l)
  rw [hs]
  by_cases hv : v.length = L + widthOut Q 0
  · have hl : (v.take i ++ (v.drop i).drop (widthOut Q 0)).length = L := by simp; omega
    simp only [hl, hv, ↓reduceIte]
  · simp only [hv, ↓reduceIte, zero_mul, ite_self]

/-- The kernel of a program on a word with a fixed suffix. -/
theorem kern_suffix (P : List (Move K d)) (x₁ s y : List (Fin d)) (hP : InRange P x₁.length) :
    kern par P y (x₁ ++ s) = suffixExt (widthOut P x₁.length) s (fun w => kern par P w x₁) y := by
  rw [kern, delta_append, run_suffixExt par P hP]
  rfl

/-- **The kernel of a costate applied at the slot `j`.** -/
theorem kern_costate (C : List (Move K d)) (W : ℕ) (hC : InRange C W) (hC0 : widthOut C W = 0) (j : ℕ)
    (y v : List (Fin d)) (hv : j + W ≤ v.length) :
    kern par (C.map (shiftMove j)) y v =
      if y = v.take j ++ v.drop (j + W) then kern par C [] ((v.drop j).take W) else 0 := by
  by_cases hy : j ≤ y.length
  · have hv1 : (v.take j).length = j := by simp; omega
    have hy1 : (y.take j).length = j := by simp; omega
    have e := kern_tensor par [] C (v.take j) (v.drop j) (y.take j) (y.drop j) trivial (by rw [hy1, hv1]; rfl)
    simp only [List.nil_append, List.take_append_drop, hy1] at e
    rw [e]
    have hk : kern par ([] : List (Move K d)) (y.take j) (v.take j) = if y.take j = v.take j then 1 else 0 := by
      simp [kern, run, delta]
    have hW : ((v.drop j).take W).length = W := by simp; omega
    have hs := kern_suffix par C ((v.drop j).take W) ((v.drop j).drop W) (y.drop j) (by rw [hW]; exact hC)
    rw [List.take_append_drop, hW, hC0] at hs
    rw [hk, hs]
    simp only [suffixExt, Nat.zero_add, List.drop_zero, List.take_zero]
    have hdd : (v.drop j).drop W = v.drop (j + W) := by rw [List.drop_drop]
    rw [hdd]
    by_cases h1 : y.take j = v.take j
    · by_cases h2 : y.drop j = v.drop (j + W)
      · have : y = v.take j ++ v.drop (j + W) := by rw [← List.take_append_drop j y, h1, h2]
        simp only [h1, h2, eq_true this, and_self, ↓reduceIte, one_mul]
      · have : ¬ y = v.take j ++ v.drop (j + W) := by
          intro h; apply h2; rw [h, List.drop_left' hv1]
        simp only [h1, h2, eq_false this, and_false, ↓reduceIte, one_mul]
    · have : ¬ y = v.take j ++ v.drop (j + W) := by
        intro h; apply h1; rw [h, List.take_left' hv1]
      simp [h1, this]
  · have h0 : kern par (C.map (shiftMove j)) y v = 0 := by
      by_contra h
      have hs := run_supportedOn par (C.map (shiftMove j)) (delta_supportedOn (K := K) v) y h
      have := (inRange_map_shift C W j (v.length - j - W) hC).2
      rw [show j + W + (v.length - j - W) = v.length by omega, hC0] at this
      rw [this] at hs
      omega
    rw [h0]
    split_ifs with h
    · exfalso; apply hy; rw [h]; simp; omega
    · rfl

/-! ## The comparison program -/

/-- The state of a program is supported on its output width. -/
theorem stateOf_supportedOn (S : List (Move K d)) : SupportedOn (stateOf par S) (widthOut S 0) := by
  have := run_supportedOn par S (delta_supportedOn (K := K) ([] : List (Fin d)))
  simpa [stateOf, start_eq_delta] using this

/-- A sum over tuples of a sixfold sum of lengths splits as a sixfold sum. -/
theorem sum_ofFn_append6 (n₁ n₂ n₃ n₄ n₅ n₆ : ℕ) (F : List (Fin d) → K) :
    ∑ z : Fin (n₁ + (n₂ + (n₃ + (n₄ + (n₅ + n₆))))) → Fin d, F (List.ofFn z) =
      ∑ x₁ : Fin n₁ → Fin d, ∑ x₂ : Fin n₂ → Fin d, ∑ x₃ : Fin n₃ → Fin d, ∑ x₄ : Fin n₄ → Fin d,
        ∑ x₅ : Fin n₅ → Fin d, ∑ x₆ : Fin n₆ → Fin d,
          F (List.ofFn x₁ ++ (List.ofFn x₂ ++ (List.ofFn x₃ ++ (List.ofFn x₄ ++ (List.ofFn x₅ ++ List.ofFn x₆))))) := by
  rw [sum_ofFn_append]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  refine (sum_ofFn_append n₂ _ (fun l => F (List.ofFn x₁ ++ l))).trans ?_
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  refine (sum_ofFn_append n₃ _ (fun l => F (List.ofFn x₁ ++ (List.ofFn x₂ ++ l)))).trans ?_
  refine Finset.sum_congr rfl fun x₃ _ => ?_
  refine (sum_ofFn_append n₄ _ (fun l => F (List.ofFn x₁ ++ (List.ofFn x₂ ++ (List.ofFn x₃ ++ l))))).trans ?_
  refine Finset.sum_congr rfl fun x₄ _ => ?_
  exact sum_ofFn_append n₅ n₆ (fun l => F (List.ofFn x₁ ++ (List.ofFn x₂ ++ (List.ofFn x₃ ++ (List.ofFn x₄ ++ l)))))

end Strand

end SymPlGH.Evaluation.Ordinary.TypedRecord
