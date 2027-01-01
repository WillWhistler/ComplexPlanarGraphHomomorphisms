module

public import SymPlGH.Evaluation.Odd.Selection.CornerFrameCount

/-!
# The rank of a block unit spread over several far pins (Lemma 15.17)

See Lemma 15.17.

On the pad the grades span `C = ⊕_a End(S_a)`, `S_a` the ranges of the far pins `Q_a`; each `Q_a` is central in `C`
and the grades span all matrices on each `S_a`. A projection `P` commuting with the pins, every grade either commuting
with `P` or vanishing on its corner, meets the pin `a` in `P Q_a`, whose corner lies in `C`. The grade frames, kept on
the whole pad and cut by `P Q_a`, give `Tr(P Q_a)² = n s Tr(P Q_a)`, so every nonzero `Tr(P Q_a)` is `n s`
(`MatchingCutAlgebra.trace_pin_eq`), `s` the Gram scalar and `n` the number of grades fixing `P`. With
`d = s Tr P` (the dimension of the vacuum block, `SuperCutAlgebra.finrank_superBlock_eq_trace`), the number `M` of
pins met by `P` has `M n s² = d` and `(Tr P)² = M · d · n` (`MatchingCutAlgebra.trace_sq_of_far_pins`). So `M` is the
same for all blocks of equal dimension and equal grade count (`SuperCutAlgebra.trace_sq_superBlock_of_pins`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix Finset

namespace MatchingCutAlgebra

variable (A : MatchingCutAlgebra) {μ : Type} [Fintype μ] [DecidableEq μ]

/-- **A pin cut of a projection has trace `0` or `n s`** (Lemma 15.17): the pins `Q_a` are central in the span of
the grades, which contains every matrix on the range of each pin; `P` commutes with the pins, and every grade commutes
with `P` or vanishes on its corner. -/
theorem trace_pin_eq (Q : μ → Matrix A.ι A.ι ℂ) (hQh : ∀ a, (Q a)ᴴ = Q a) (hQi : ∀ a, Q a * Q a = Q a)
    (hQc : ∀ a g, ∀ b ∈ A.part g, b * Q a = Q a * b)
    (fullAt : ∀ a (y : Matrix A.ι A.ι ℂ), Q a * y * Q a = y → y ∈ A.C)
    {P : Matrix A.ι A.ι ℂ} (hPh : Pᴴ = P) (hPi : P * P = P) (hPQ : ∀ a, P * Q a = Q a * P)
    (fix : A.G → Prop) [DecidablePred fix]
    (hfix : ∀ g, fix g → ∀ b ∈ A.part g, b * P = P * b)
    (hmove : ∀ g, ¬ fix g → ∀ b ∈ A.part g, P * b * P = 0) (a : μ) :
    (P * Q a).trace ^ 2 = ((univ.filter fix).card : ℂ) * ((A.gramScalar : ℂ) * (P * Q a).trace) := by
  have hh : (P * Q a)ᴴ = P * Q a := by rw [Matrix.conjTranspose_mul, hQh, hPh, hPQ]
  have hp : P * Q a * (P * Q a) = P * Q a := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Q a), ← hPQ, Matrix.mul_assoc, hQi, ← Matrix.mul_assoc, hPi]
  refine A.trace_sq_of_grades_at hh hp (fun y hy => fullAt a y ?_) fix (fun g hg b hb => ?_) (fun g hg b hb => ?_)
  · have e : Q a * (P * Q a) = P * Q a := by rw [← Matrix.mul_assoc, ← hPQ, Matrix.mul_assoc, hQi]
    have e' : P * Q a * Q a = P * Q a := by rw [Matrix.mul_assoc, hQi]
    calc Q a * y * Q a = Q a * (P * Q a * y * (P * Q a)) * Q a := by rw [hy]
      _ = (Q a * (P * Q a)) * y * (P * Q a * Q a) := by simp only [Matrix.mul_assoc]
      _ = y := by rw [e, e', hy]
  · rw [← Matrix.mul_assoc, hfix g hg b hb, Matrix.mul_assoc, hQc a g b hb, Matrix.mul_assoc]
  · calc P * Q a * b * (P * Q a) = P * (b * Q a) * (P * Q a) := by
          rw [hQc a g b hb]; simp only [Matrix.mul_assoc]
      _ = P * b * (Q a * P) * Q a := by simp only [Matrix.mul_assoc]
      _ = P * b * P * (Q a * Q a) := by rw [← hPQ]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hmove g hg b hb, Matrix.zero_mul]

open Classical in
/-- **The square of the rank of a projection spread over several far pins** (Lemma 15.17): with the hypotheses of
`trace_pin_eq`, pins summing to the identity and `d = s Tr P`, the number `M` of pins met by `P` has `M n s² = d` and
`(Tr P)² = M · d · n`, `n` the number of grades fixing `P`. -/
theorem trace_sq_of_far_pins (Q : μ → Matrix A.ι A.ι ℂ) (hQs : ∑ a, Q a = 1) (hQh : ∀ a, (Q a)ᴴ = Q a)
    (hQi : ∀ a, Q a * Q a = Q a) (hQc : ∀ a g, ∀ b ∈ A.part g, b * Q a = Q a * b)
    (fullAt : ∀ a (y : Matrix A.ι A.ι ℂ), Q a * y * Q a = y → y ∈ A.C)
    {P : Matrix A.ι A.ι ℂ} (hPh : Pᴴ = P) (hPi : P * P = P) (hPQ : ∀ a, P * Q a = Q a * P)
    (fix : A.G → Prop) [DecidablePred fix]
    (hfix : ∀ g, fix g → ∀ b ∈ A.part g, b * P = P * b)
    (hmove : ∀ g, ¬ fix g → ∀ b ∈ A.part g, P * b * P = 0) {d : ℂ} (hd : d = (A.gramScalar : ℂ) * P.trace) :
    ((univ.filter (fun a => (P * Q a).trace ≠ 0)).card : ℂ) *
        (((univ.filter fix).card : ℂ) * (A.gramScalar : ℂ) ^ 2) = d ∧
      P.trace ^ 2 = ((univ.filter (fun a => (P * Q a).trace ≠ 0)).card : ℂ) *
        (d * ((univ.filter fix).card : ℂ)) := by
  set n : ℂ := ((univ.filter fix).card : ℂ)
  set κ : ℂ := (A.gramScalar : ℂ)
  set T := univ.filter (fun a => (P * Q a).trace ≠ 0)
  have hr : ∀ a, (P * Q a).trace ≠ 0 → (P * Q a).trace = n * κ := fun a h => by
    have e := A.trace_pin_eq Q hQh hQi hQc fullAt hPh hPi hPQ fix hfix hmove a
    have e' : (P * Q a).trace * (P * Q a).trace = (n * κ) * (P * Q a).trace := by
      rw [← sq, e, mul_assoc]
    exact mul_right_cancel₀ h e'
  have htr : P.trace = (T.card : ℂ) * (n * κ) := by
    have h0 : P.trace = ∑ a, (P * Q a).trace := by
      rw [← Matrix.trace_sum, ← Matrix.mul_sum, hQs, Matrix.mul_one]
    rw [h0, ← Finset.sum_filter_ne_zero, Finset.sum_congr rfl fun a ha => hr a (Finset.mem_filter.mp ha).2,
      Finset.sum_const, nsmul_eq_mul]
  refine ⟨?_, ?_⟩
  · rw [hd, htr]; ring
  · rw [sq, hd]
    nth_rewrite 1 [htr]
    ring

end MatchingCutAlgebra

namespace SuperCutAlgebra

variable (A : SuperCutAlgebra) {μ : Type} [Fintype μ] [DecidableEq μ]

open Classical in
/-- **A graded block spread over several far pins** (Lemma 15.17; `dim S_i = ρ dim(h_i R)`): pins `Q_a` central in the
span of the grades, which contains every matrix on the range of each pin, summing to the identity and commuting with
the block unit `p_a`. The number `M` of pins met by the block has `M n s² = dim B_a` and
`(Tr p_a)² = M · dim B_a · n`, `n` the number of grades fixing the block. -/
theorem trace_sq_superBlock_of_pins (Q : μ → Matrix A.ι A.ι ℂ) (hQs : ∑ a, Q a = 1) (hQh : ∀ a, (Q a)ᴴ = Q a)
    (hQi : ∀ a, Q a * Q a = Q a) (hQc : ∀ a g, ∀ b ∈ A.part g, b * Q a = Q a * b)
    (fullAt : ∀ a (y : Matrix A.ι A.ι ℂ), Q a * y * Q a = y → y ∈ A.C) (k : Fin A.superBlocks.r)
    (hPQ : ∀ a, A.superBlocks.p k * Q a = Q a * A.superBlocks.p k) :
    ((univ.filter (fun a => (A.superBlocks.p k * Q a).trace ≠ 0)).card : ℂ) *
        (((univ.filter (fun g => A.superBlocks.move g k = k)).card : ℂ) * (A.gramScalar : ℂ) ^ 2) =
          (Module.finrank ℂ (A.centralPart (A.superBlocks.p k)) : ℂ) ∧
      (A.superBlocks.p k).trace ^ 2 = ((univ.filter (fun a => (A.superBlocks.p k * Q a).trace ≠ 0)).card : ℂ) *
        ((Module.finrank ℂ (A.centralPart (A.superBlocks.p k)) : ℂ) *
          ((univ.filter (fun g => A.superBlocks.move g k = k)).card : ℂ)) :=
  A.toMatchingCutAlgebra.trace_sq_of_far_pins Q hQs hQh hQi hQc fullAt (A.superBlocks.herm k) (A.superBlocks.idem k)
    hPQ (fun g => A.superBlocks.move g k = k) (fun _ hg _ hb => A.superBlocks.mul_p_of_move hg hb)
    (fun _ hg _ hb => A.superBlocks.p_mul_mul_p_of_move hg hb) (A.finrank_superBlock_eq_trace k)

end SuperCutAlgebra

/-- **The physical rank `M d` times the squared norm of the comparison unit is `q²`** (Lemma 15.17): with
`q² = r² M d n` and `|S| |T| = d r s_T s_F`, `M d · n (|S| |T|)² / (d² (s_T s_F)²) = q²`. -/
theorem unit_scale_of_pin_counts {q r d n M : ℕ} {sT sF X : ℂ} (hd : (d : ℂ) ≠ 0) (hT : sT ≠ 0) (hF : sF ≠ 0)
    (hq : (q : ℂ) ^ 2 = (r : ℂ) ^ 2 * ((M : ℂ) * ((d : ℂ) * (n : ℂ)))) (hX : X = (d : ℂ) * (r : ℂ) * sT * sF) :
    ((M : ℂ) * (d : ℂ)) * ((n : ℂ) / ((d : ℂ) ^ 2 * (sT * sF) ^ 2) * (X * X)) = (q : ℂ) * (q : ℂ) := by
  rw [← sq (q : ℂ), hq, hX]
  field_simp

end SymPlGH.Evaluation.Odd.Selection
