module

public import SymPlGH.Evaluation.Odd.Matching.MatchingForm

/-!
# (Lemma 15.21): a projection fixing a product vector is a sum of products of projections

Lemma 15.21, in even coordinates. For an orthogonal projection `E` on
`X ⊗ Y` whose coefficients on both sides commute (the two placements of `E` commute, by Corollary 13.2) and
whose Gram `G = Tr_Y(E₁ E₂)` on `X ⊗ X` is a multiple of a projection (by Lemma 13.1),

  `E = Σ_Q P_Q ⊗ Q`,

with the `Q` pairwise orthogonal projections on `Y` and the `P_Q` pairwise orthogonal projections on
`X` (`exists_matchingDecomposition`). For Lemma 15.21: orthogonal projections of one rank summing to
the identity, one of rank one, are lines, `dim X` of them (`lines_of_equal_ranks`). Here
`G((x₁,x₂),(x₁',x₂')) = Σ_{y,y'} E((x₁,y),(x₁',y')) E((x₂,y'),(x₂',y))` (`matchingGram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Matching

open Matrix
open scoped Kronecker

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The `Y`-coefficients `B_{xx'} = E((x,·),(x',·))`. -/
def yCoefficient (E : Matrix (X × Y) (X × Y) ℂ) (x x' : X) : Matrix Y Y ℂ :=
  Matrix.of fun y y' => E (x, y) (x', y')

/-- The Gram `G = Tr_Y (E₁ E₂)` on `X ⊗ X`. -/
def matchingGram (E : Matrix (X × Y) (X × Y) ℂ) : Matrix (X × X) (X × X) ℂ :=
  fun xx xx' => ∑ y, ∑ y', E (xx.1, y) (xx'.1, y') * E (xx.2, y') (xx'.2, y)

/-- For `E = ∑ⱼ Pⱼ ⊗ Fⱼ`, the `Y` coefficients of `E` are the form coefficients of `P` and `F`. -/
theorem yCoefficient_form {J : Type} [Fintype J] {E : Matrix (X × Y) (X × Y) ℂ}
    {P : J → Matrix X X ℂ} {F : J → Matrix Y Y ℂ} (form : E = ∑ j, P j ⊗ₖ F j) (x x' : X) :
    yCoefficient E x x' = formCoefficient P F x x' := by
  ext y y'
  simp only [yCoefficient, formCoefficient, form, Matrix.of_apply, Matrix.sum_apply,
    kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]

/-- Exchange of two pairs of summation variables of four types. -/
theorem sum_swap_two {α β γ δ M : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d
      = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- The matching Gram of `∑ P j ⊗ F j` expands through the traces of the products `F i F j`
    Lemma 15.21. -/
theorem matchingGram_form {J : Type} [Fintype J] {E : Matrix (X × Y) (X × Y) ℂ}
    {P : J → Matrix X X ℂ} {F : J → Matrix Y Y ℂ} (form : E = ∑ j, P j ⊗ₖ F j) :
    matchingGram E = ∑ i, ∑ j, (F i * F j).trace • (P i ⊗ₖ P j) := by
  ext ⟨x₁, x₂⟩ ⟨x₁', x₂'⟩
  simp only [matchingGram, form, Matrix.sum_apply, kroneckerMap_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [sum_swap_two, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [trace, diag, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring

section Sums

variable {Z J : Type} [Fintype Z] [DecidableEq Z] [DecidableEq J] {P : J → Matrix Z Z ℂ}

/-- For orthogonal idempotents, the product of two partial sums is the sum over the intersection. -/
theorem sum_mul_sum_orth (orth : ∀ i j, i ≠ j → P i * P j = 0) (idem : ∀ j, P j * P j = P j)
    (s t : Finset J) : (∑ i ∈ s, P i) * (∑ j ∈ t, P j) = ∑ i ∈ s ∩ t, P i := by
  rw [Finset.sum_mul]
  have : ∀ i ∈ s, P i * ∑ j ∈ t, P j = if i ∈ t then P i else 0 := by
    intro i _
    rw [Finset.mul_sum]
    by_cases hi : i ∈ t
    · simp only [hi, ite_true]
      rw [Finset.sum_eq_single i (fun j _ hj => orth i j (Ne.symm hj)) (fun h => absurd hi h), idem]
    · simp only [hi, ite_false]
      exact Finset.sum_eq_zero fun j hj => orth i j (fun e => hi (e ▸ hj))
  rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.filter_mem_eq_inter]

end Sums

/-- **(Lemma 15.21), the decomposition.** -/
theorem exists_matchingDecomposition {E : Matrix (X × Y) (X × Y) ℂ} (idem : E * E = E)
    (herm : Eᴴ = E)
    (commX : ∀ y₁ y₁' y₂ y₂', coefficient E y₁ y₁' * coefficient E y₂ y₂' =
      coefficient E y₂ y₂' * coefficient E y₁ y₁')
    (commY : ∀ x x' x₂ x₂', yCoefficient E x x' * yCoefficient E x₂ x₂' =
      yCoefficient E x₂ x₂' * yCoefficient E x x')
    (gram : ∃ c : ℂ, matchingGram E * matchingGram E = c • matchingGram E) :
    ∃ (S : Finset (Matrix Y Y ℂ)) (PQ : Matrix Y Y ℂ → Matrix X X ℂ),
      E = ∑ Q ∈ S, PQ Q ⊗ₖ Q ∧
      (∀ Q ∈ S, Q * Q = Q ∧ Qᴴ = Q) ∧ (∀ Q ∈ S, ∀ Q' ∈ S, Q ≠ Q' → Q * Q' = 0) ∧
      (∀ Q ∈ S, PQ Q * PQ Q = PQ Q ∧ (PQ Q)ᴴ = PQ Q) ∧
      (∀ Q ∈ S, ∀ Q' ∈ S, Q ≠ Q' → PQ Q * PQ Q' = 0) := by
  classical
  obtain ⟨R, F, form, -⟩ := exists_matchingForm herm commX
  obtain ⟨c, hc⟩ := gram
  let F' : R.J → Matrix Y Y ℂ := fun j => if R.P j = 0 then 0 else F j
  have form' : E = ∑ j, R.P j ⊗ₖ F' j := by
    refine form.trans (Finset.sum_congr rfl fun j _ => ?_)
    by_cases h : R.P j = 0
    · simp [F', h]
    · simp [F', h]
  have projF : ∀ j, F' j * F' j = F' j ∧ (F' j)ᴴ = F' j := by
    intro j
    by_cases h : R.P j = 0
    · simp [F', h]
    · simp only [F', h, ite_false]
      exact matchingForm_projection idem herm R F form j h
  have commF : ∀ k l, F' k * F' l = F' l * F' k := by
    intro k l
    by_cases hk : R.P k = 0
    · simp [F', hk]
    by_cases hl : R.P l = 0
    · simp [F', hl]
    have := formFactors_commute (P := R.P) (F := F') R.idem (fun j => R.herm j) R.orth
      (fun x x' x₂ x₂' => by rw [← yCoefficient_form form', ← yCoefficient_form form']; exact commY x x' x₂ x₂')
      hk hl
    exact this
  -- the Gram reads the traces
  have readG : ∀ i j, matchingGram E * (R.P i ⊗ₖ R.P j) = (F' i * F' j).trace • (R.P i ⊗ₖ R.P j) := by
    intro i j
    rw [matchingGram_form form', Finset.sum_mul, Finset.sum_eq_single i]
    · rw [Finset.sum_mul, Finset.sum_eq_single j]
      · rw [Matrix.smul_mul, ← mul_kronecker_mul, R.idem, R.idem]
      · intro b _ hb; rw [Matrix.smul_mul, ← mul_kronecker_mul, R.orth b j hb, kronecker_zero, smul_zero]
      · simp
    · intro a _ ha
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun b _ => by
        rw [Matrix.smul_mul, ← mul_kronecker_mul, R.orth a i ha, zero_kronecker, smul_zero]
    · simp
  have oneValue : ∀ i j, (F' i * F' j).trace ≠ 0 → (F' i * F' j).trace = c := by
    intro i j ht
    have hi : R.P i ≠ 0 := by intro h; apply ht; simp [F', h]
    have hj : R.P j ≠ 0 := by intro h; apply ht; simp [F', h]
    have nz : R.P i ⊗ₖ R.P j ≠ 0 := by
      obtain ⟨a, b, hab⟩ : ∃ a b, R.P i a b ≠ 0 := by by_contra! h; exact hi (Matrix.ext h)
      obtain ⟨a', b', hab'⟩ : ∃ a b, R.P j a b ≠ 0 := by by_contra! h; exact hj (Matrix.ext h)
      intro h0
      have := congrFun (congrFun h0 (a, a')) (b, b')
      simp only [kroneckerMap_apply, Matrix.zero_apply] at this
      exact mul_ne_zero hab hab' this
    set t := (F' i * F' j).trace
    have sq : (t * t) • (R.P i ⊗ₖ R.P j) = (c * t) • (R.P i ⊗ₖ R.P j) := by
      calc (t * t) • (R.P i ⊗ₖ R.P j) = matchingGram E * (matchingGram E * (R.P i ⊗ₖ R.P j)) := by
            rw [readG, Matrix.mul_smul, readG, smul_smul]
        _ = (c * t) • (R.P i ⊗ₖ R.P j) := by
            rw [← Matrix.mul_assoc, hc, Matrix.smul_mul, readG, smul_smul]
    have : (t * (t - c)) • (R.P i ⊗ₖ R.P j) = 0 := by
      rw [mul_sub, sub_smul, sq, mul_comm t c, sub_self]
    rcases smul_eq_zero.mp this with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h ht
      · exact sub_eq_zero.mp h
    · exact absurd h nz
  have rows := eq_or_mul_eq_zero (fun j => (projF j).1) (fun j => (projF j).2) commF ⟨c, oneValue⟩
  refine ⟨Finset.univ.image F', fun Q => ∑ j ∈ Finset.univ.filter (fun j => F' j = Q), R.P j,
    amalgamate R.P F' form', ?_, ?_, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hQ
    exact projF j
  · intro Q hQ Q' hQ' hne
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hQ'
    rcases rows i j with h | h
    · exact h
    · exact absurd h hne
  · intro Q _
    refine ⟨?_, ?_⟩
    · rw [sum_mul_sum_orth R.orth R.idem, Finset.inter_self]
    · rw [conjTranspose_sum]; exact Finset.sum_congr rfl fun j _ => R.herm j
  · intro Q _ Q' _ hne
    rw [sum_mul_sum_orth R.orth R.idem]
    apply Finset.sum_eq_zero
    intro j hj
    simp only [Finset.mem_inter, Finset.mem_filter] at hj
    exact absurd (hj.1.2.symm.trans hj.2.2) hne

end SymPlGH.Evaluation.Odd.Matching
