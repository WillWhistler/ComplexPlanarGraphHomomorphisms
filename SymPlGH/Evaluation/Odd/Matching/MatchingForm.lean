module

public import SymPlGH.Evaluation.Odd.Matching.JointResolution
public import SymPlGH.Evaluation.Odd.Matching.Matchings
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import SymPlGH.Evaluation.Frames.Point

/-!
# The product form of a matching projection (Lemma 15.21, second step)

Lemma 15.21 (every coefficient is even, and the coefficients generate a
commutative `*`-algebra; diagonalising both algebras by their minimal projections gives
`E = ∑ eps_(ik) e_i ⊗ f_k`), in the even coordinates.

If the `X`-coefficients `A_{yy'}` of a projection `E` on `X ⊗ Y` pairwise commute, a joint
resolution `P_j` of their Hermitian parts makes every coefficient scalar on each `P_j`, and
`E = Σ_j P_j ⊗ F_j` with `F_j` the matrix of these scalars (`exists_matchingForm`); on every
nonzero `P_j`, `F_j` is an orthogonal projection (`matchingForm_projection`). If the
`Y`-coefficients commute as well, the `F_j` on nonzero `P_j` commute (`formFactors_commute`,
by contracting with `P_k ⊗ P_l`); if the Gram `Tr(F_i F_j)` has one nonzero value (the actual
positive `G` of the proof, by Lemma 13.1) two of them are equal or orthogonal (`eq_or_mul_eq_zero`);
grouping equal ones gives `E = Σ_Q P_Q ⊗ Q` (`amalgamate`); and when a partial trace
`Σ_a t_a P_a` is a multiple `c` of a projection, every weight is `0` or `c`
(`weight_eq_zero_or`). A fixed product vector `x₀ ⊗ y₀` lies in
one summand: `Q_a y₀ = y₀` when `P_a x₀ ≠ 0`, for one `a` only (`fixed_of_support`,
`support_unique`). For Lemma 15.21, a summand whose range meets no `f ⊗ e'` with `f ⊥ e` is
the line of `e` (`base_summand_line`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Matching

open Matrix
open scoped Kronecker ComplexOrder

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The Hermitian parts of the coefficients: `A + A^*` and `i (A - A^*)`. -/
def hermitianParts (E : Matrix (X × Y) (X × Y) ℂ) : (Y × Y) × Bool → Matrix X X ℂ
  | ((y, y'), false) => coefficient E y y' + (coefficient E y y')ᴴ
  | ((y, y'), true) => Complex.I • (coefficient E y y' - (coefficient E y y')ᴴ)

/-- Each Hermitian part of `E` is Hermitian. -/
theorem hermitianParts_isHermitian (E : Matrix (X × Y) (X × Y) ℂ) (k : (Y × Y) × Bool) :
    (hermitianParts E k).IsHermitian := by
  rcases k with ⟨⟨y, y'⟩, b⟩
  cases b
  · simp [hermitianParts, IsHermitian, conjTranspose_add, add_comm]
  · simp only [hermitianParts, IsHermitian, conjTranspose_smul, conjTranspose_sub,
      conjTranspose_conjTranspose, Complex.star_def, Complex.conj_I]
    rw [neg_smul, ← smul_neg, neg_sub]

/-- Each coefficient of `E` is recovered from its two Hermitian parts. -/
theorem coefficient_eq_parts (E : Matrix (X × Y) (X × Y) ℂ) (y y' : Y) :
    coefficient E y y' = (1 / 2 : ℂ) • (hermitianParts E ((y, y'), false) -
      Complex.I • hermitianParts E ((y, y'), true)) := by
  simp only [hermitianParts, smul_sub, smul_smul, Complex.I_mul_I]
  ext a b
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-- A matrix commuting with every coefficient of `E` and its adjoint commutes with every Hermitian
    part. -/
theorem commute_hermitianParts (E : Matrix (X × Y) (X × Y) ℂ) (M : Matrix X X ℂ)
    (h₁ : ∀ y y', Commute M (coefficient E y y')) (h₂ : ∀ y y', Commute M (coefficient E y y')ᴴ)
    (l : (Y × Y) × Bool) : Commute M (hermitianParts E l) := by
  rcases l with ⟨⟨y, y'⟩, _ | _⟩
  · exact (h₁ y y').add_right (h₂ y y')
  · exact ((h₁ y y').sub_right (h₂ y y')).smul_right _

/-- For self-adjoint `E` with pairwise commuting coefficients, the Hermitian parts pairwise
    commute. -/
theorem hermitianParts_commute {E : Matrix (X × Y) (X × Y) ℂ} (herm : Eᴴ = E)
    (comm : ∀ y₁ y₁' y₂ y₂', coefficient E y₁ y₁' * coefficient E y₂ y₂' =
      coefficient E y₂ y₂' * coefficient E y₁ y₁') (k l : (Y × Y) × Bool) :
    Commute (hermitianParts E k) (hermitianParts E l) := by
  have adj : ∀ y y', (coefficient E y y')ᴴ = coefficient E y' y := coefficient_conjTranspose herm
  have base : ∀ y₁ y₁' y y', Commute (coefficient E y₁ y₁') (coefficient E y y') :=
    fun y₁ y₁' y y' => comm y₁ y₁' y y'
  have coefParts : ∀ y y' l, Commute (coefficient E y y') (hermitianParts E l) := by
    intro y y' l
    exact commute_hermitianParts E _ (fun a b => base y y' a b)
      (fun a b => by rw [adj]; exact base y y' b a) l
  apply commute_hermitianParts
  · intro y y'; exact (coefParts y y' k).symm
  · intro y y'; rw [adj]; exact (coefParts y' y k).symm

/-- **(Lemma 15.21), the product form.** With commuting coefficients, there are a resolution
`P_j` of the identity of `X` into orthogonal projections and matrices `F_j` on `Y` with
`E = Σ_j P_j ⊗ F_j`. -/
theorem exists_matchingForm {E : Matrix (X × Y) (X × Y) ℂ} (herm : Eᴴ = E)
    (comm : ∀ y₁ y₁' y₂ y₂', coefficient E y₁ y₁' * coefficient E y₂ y₂' =
      coefficient E y₂ y₂' * coefficient E y₁ y₁') :
    ∃ R : JointResolution (hermitianParts E) Finset.univ, ∃ F : R.J → Matrix Y Y ℂ,
      E = ∑ j, R.P j ⊗ₖ F j ∧ ∀ j y y', coefficient E y y' * R.P j = F j y y' • R.P j := by
  obtain ⟨R⟩ := exists_jointResolution (hermitianParts E) (hermitianParts_isHermitian E)
    (hermitianParts_commute herm comm) Finset.univ
  have scal : ∀ j y y', ∃ c : ℂ, coefficient E y y' * R.P j = c • R.P j := by
    intro j y y'
    obtain ⟨c₁, h₁⟩ := R.scalar ((y, y'), false) (Finset.mem_univ _) j
    obtain ⟨c₂, h₂⟩ := R.scalar ((y, y'), true) (Finset.mem_univ _) j
    refine ⟨(1 / 2 : ℂ) * ((c₁ : ℂ) - Complex.I * c₂), ?_⟩
    rw [coefficient_eq_parts, Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul, h₁, h₂,
      smul_smul, ← sub_smul, smul_smul]
  choose F hF using scal
  refine ⟨R, fun j => Matrix.of fun y y' => F j y y', ?_, fun j y y' => hF j y y'⟩
  ext ⟨x, y⟩ ⟨x', y'⟩
  have expand : E (x, y) (x', y') = (coefficient E y y' * ∑ j, R.P j) x x' := by
    rw [R.sum, Matrix.mul_one]; rfl
  rw [expand, Matrix.mul_sum, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hF, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  exact mul_comm _ _

/-- **(Lemma 15.21).** On a nonzero `P_j` the matrix `F_j` of a projection `E` is an orthogonal
projection. -/
theorem matchingForm_projection {E : Matrix (X × Y) (X × Y) ℂ} (idem : E * E = E) (herm : Eᴴ = E)
    {ι : Type} {T : ι → Matrix X X ℂ} {s : Finset ι} (R : JointResolution T s)
    (F : R.J → Matrix Y Y ℂ) (form : E = ∑ j, R.P j ⊗ₖ F j) (j : R.J) (hj : R.P j ≠ 0) :
    F j * F j = F j ∧ (F j)ᴴ = F j := by
  -- cut by `P_j ⊗ 1`
  have cut : ∀ i, (R.P i ⊗ₖ (1 : Matrix Y Y ℂ)) * E = R.P i ⊗ₖ F i := by
    intro i
    rw [form, Matrix.mul_sum, Finset.sum_eq_single i]
    · rw [← mul_kronecker_mul, R.idem, Matrix.one_mul]
    · intro k _ hk
      rw [← mul_kronecker_mul, R.orth i k (Ne.symm hk), zero_kronecker]
    · simp
  have commE : ∀ i, (R.P i ⊗ₖ (1 : Matrix Y Y ℂ)) * E = E * (R.P i ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    intro i
    rw [cut, form, Matrix.sum_mul, Finset.sum_eq_single i]
    · rw [← mul_kronecker_mul, R.idem, Matrix.mul_one]
    · intro k _ hk
      rw [← mul_kronecker_mul, R.orth k i hk, zero_kronecker]
    · simp
  obtain ⟨a, b, hab⟩ : ∃ a b, R.P j a b ≠ 0 := by
    by_contra! h; exact hj (Matrix.ext h)
  have sq : R.P j ⊗ₖ (F j * F j) = R.P j ⊗ₖ F j := by
    calc R.P j ⊗ₖ (F j * F j) = (R.P j ⊗ₖ F j) * (R.P j ⊗ₖ F j) := by
          rw [← mul_kronecker_mul, R.idem]
      _ = (R.P j ⊗ₖ (1 : Matrix Y Y ℂ)) * E * ((R.P j ⊗ₖ (1 : Matrix Y Y ℂ)) * E) := by rw [cut]
      _ = (R.P j ⊗ₖ (1 : Matrix Y Y ℂ)) * (R.P j ⊗ₖ (1 : Matrix Y Y ℂ)) * (E * E) := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc E, ← commE, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = R.P j ⊗ₖ F j := by
          rw [idem, ← mul_kronecker_mul, R.idem, Matrix.one_mul, cut]
  have ad : R.P j ⊗ₖ (F j)ᴴ = R.P j ⊗ₖ F j := by
    have h := congrArg conjTranspose (cut j)
    rw [conjTranspose_mul, herm] at h
    simp only [conjTranspose_kronecker, conjTranspose_one, R.herm] at h
    rw [← commE, cut] at h
    exact h.symm
  constructor
  · ext y y'
    have := congrFun (congrFun sq (a, y)) (b, y')
    simp only [kroneckerMap_apply] at this
    exact mul_left_cancel₀ hab this
  · ext y y'
    have := congrFun (congrFun ad (a, y)) (b, y')
    simp only [kroneckerMap_apply] at this
    exact mul_left_cancel₀ hab this

section Rows

variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- A projection `P` (`P P = P = P^*`) with trace zero is zero. -/
theorem eq_zero_of_trace_eq_zero {P : Matrix Z Z ℂ} (idem : P * P = P) (herm : Pᴴ = P)
    (tr : P.trace = 0) : P = 0 := by
  apply (trace_conjTranspose_mul_self_eq_zero_iff).mp
  rw [herm, idem, tr]

/-- Two commuting projections with `Tr(PQ) = Tr P` satisfy `PQ = P`. -/
theorem mul_eq_left_of_trace {P Q : Matrix Z Z ℂ} (iP : P * P = P) (hP : Pᴴ = P) (iQ : Q * Q = Q)
    (hQ : Qᴴ = Q) (comm : P * Q = Q * P) (tr : (P * Q).trace = P.trace) : P * Q = P := by
  have zero : P - P * Q = 0 := by
    apply eq_zero_of_trace_eq_zero
    · calc (P - P * Q) * (P - P * Q) = P * P - P * P * Q - P * Q * P + P * Q * (P * Q) := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
        _ = P - P * Q := by
            rw [iP, Matrix.mul_assoc P Q P, ← comm, ← Matrix.mul_assoc, iP, Matrix.mul_assoc P Q,
              ← Matrix.mul_assoc Q P Q, ← comm, Matrix.mul_assoc, iQ, ← Matrix.mul_assoc, iP]
            abel
    · rw [conjTranspose_sub, conjTranspose_mul, hP, hQ, comm]
    · rw [trace_sub, tr, sub_self]
  exact (sub_eq_zero.mp zero).symm

/-- **(Lemma 15.21), rows equal or disjoint.** Commuting projections `F_i` whose traces
`Tr(F_i F_j)` take one nonzero value (the Gram `G` of the proof, by Lemma 13.1) are pairwise equal or
orthogonal. -/
theorem eq_or_mul_eq_zero {J : Type} {F : J → Matrix Z Z ℂ} (idem : ∀ j, F j * F j = F j)
    (herm : ∀ j, (F j)ᴴ = F j) (comm : ∀ i j, F i * F j = F j * F i)
    (one : ∃ c, ∀ i j, (F i * F j).trace ≠ 0 → (F i * F j).trace = c) (i j : J) :
    F i * F j = 0 ∨ F i = F j := by
  obtain ⟨c, hc⟩ := one
  have projIJ : F i * F j * (F i * F j) = F i * F j := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (F j), ← comm, Matrix.mul_assoc, idem,
      ← Matrix.mul_assoc, idem]
  have hermIJ : (F i * F j)ᴴ = F i * F j := by rw [conjTranspose_mul, herm, herm, comm]
  by_cases z : (F i * F j).trace = 0
  · exact Or.inl (eq_zero_of_trace_eq_zero projIJ hermIJ z)
  · right
    have v := hc i j z
    have vi : (F i).trace = c := by
      have nz : (F i * F i).trace ≠ 0 := by
        intro h0
        rw [idem] at h0
        apply z
        rw [eq_zero_of_trace_eq_zero (idem i) (herm i) h0, Matrix.zero_mul, trace_zero]
      rw [← hc i i nz, idem]
    have vj : (F j).trace = c := by
      have nz : (F j * F j).trace ≠ 0 := by
        intro h0
        rw [idem] at h0
        apply z
        rw [eq_zero_of_trace_eq_zero (idem j) (herm j) h0, Matrix.mul_zero, trace_zero]
      rw [← hc j j nz, idem]
    have left := mul_eq_left_of_trace (idem i) (herm i) (idem j) (herm j) (comm i j) (by rw [v, vi])
    have right := mul_eq_left_of_trace (idem j) (herm j) (idem i) (herm i) (comm j i)
      (by rw [← comm, v, vj])
    rw [← left, comm, right]

end Rows

section Columns

variable {J : Type} [Fintype J] {P : J → Matrix X X ℂ} {F : J → Matrix Y Y ℂ}

/-- The `Y`-coefficient `B_{xx'} = Σ_j P_j(x,x') F_j` of `Σ_j P_j ⊗ F_j`. -/
def formCoefficient (P : J → Matrix X X ℂ) (F : J → Matrix Y Y ℂ) (x x' : X) : Matrix Y Y ℂ :=
  ∑ j, P j x x' • F j

/-- The contraction `Λ_k(B) = Σ_{x,x'} P_k(x',x) B_{xx'}`. -/
def contraction (Q : Matrix X X ℂ) (B : X → X → Matrix Y Y ℂ) : Matrix Y Y ℂ :=
  ∑ x, ∑ x', Q x' x • B x x'

/-- Contracting the form coefficients with `Q` gives `∑ⱼ tr(Q Pⱼ) Fⱼ`. -/
theorem contraction_formCoefficient (Q : Matrix X X ℂ) :
    contraction Q (formCoefficient P F) = ∑ j, (Q * P j).trace • F j := by
  have tr : ∀ j, (Q * P j).trace • F j = ∑ x, ∑ x', (Q x' x * P j x x') • F j := by
    intro j
    simp only [trace, diag, Matrix.mul_apply, Finset.sum_smul]
    exact Finset.sum_comm
  simp only [tr, contraction, formCoefficient, Finset.smul_sum, smul_smul]
  calc ∑ x, ∑ x', ∑ j, (Q x' x * P j x x') • F j
      = ∑ x, ∑ j, ∑ x', (Q x' x * P j x x') • F j :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ j, ∑ x, ∑ x', (Q x' x * P j x x') • F j := Finset.sum_comm

/-- The contraction of a product of two coefficient families is the product of the
contractions. -/
theorem contraction_mul (Q Q' : Matrix X X ℂ) (B : X → X → Matrix Y Y ℂ) :
    ∑ x, ∑ x', ∑ x₂, ∑ x₂', (Q x' x * Q' x₂' x₂) • (B x x' * B x₂ x₂') =
      contraction Q B * contraction Q' B := by
  simp only [contraction, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₂' _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- Exchange of two pairs of summation variables. -/
theorem sum_swap_pairs {M : Type} [AddCommMonoid M] (f : X → X → X → X → M) :
    ∑ x, ∑ x', ∑ x₂, ∑ x₂', f x x' x₂ x₂' = ∑ x₂, ∑ x₂', ∑ x, ∑ x', f x x' x₂ x₂' := by
  calc ∑ x, ∑ x', ∑ x₂, ∑ x₂', f x x' x₂ x₂'
      = ∑ x, ∑ x₂, ∑ x', ∑ x₂', f x x' x₂ x₂' :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x₂, ∑ x, ∑ x', ∑ x₂', f x x' x₂ x₂' := Finset.sum_comm
    _ = ∑ x₂, ∑ x, ∑ x₂', ∑ x', f x x' x₂ x₂' :=
        Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x₂, ∑ x₂', ∑ x, ∑ x', f x x' x₂ x₂' :=
        Finset.sum_congr rfl fun x₂ _ => Finset.sum_comm

/-- **(Lemma 15.21), the columns commute.** If the `Y`-coefficients of `Σ_j P_j ⊗ F_j` commute
(the two placements of `E` on two copies of `X` commute, by Corollary 13.2) and the `P_j` are pairwise
orthogonal projections, then `F_k F_l = F_l F_k` whenever `P_k, P_l ≠ 0`. -/
theorem formFactors_commute [DecidableEq J] (idem : ∀ j, P j * P j = P j) (herm : ∀ j, (P j)ᴴ = P j)
    (orth : ∀ i j, i ≠ j → P i * P j = 0)
    (comm : ∀ x x' x₂ x₂', formCoefficient P F x x' * formCoefficient P F x₂ x₂' =
      formCoefficient P F x₂ x₂' * formCoefficient P F x x')
    {k l : J} (hk : P k ≠ 0) (hl : P l ≠ 0) : F k * F l = F l * F k := by
  have read : ∀ i, contraction (P i) (formCoefficient P F) = (P i).trace • F i := by
    intro i
    rw [contraction_formCoefficient, Finset.sum_eq_single i]
    · rw [idem]
    · intro j _ hj; rw [orth i j (Ne.symm hj), trace_zero, zero_smul]
    · simp
  have nz : ∀ i, P i ≠ 0 → (P i).trace ≠ 0 := by
    intro i hi h0
    exact hi (eq_zero_of_trace_eq_zero (idem i) (herm i) h0)
  have swap := contraction_mul (P k) (P l) (formCoefficient P F)
  have swap' := contraction_mul (P l) (P k) (formCoefficient P F)
  have same : ∑ x, ∑ x', ∑ x₂, ∑ x₂', (P k x' x * P l x₂' x₂) •
      (formCoefficient P F x x' * formCoefficient P F x₂ x₂') =
      ∑ x, ∑ x', ∑ x₂, ∑ x₂', (P l x' x * P k x₂' x₂) •
      (formCoefficient P F x x' * formCoefficient P F x₂ x₂') := by
    rw [sum_swap_pairs]
    refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun x₂' _ =>
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    rw [comm, mul_comm]
  rw [swap, swap', read, read, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, mul_comm (P l).trace] at same
  exact smul_right_injective _ (mul_ne_zero (nz k hk) (nz l hl)) same

end Columns

section Amalgamate

open Classical in
/-- **Lemma 15.21, amalgamation.** Equal rows are amalgamated into `P_a` and the columns of a row into
`Q_a`: grouping the terms of `Σ_j P_j ⊗ F_j` by the value `Q` of `F_j` gives
`E = Σ_Q P_Q ⊗ Q` with `P_Q = Σ_{F_j = Q} P_j`. -/
theorem amalgamate {J : Type} [Fintype J] {E : Matrix (X × Y) (X × Y) ℂ} (P : J → Matrix X X ℂ)
    (F : J → Matrix Y Y ℂ) (form : E = ∑ j, P j ⊗ₖ F j) :
    E = ∑ Q ∈ Finset.univ.image F, (∑ j ∈ Finset.univ.filter (fun j => F j = Q), P j) ⊗ₖ Q := by
  rw [form]
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image F)
    (fun j _ => Finset.mem_image_of_mem F (Finset.mem_univ j)) (fun j => P j a b * F j c d)]
  exact Finset.sum_congr rfl fun Q _ =>
    Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]

end Amalgamate

section Weights

variable {Z A : Type} [Fintype Z] [DecidableEq Z] [Fintype A]

/-- **(Lemma 15.21), constant weights.** For pairwise orthogonal projections `P_a` and weights
`t_a`, if `Σ_a t_a P_a` is `c` times a projection (the partial trace of `E`, by Lemma 13.1), then every
weight on a nonzero `P_a` is `0` or `c`. -/
theorem weight_eq_zero_or {P : A → Matrix Z Z ℂ} (idem : ∀ a, P a * P a = P a)
    (orth : ∀ a b, a ≠ b → P a * P b = 0) (t : A → ℂ) {c : ℂ} {Pr : Matrix Z Z ℂ}
    (proj : Pr * Pr = Pr) (eq : ∑ a, t a • P a = c • Pr) (a : A) (ha : P a ≠ 0) :
    t a = 0 ∨ t a = c := by
  set M := ∑ a, t a • P a
  have act : ∀ b, M * P b = t b • P b := by
    intro b
    simp only [M, Finset.sum_mul, Matrix.smul_mul]
    rw [Finset.sum_eq_single b]
    · rw [idem]
    · intro a _ hab; rw [orth a b hab, smul_zero]
    · simp
  have sq : M * M = c • M := by
    rw [eq, Matrix.smul_mul, Matrix.mul_smul, proj]
  have h : (t a * t a) • P a = (c * t a) • P a := by
    calc (t a * t a) • P a = M * (M * P a) := by rw [act, Matrix.mul_smul, act, smul_smul]
      _ = (c * t a) • P a := by rw [← Matrix.mul_assoc, sq, Matrix.smul_mul, act, smul_smul]
  have h' : (t a * (t a - c)) • P a = 0 := by
    rw [mul_sub, sub_smul, h, mul_comm (t a) c, sub_self]
  rcases smul_eq_zero.mp h' with z | z
  · rcases mul_eq_zero.mp z with z | z
    · exact Or.inl z
    · exact Or.inr (sub_eq_zero.mp z)
  · exact absurd z ha

end Weights

section Support

open SymPlGH.Evaluation.Frames (tensorVec kronecker_mulVec_tensorVec)

variable {A : Type} [Fintype A]

/-- **(Lemma 15.21), the supports.** If `E = Σ_a P_a ⊗ Q_a` with pairwise orthogonal projections
`P_a` fixes `x₀ ⊗ y₀`, then `Q_a y₀ = y₀` whenever `P_a x₀ ≠ 0`. -/
theorem fixed_of_support {P : A → Matrix X X ℂ} {Q : A → Matrix Y Y ℂ}
    (idem : ∀ a, P a * P a = P a) (orth : ∀ a b, a ≠ b → P a * P b = 0)
    {x₀ : X → ℂ} {y₀ : Y → ℂ}
    (fix : (∑ a, P a ⊗ₖ Q a) *ᵥ tensorVec x₀ y₀ = tensorVec x₀ y₀) (a : A) (ha : P a *ᵥ x₀ ≠ 0) :
    Q a *ᵥ y₀ = y₀ := by
  have cut := congrArg (fun v => (P a ⊗ₖ (1 : Matrix Y Y ℂ)) *ᵥ v) fix
  simp only [mulVec_mulVec, Matrix.mul_sum, ← mul_kronecker_mul, Matrix.one_mul] at cut
  rw [Finset.sum_eq_single a, idem, kronecker_mulVec_tensorVec, kronecker_mulVec_tensorVec,
    one_mulVec] at cut
  · obtain ⟨x, hx⟩ := Function.ne_iff.mp ha
    funext y
    have := congrFun cut (x, y)
    simp only [tensorVec] at this
    exact mul_left_cancel₀ hx this
  · intro b _ hb; rw [orth a b (Ne.symm hb), zero_kronecker]
  · simp

/-- **(Lemma 15.21), the base summand is a line.** If `E = Σ_a P_a ⊗ Q_a` (pairwise orthogonal
projections `P_a`) satisfies `(K ⊗ L) E = 0`, with `L e' = e' ≠ 0` and `Q_{a₀} e' = e'`, then
`K P_{a₀} = 0`. With `K = 1 - |e⟩⟨e|` and `L = |e'⟩⟨e'|` (normalised), the hypothesis says that
the range of `E` meets no vector `f ⊗ e'` with `f ⊥ e` (otherwise `f ⊗ (⊗_k e_k)` would be a vector
of the range of `E` orthogonal to the unit and outside the product of the `e_k^⊥`), and the
conclusion is `P_{a₀} = |e⟩⟨e|` once `P_{a₀} e = e`. -/
theorem base_summand_line {P : A → Matrix X X ℂ} {Q : A → Matrix Y Y ℂ}
    (idem : ∀ a, P a * P a = P a) (orth : ∀ a b, a ≠ b → P a * P b = 0)
    {K : Matrix X X ℂ} {L : Matrix Y Y ℂ} {e' : Y → ℂ} (he' : e' ≠ 0) (hL : L *ᵥ e' = e')
    (kill : (K ⊗ₖ L) * ∑ a, P a ⊗ₖ Q a = 0) {a₀ : A} (hQ : Q a₀ *ᵥ e' = e') :
    K * P a₀ = 0 := by
  obtain ⟨y, hy⟩ := Function.ne_iff.mp he'
  ext x v
  -- read the column `f = P_{a₀} e_v`
  set f : X → ℂ := P a₀ *ᵥ Pi.single v 1
  have Ef : (∑ a, P a ⊗ₖ Q a) *ᵥ tensorVec f e' = tensorVec f e' := by
    rw [Matrix.sum_mulVec, Finset.sum_eq_single a₀]
    · rw [kronecker_mulVec_tensorVec, hQ, mulVec_mulVec, idem]
    · intro b _ hb
      rw [kronecker_mulVec_tensorVec, mulVec_mulVec, orth b a₀ hb, zero_mulVec]
      funext p; simp [tensorVec]
    · simp
  have zero := congrArg (fun M => M *ᵥ tensorVec f e') kill
  simp only [← mulVec_mulVec, Ef, kronecker_mulVec_tensorVec, hL, zero_mulVec] at zero
  have := congrFun zero (x, y)
  simp only [tensorVec, Pi.zero_apply] at this
  have hKf : (K *ᵥ f) x = 0 := (mul_eq_zero.mp this).resolve_right hy
  rw [Matrix.zero_apply, ← hKf]
  simp only [f, mulVec_mulVec]
  simp [mulVec, dotProduct, Pi.single_apply]

end Support

end SymPlGH.Evaluation.Odd.Matching
