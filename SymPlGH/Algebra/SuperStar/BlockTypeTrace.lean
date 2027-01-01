module

public import SymPlGH.Algebra.SuperStar.StarBlockTypes
public import SymPlGH.Algebra.SuperStar.MatrixChartTrivial

/-!
# The trace of the parity of a graded-simple algebra by its type

Section 15 (the graded-simple blocks of the vacuum), Lemma 15.21 (a
graded-simple algebra is of matrix type or of queer type; the two types do not mix, since `n^2 = 2 n'^2` has no
solution).

For a graded-simple finite `*`-superalgebra `A` with the standard trace, by the two types of its unit
(`FinSuperStarAlgebra.block_type`):
* **queer type**: the unit is `p + γ p` with `p`, `γ p` orthogonal central projections; then `c = p - γ p` is an
  odd central element with `c² = 1`, the left multiplication by `c` anticommutes with the parity and squares to
  one, so the parity has trace zero (`trace_γ_eq_zero_of_queer`);
* **matrix type**: the unit is minimal among all central projections; the algebra with the parity forgotten
  (`forgetParity`) is then simple, so its dimension is a square (`exists_matrixChart_of_trivialParity`).

Hence `A.N` is a square or the parity has trace zero (`exists_sq_or_trace_γ_eq_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

open Matrix

variable {A : FinSuperStarAlgebra}

/-- The unit of a graded-simple algebra is minimal among its even central projections. -/
theorem unit_minimal (hA : A.GradedSimple) (e : Fin A.N → ℂ) (he : A.EvenCentral e) (hee : A.mul e e = e)
    (heu : A.mul e A.u = e) : e = 0 ∨ e = A.u := by
  let I : Submodule ℂ (Fin A.N → ℂ) :=
    { carrier := {x | A.mul e x = x}
      add_mem' := fun {x y} hx hy => by
        change A.mul e x = x at hx
        change A.mul e y = y at hy
        change A.mul e (x + y) = x + y
        rw [mul_add, hx, hy]
      zero_mem' := by
        change A.mul e 0 = 0
        rw [mul_zero]
      smul_mem' := fun c x hx => by
        change A.mul e x = x at hx
        change A.mul e (c • x) = c • x
        rw [mul_smul, hx] }
  have hl : ∀ x ∈ I, ∀ y, A.mul y x ∈ I := fun x hx y => by
    change A.mul e (A.mul y x) = A.mul y x
    change A.mul e x = x at hx
    rw [← mul_assoc', ← he.2 y, mul_assoc', hx]
  have hr : ∀ x ∈ I, ∀ y, A.mul x y ∈ I := fun x hx y => by
    change A.mul e (A.mul x y) = A.mul x y
    change A.mul e x = x at hx
    rw [← mul_assoc', hx]
  have hγ : ∀ x ∈ I, A.γ *ᵥ x ∈ I := fun x hx => by
    change A.mul e (A.γ *ᵥ x) = A.γ *ᵥ x
    change A.mul e x = x at hx
    have h := A.γ_mul e x
    rw [hx, he.1] at h
    exact h.symm
  rcases hA I hl hr hγ with h | h
  · left
    have : e ∈ I := hee
    rw [h] at this
    exact (Submodule.mem_bot ℂ).mp this
  · right
    have : A.u ∈ I := by rw [h]; exact Submodule.mem_top
    change A.mul e A.u = A.u at this
    rw [← this, heu]

/-- **A queer unit gives a parity of trace zero**: for a central projection `p` with `p (γ p) = 0` and
`p + γ p = 1`, the element `c = p - γ p` is odd, central and squares to one, so the parity is conjugate to its
negative by the left multiplication by `c`. -/
theorem trace_γ_eq_zero_of_queer {p : Fin A.N → ℂ} (hp : A.Central p) (hpp : A.mul p p = p)
    (horth : A.mul p (A.γ *ᵥ p) = 0) (hsum : p + A.γ *ᵥ p = A.u) : A.γ.trace = 0 := by
  set c := p - A.γ *ᵥ p with hc
  have hcodd : A.γ *ᵥ c = -c := by
    rw [hc, mulVec_sub, γ_γ, neg_sub]
  have hgp : A.Central (A.γ *ᵥ p) := central_γ hp
  have hcc : A.mul c c = A.u := by
    have h1 : A.mul (A.γ *ᵥ p) p = 0 := by rw [hp (A.γ *ᵥ p), horth]
    rw [hc, mul_sub, sub_mul, sub_mul, hpp, horth, h1, γ_idem hpp, ← hsum]
    abel
  set L := A.leftMat c with hL
  have hLL : L * L = 1 := by rw [hL, ← leftMat_mul, hcc, leftMat_u]
  have hγL : A.γ * L = -(L * A.γ) := by
    rw [Matrix.ext_iff_mulVec]
    intro v
    rw [← mulVec_mulVec, Matrix.neg_mulVec, ← mulVec_mulVec, hL, leftMat_mulVec, leftMat_mulVec,
      A.γ_mul, hcodd, neg_mul]
  have key : A.γ.trace = -A.γ.trace := by
    calc A.γ.trace = (A.γ * (L * L)).trace := by rw [hLL, Matrix.mul_one]
      _ = ((A.γ * L) * L).trace := by rw [Matrix.mul_assoc]
      _ = (-(L * A.γ) * L).trace := by rw [hγL]
      _ = -(L * (A.γ * L)).trace := by rw [Matrix.neg_mul, trace_neg, Matrix.mul_assoc]
      _ = -((A.γ * L) * L).trace := by rw [trace_mul_comm L]
      _ = -A.γ.trace := by rw [Matrix.mul_assoc, hLL, Matrix.mul_one]
  have h2 : (2 : ℂ) * A.γ.trace = 0 := by linear_combination key
  simpa using h2

/-- **The algebra with its parity forgotten**: the same product, unit, star and trace, with `γ = 1`. -/
def forgetParity (A : FinSuperStarAlgebra) : FinSuperStarAlgebra where
  N := A.N
  γ := 1
  m := A.m
  u := A.u
  st := A.st
  γ_invol := Matrix.one_mul 1
  γ_herm := conjTranspose_one
  assoc := A.assoc
  unit_left := A.unit_left
  unit_right := A.unit_right
  even := fun x y => by simp only [one_mulVec]
  star_mul := A.star_mul
  star_star := A.star_star
  star_even := fun x => by simp only [one_mulVec]
  trace := A.trace
  form := A.form

/-- A unit minimal among the central projections makes the algebra with its parity forgotten simple. -/
theorem forgetParity_gradedSimple (hmin : A.MinimalCentral A.u) : (forgetParity A).GradedSimple := by
  intro I hl hr hγ
  obtain ⟨p, hpc, hpp, hpI⟩ := gradedIdeal_eq_range (A := forgetParity A) I hl hr hγ
  rcases hmin p (fun y => hpc.2 y) hpp ((forgetParity A).mul_one' p) with h | h
  · left
    rw [eq_bot_iff]
    intro x hx
    have hx' := (hpI x).mp hx
    have h0 : p = (0 : Fin (forgetParity A).N → ℂ) := h
    rw [h0, (forgetParity A).zero_mul] at hx'
    rw [Submodule.mem_bot]
    exact hx'.symm
  · right
    rw [eq_top_iff]
    intro x _
    refine (hpI x).mpr ?_
    have h1 : p = (forgetParity A).u := h
    rw [h1]
    exact (forgetParity A).one_mul' x

/-- **The dimension of a graded-simple standard algebra is a square, or its parity has trace zero**
(Lemma 15.21 and Section 15): matrix type gives a square dimension, queer type a parity of trace zero. -/
theorem exists_sq_or_trace_γ_eq_zero (hA : A.GradedSimple) (hstd : A.Standard) :
    (∃ s : ℕ, 0 < s ∧ A.N = s ^ 2) ∨ A.γ.trace = 0 := by
  by_cases hN : A.N = 0
  · right
    have : IsEmpty (Fin A.N) := by rw [hN]; infer_instance
    simp [Matrix.trace]
  have hNpos : 0 < A.N := Nat.pos_of_ne_zero hN
  have hu0 : A.u ≠ 0 := by
    intro h
    have hx := A.one_mul' (Pi.single ⟨0, hNpos⟩ 1)
    rw [h, zero_mul] at hx
    have := congrFun hx ⟨0, hNpos⟩
    simp at this
  have huc : A.EvenCentral A.u := ⟨γ_u, fun y => by rw [one_mul', mul_one']⟩
  rcases block_type huc (A.one_mul' A.u) hu0 (fun e he hee heu => unit_minimal hA e he hee heu) with
    hmin | ⟨p, hp, hpp, _, horth, hsum, _, _⟩
  · left
    obtain ⟨s, hs, hsN, _⟩ := exists_matrixChart_of_trivialParity (A := forgetParity A) rfl
      (forgetParity_gradedSimple hmin) hstd hNpos
    exact ⟨s, hs, hsN⟩
  · right
    exact trace_γ_eq_zero_of_queer hp hpp horth hsum

end SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
