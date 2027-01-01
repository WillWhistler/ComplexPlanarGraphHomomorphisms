module

public import SymPlGH.Evaluation.Odd.Codes.CutModel
public import SymPlGH.Evaluation.Odd.Codes.PassageAnnihilator

/-!
# The structure of the matching cut in coordinates (Section 15 and Lemma 15.17)

Section 15 (the product of `C`, its unit and grades), Section 15 (the symmetry of the super fibre
functor: `v_i ⊗ w_j ↦ (-1)^(ij) w_j ⊗ v_i`), Lemma 15.17.

`C = Matrix ι ι` is read in the coordinates `ι × ι` (`Codes.flatVec`). Its product (`mulC`), unit (`unitC`) and
super flip of `C ⊗ C` (`flipC`, the sign of the product of the parities of the matrix units) are matrices; on pure
tensors `vec2 x y` they act as `x ⊗ y ↦ x y` and `x ⊗ y ↦ (-1)^(|x||y|) y ⊗ x` (`mulC_vec2`, `flipC_vec2`). The
super commutator `scomC = mulC - mulC · flipC` sends `t ⊗ b` to `t b - b (γ t γ)` for odd `b` and `t b - b t` for
even `b` (`scomC_vec2_even`, `scomC_vec2_odd`): so an element of the vacuum annihilated by the super commutator against
the vacuum is supercentral (`superCentral_of_scom`), and conversely the even central elements are annihilated
(`scom_of_evenCentral`). This is the twist-corrected centre of Lemma 15.17 as an annihilator.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Algebra.Super SymPlGH.Evaluation.Odd.Selection
open scoped Kronecker

variable (A : SuperCutAlgebra)

/-- **The product of `C`** in the coordinates `ι × ι`: `x ⊗ y ↦ x y`. -/
def mulC : Matrix (A.ι × A.ι) ((A.ι × A.ι) × (A.ι × A.ι)) ℂ :=
  Matrix.of fun p q => if p.1 = q.1.1 ∧ q.1.2 = q.2.1 ∧ q.2.2 = p.2 then 1 else 0

/-- **The unit of `C`** in coordinates. -/
def unitC : Matrix (A.ι × A.ι) Unit ℂ :=
  Matrix.of fun p _ => if p.1 = p.2 then 1 else 0

/-- The parity of the matrix unit at `p`. -/
abbrev parC (p : A.ι × A.ι) : ZMod 2 := A.par p.1 + A.par p.2

/-- **The super flip of `C ⊗ C`** in coordinates (Section 15). -/
def flipC : Matrix ((A.ι × A.ι) × (A.ι × A.ι)) ((A.ι × A.ι) × (A.ι × A.ι)) ℂ :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then sgn (parC A q.1 * parC A q.2) else 0

/-- **The super commutator of `C`**: `x ⊗ y ↦ x y - (-1)^(|x||y|) y x`. -/
def scomC : Matrix (A.ι × A.ι) ((A.ι × A.ι) × (A.ι × A.ι)) ℂ := mulC A - mulC A * flipC A

/-- A pure tensor of `C ⊗ C` in coordinates. -/
def vec2 (x y : Matrix A.ι A.ι ℂ) : (A.ι × A.ι) × (A.ι × A.ι) → ℂ := fun q => x q.1.1 q.1.2 * y q.2.1 q.2.2

variable {A}

/-- The pair vector is additive in the first argument. -/
theorem vec2_add_left (x x' y : Matrix A.ι A.ι ℂ) : vec2 A (x + x') y = vec2 A x y + vec2 A x' y := by
  funext q; simp [vec2, add_mul]

/-- The pair vector is additive in the second argument. -/
theorem vec2_add_right (x y y' : Matrix A.ι A.ι ℂ) : vec2 A x (y + y') = vec2 A x y + vec2 A x y' := by
  funext q; simp [vec2, mul_add]

/-- The coordinate multiplication matrix sends the pair `(x, y)` to the coordinates of `x * y`. -/
theorem mulC_vec2 (x y : Matrix A.ι A.ι ℂ) : mulC A *ᵥ vec2 A x y = flatVec A (x * y) := by
  funext p
  obtain ⟨i, j⟩ := p
  simp only [mulVec, dotProduct, mulC, vec2, flatVec, Matrix.of_apply, Fintype.sum_prod_type, Matrix.mul_apply,
    ite_and, ite_mul, one_mul, zero_mul]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- The graded flip swaps homogeneous pairs with the sign of their degrees. -/
theorem flipC_vec2 {d e : ZMod 2} {x y : Matrix A.ι A.ι ℂ} (hx : IsHom A.par d x) (hy : IsHom A.par e y) :
    flipC A *ᵥ vec2 A x y = sgn (d * e) • vec2 A y x := by
  funext p
  simp only [mulVec, dotProduct, flipC, parC, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (p.2, p.1)]
  · simp only [and_self, ite_true, vec2]
    by_cases hxy : x p.2.1 p.2.2 * y p.1.1 p.1.2 = 0
    · rw [hxy, mul_zero]
      rcases mul_eq_zero.mp hxy with h | h <;> simp [h]
    · rw [hx _ _ (left_ne_zero_of_mul hxy), hy _ _ (right_ne_zero_of_mul hxy)]
      ring
  · intro q _ hq
    rw [ite_eq_right_iff.mpr (fun h => absurd (by rw [h.1, h.2]) hq), zero_mul]
  · simp

/-- For homogeneous `x` of degree `d` and `y` of degree `e`, the coordinate graded commutator sends
    the pair `(x, y)` to the coordinates of `x * y - sgn (d * e) • (y * x)`. -/
theorem scomC_vec2 {d e : ZMod 2} {x y : Matrix A.ι A.ι ℂ} (hx : IsHom A.par d x) (hy : IsHom A.par e y) :
    scomC A *ᵥ vec2 A x y = flatVec A (x * y) - sgn (d * e) • flatVec A (y * x) := by
  rw [scomC, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, flipC_vec2 hx hy, Matrix.mulVec_smul, mulC_vec2, mulC_vec2]

/-- Flattening a matrix to its coordinate vector is injective. -/
theorem flatVec_injective : Function.Injective (flatVec A) := by
  intro x y h
  ext i j
  exact congrFun h (i, j)

/-- Flattening is additive. -/
theorem flatVec_add (x y : Matrix A.ι A.ι ℂ) : flatVec A (x + y) = flatVec A x + flatVec A y := rfl

/-- **The super commutator against an even element of the vacuum.** -/
theorem scomC_vec2_even (t b : Matrix A.ι A.ι ℂ) (hb : IsHom A.par 0 b) :
    scomC A *ᵥ vec2 A t b = flatVec A (t * b - b * t) := by
  have ht : t = evenPart A.par t + oddPart A.par t := (evenPart_add_oddPart t).symm
  calc scomC A *ᵥ vec2 A t b
      = scomC A *ᵥ vec2 A (evenPart A.par t) b + scomC A *ᵥ vec2 A (oddPart A.par t) b := by
        rw [← Matrix.mulVec_add, ← vec2_add_left, ← ht]
    _ = flatVec A (evenPart A.par t * b - b * evenPart A.par t + (oddPart A.par t * b - b * oddPart A.par t)) := by
        rw [scomC_vec2 (isHom_evenPart t) hb, scomC_vec2 (isHom_oddPart t) hb]
        simp only [mul_zero, sgn_zero, one_smul]
        rfl
    _ = flatVec A (t * b - b * t) := by
        congr 1
        calc evenPart A.par t * b - b * evenPart A.par t + (oddPart A.par t * b - b * oddPart A.par t)
            = (evenPart A.par t + oddPart A.par t) * b - b * (evenPart A.par t + oddPart A.par t) := by
              rw [Matrix.add_mul, Matrix.mul_add]; abel
          _ = t * b - b * t := by rw [← ht]

/-- **The super commutator against an odd element of the vacuum**: `t b - b (γ t γ)`. -/
theorem scomC_vec2_odd (t b : Matrix A.ι A.ι ℂ) (hb : IsHom A.par 1 b) :
    scomC A *ᵥ vec2 A t b = flatVec A (t * b - b * (A.γ * t * A.γ)) := by
  have ht : t = evenPart A.par t + oddPart A.par t := (evenPart_add_oddPart t).symm
  have hγ : A.γ * t * A.γ = evenPart A.par t - oddPart A.par t := by
    have e1 := (isHom_evenPart (par := A.par) t).conj
    have e2 := (isHom_oddPart (par := A.par) t).conj
    rw [sgn_zero, one_smul] at e1
    rw [sgn_one, neg_one_smul] at e2
    nth_rewrite 1 [ht]
    rw [Matrix.mul_add, Matrix.add_mul, e1, e2, sub_eq_add_neg]
  calc scomC A *ᵥ vec2 A t b
      = scomC A *ᵥ vec2 A (evenPart A.par t) b + scomC A *ᵥ vec2 A (oddPart A.par t) b := by
        rw [← Matrix.mulVec_add, ← vec2_add_left, ← ht]
    _ = flatVec A (evenPart A.par t * b - b * evenPart A.par t + (oddPart A.par t * b + b * oddPart A.par t)) := by
        rw [scomC_vec2 (isHom_evenPart t) hb, scomC_vec2 (isHom_oddPart t) hb]
        simp only [zero_mul, one_mul, sgn_zero, sgn_one, one_smul, neg_smul, sub_neg_eq_add]
        rfl
    _ = flatVec A (t * b - b * (A.γ * t * A.γ)) := by
        congr 1
        rw [hγ]
        calc evenPart A.par t * b - b * evenPart A.par t + (oddPart A.par t * b + b * oddPart A.par t)
            = (evenPart A.par t + oddPart A.par t) * b - b * (evenPart A.par t - oddPart A.par t) := by
              rw [Matrix.add_mul, Matrix.mul_sub]; abel
          _ = t * b - b * (evenPart A.par t - oddPart A.par t) := by rw [← ht]

/-- **An element fixed by the parity is even.** -/
theorem isHom_zero_of_conj {x : Matrix A.ι A.ι ℂ} (h : A.γ * x * A.γ = x) : IsHom A.par 0 x := by
  intro i j hij
  by_contra hne
  have e := congrFun (congrFun h i) j
  rw [SuperCutAlgebra.γ, gradingOp_conj_apply] at e
  rcases zmod2_cases (A.par i + A.par j) with h0 | h1
  · exact hne h0
  · rw [h1, sgn_one] at e
    exact hij (by linear_combination (-1 / 2 : ℂ) * e)

/-- **An element negated by the parity is odd.** -/
theorem isHom_one_of_conj {x : Matrix A.ι A.ι ℂ} (h : A.γ * x * A.γ = -x) : IsHom A.par 1 x := by
  intro i j hij
  have e := congrFun (congrFun h i) j
  rw [SuperCutAlgebra.γ, gradingOp_conj_apply, Matrix.neg_apply] at e
  rcases zmod2_cases (A.par i + A.par j) with h0 | h1
  · rw [h0, sgn_zero, one_mul] at e
    exact absurd (by linear_combination (1 / 2 : ℂ) * e) hij
  · exact h1

/-- An element homogeneous of two different parities vanishes. -/
theorem eq_zero_of_isHom_add_one {p : ZMod 2} {x : Matrix A.ι A.ι ℂ} (h : IsHom A.par p x)
    (h' : IsHom A.par (p + 1) x) : x = 0 := by
  ext i j
  by_contra hne
  have e := (h i j hne).symm.trans (h' i j hne)
  have : (0 : ZMod 2) = 1 := by linear_combination e
  exact absurd this (by decide)

/-- Negatives of homogeneous matrices are homogeneous. -/
theorem isHom_neg {p : ZMod 2} {x : Matrix A.ι A.ι ℂ} (h : IsHom A.par p x) : IsHom A.par p (-x) := by
  simpa using h.smul (-1 : ℂ)

/-- Differences of homogeneous matrices of one degree are homogeneous. -/
theorem isHom_sub {p : ZMod 2} {x y : Matrix A.ι A.ι ℂ} (hx : IsHom A.par p x) (hy : IsHom A.par p y) :
    IsHom A.par p (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add (isHom_neg hy)

/-- **The super commutator against any element of `C`**: `t ⊗ b ↦ t b - b₀ t - b₁ (γ t γ)`. -/
theorem scomC_vec2_gen (t b : Matrix A.ι A.ι ℂ) :
    scomC A *ᵥ vec2 A t b =
      flatVec A (t * b - evenPart A.par b * t - oddPart A.par b * (A.γ * t * A.γ)) := by
  conv_lhs => rw [← evenPart_add_oddPart (par := A.par) b]
  rw [vec2_add_right, Matrix.mulVec_add, scomC_vec2_even t _ (isHom_evenPart b),
    scomC_vec2_odd t _ (isHom_oddPart b), ← flatVec_add]
  congr 1
  calc t * evenPart A.par b - evenPart A.par b * t + (t * oddPart A.par b - oddPart A.par b * (A.γ * t * A.γ))
      = t * (evenPart A.par b + oddPart A.par b) - evenPart A.par b * t -
          oddPart A.par b * (A.γ * t * A.γ) := by rw [Matrix.mul_add]; abel
    _ = _ := by rw [evenPart_add_oddPart]

/-- The flattening of zero is zero. -/
theorem flatVec_zero : flatVec A (0 : Matrix A.ι A.ι ℂ) = 0 := rfl

/-- **An element of the graded commutant of the vacuum is annihilated by the super commutator against the
vacuum.** -/
theorem scom_of_gComm {t b : Matrix A.ι A.ι ℂ} (ht : t ∈ A.gComm) (hb : b ∈ A.part 0) :
    scomC A *ᵥ vec2 A t b = 0 := by
  have hγ := A.part_γ hb
  have hb0 : evenPart A.par b ∈ A.part 0 := (A.part 0).smul_mem _ ((A.part 0).add_mem hb hγ)
  have hb1 : oddPart A.par b ∈ A.part 0 := (A.part 0).smul_mem _ ((A.part 0).sub_mem hb hγ)
  have c00 := gC_comm (isHom_evenPart t) (gC_evenPart ht) (isHom_evenPart b) (SuperCutAlgebra.mem_vacuumSub.mpr hb0)
  have c01 := gC_comm (isHom_evenPart t) (gC_evenPart ht) (isHom_oddPart b) (SuperCutAlgebra.mem_vacuumSub.mpr hb1)
  have c10 := gC_comm (isHom_oddPart t) (gC_oddPart ht) (isHom_evenPart b) (SuperCutAlgebra.mem_vacuumSub.mpr hb0)
  have c11 := gC_comm (isHom_oddPart t) (gC_oddPart ht) (isHom_oddPart b) (SuperCutAlgebra.mem_vacuumSub.mpr hb1)
  simp only [zero_mul, mul_zero, one_mul, sgn_zero, sgn_one, one_smul, neg_smul] at c00 c01 c10 c11
  rw [scomC_vec2_gen, ← flatVec_zero]
  congr 1
  rw [gradingOp_conj_eq]
  set t0 := evenPart A.par t
  set t1 := oddPart A.par t
  set b0 := evenPart A.par b
  set b1 := oddPart A.par b
  have et : t = t0 + t1 := (evenPart_add_oddPart t).symm
  have eb : b = b0 + b1 := (evenPart_add_oddPart b).symm
  rw [et, eb]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, c00, c01, c10, c11]
  abel

/-- **An element annihilated by the super commutator against the vacuum lies in the graded commutant of the
vacuum.** -/
theorem gComm_of_scom {m : Matrix A.ι A.ι ℂ} (h : ∀ b ∈ A.part 0, scomC A *ᵥ vec2 A m b = 0) :
    m ∈ A.gComm := by
  have split : ∀ (q : ZMod 2) (y : Matrix A.ι A.ι ℂ), IsHom A.par q y → y ∈ A.part 0 →
      evenPart A.par m * y = y * evenPart A.par m ∧ oddPart A.par m * y = sgn q • (y * oddPart A.par m) := by
    intro q y hy hyS
    have e := h y hyS
    rw [scomC_vec2_gen, ← flatVec_zero, hy.evenPart_eq, hy.oddPart_eq, gradingOp_conj_eq] at e
    have e' := flatVec_injective e
    set m0 := evenPart A.par m
    set m1 := oddPart A.par m
    have em : m = m0 + m1 := (evenPart_add_oddPart m).symm
    have h0 : IsHom A.par 0 m0 := isHom_evenPart m
    have h1 : IsHom A.par 1 m1 := isHom_oddPart m
    rw [em] at e'
    rcases zmod2_cases q with rfl | rfl
    · simp only [ite_true, Matrix.zero_mul, sub_zero] at e'
      have hE : IsHom A.par 0 (m0 * y - y * m0) :=
        isHom_sub (by simpa using h0.mul hy) (by simpa using hy.mul h0)
      have hO : IsHom A.par 1 (m1 * y - y * m1) :=
        isHom_sub (by simpa using h1.mul hy) (by simpa using hy.mul h1)
      have sum : (m0 * y - y * m0) + (m1 * y - y * m1) = 0 := by
        rw [← e', Matrix.add_mul, Matrix.mul_add]; abel
      have hO' : IsHom A.par (0 + 1) (m0 * y - y * m0) := by
        rw [eq_neg_of_add_eq_zero_left sum, zero_add]; exact isHom_neg hO
      have z0 := eq_zero_of_isHom_add_one hE hO'
      rw [z0, zero_add] at sum
      exact ⟨sub_eq_zero.mp z0, by rw [sgn_zero, one_smul]; exact sub_eq_zero.mp sum⟩
    · simp only [show (1 : ZMod 2) ≠ 0 by decide, ite_false, Matrix.zero_mul, sub_zero] at e'
      have hE : IsHom A.par 1 (m0 * y - y * m0) :=
        isHom_sub (by simpa using h0.mul hy) (by simpa using hy.mul h0)
      have hO : IsHom A.par 0 (m1 * y + y * m1) := by
        have e11 : (1 : ZMod 2) + 1 = 0 := by decide
        have a1 := h1.mul hy
        have a2 := hy.mul h1
        rw [e11] at a1 a2
        exact a1.add a2
      have sum : (m1 * y + y * m1) + (m0 * y - y * m0) = 0 := by
        rw [← e', Matrix.add_mul, Matrix.mul_sub]; abel
      have hE' : IsHom A.par (0 + 1) (m1 * y + y * m1) := by
        rw [eq_neg_of_add_eq_zero_left sum, zero_add]; exact isHom_neg hE
      have z0 := eq_zero_of_isHom_add_one hO hE'
      rw [z0, zero_add] at sum
      exact ⟨sub_eq_zero.mp sum, by rw [sgn_one, neg_one_smul]; exact eq_neg_of_add_eq_zero_left z0⟩
  have h0 : evenPart A.par m ∈ A.gComm :=
    mem_gradedCommutant_of_hom (isHom_evenPart m) fun q y hy hyS => by
      rw [zero_mul, sgn_zero, one_smul]; exact (split q y hy (SuperCutAlgebra.mem_vacuumSub.mp hyS)).1
  have h1 : oddPart A.par m ∈ A.gComm :=
    mem_gradedCommutant_of_hom (isHom_oddPart m) fun q y hy hyS => by
      rw [one_mul]; exact (split q y hy (SuperCutAlgebra.mem_vacuumSub.mp hyS)).2
  rw [← evenPart_add_oddPart (par := A.par) m]
  exact gC_add h0 h1

/-- **An element of the vacuum annihilated by the super commutator against the vacuum is supercentral**
(Lemma 15.17: the twist-corrected centre). -/
theorem superCentral_of_scom {t : Matrix A.ι A.ι ℂ} (ht : t ∈ A.part 0)
    (h : ∀ b ∈ A.part 0, scomC A *ᵥ vec2 A t b = 0) : A.SuperCentral t := by
  refine ⟨ht, fun b hb => ⟨fun hev => ?_, fun hodd => ?_⟩⟩
  · have := h b hb
    rw [scomC_vec2_even t b (isHom_zero_of_conj hev)] at this
    exact sub_eq_zero.mp (flatVec_injective (this.trans (by rfl)))
  · have := h b hb
    rw [scomC_vec2_odd t b (isHom_one_of_conj hodd)] at this
    exact sub_eq_zero.mp (flatVec_injective (this.trans (by rfl)))

/-- **The even central elements are annihilated by the super commutator against the vacuum.** -/
theorem scom_of_evenCentral {t : Matrix A.ι A.ι ℂ} (ht : A.EvenCentral t) {b : Matrix A.ι A.ι ℂ}
    (hb : b ∈ A.part 0) : scomC A *ᵥ vec2 A t b = 0 :=
  scom_of_gComm (SuperCutAlgebra.gComm_of_evenCentral ht) hb

/-- `Σ_p conj(x_p) y_p = Tr(xᴴ y)`. -/
theorem flatVec_inner (x y : Matrix A.ι A.ι ℂ) :
    ∑ p, star (flatVec A x p) * flatVec A y p = (xᴴ * y).trace := by
  simp only [flatVec, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- **The matrix of a linear map of `C` acts on the coordinates as the map.** -/
theorem flatMat_mulVec (T : Matrix A.ι A.ι ℂ →ₗ[ℂ] Matrix A.ι A.ι ℂ) (x : Matrix A.ι A.ι ℂ) :
    flatMat A T *ᵥ flatVec A x = flatVec A (T x) := by
  funext p
  have e : T x = ∑ i, ∑ j, x i j • T (single i j 1) := by
    conv_lhs => rw [matrix_eq_sum_single x]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [e]
  simp only [mulVec, dotProduct, flatMat, flatVec, Matrix.of_apply, Fintype.sum_prod_type, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

end SymPlGH.Evaluation.Odd.Codes
