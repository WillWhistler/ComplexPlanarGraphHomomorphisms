module

public import SymPlGH.Evaluation.Ordinary.StructuralAlphabet
public import SymPlGH.Problem.Projecting.ProjectingSpiderUnitary

/-!
# The braid relation of the four-cycle

Section 16: when the triangle slices of the core are
diagonalized by a unitary `G` (the triangle law of the projecting half), the
triangle multiplication `m(c; a, b) = S(a, b) / (n S(c, a) S(c, b))` is COPY
conjugated by `G`, so it is associative (`(A)`) and Frobenius (`(F)`). With
(F), (A) and the orthogonality of the rows of `S`, the four-cycle passes `m`
in both variables (`mult_passageNatural`, `mult_naturalLeft`). The four-cycle
is `n` times a composite of `m`, its adjoint, COPY and the unit
(`fourCycle_eq_read`), so the four-cycle passes itself: the braid relation
(`four_passageNatural`, `four_naturalLeft`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Parity
open SymPlGH.ProjectingSpider
open scoped Matrix Kronecker BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {n : ℕ} (D : TriangleData n)

/-- The triangle multiplication, times `n`: `T(c; a, b) = S(a, b) S̄(c, a) S̄(c, b)`. -/
def triT (c a b : Fin n) : ℂ := D.H a b * star (D.H c a) * star (D.H c b)

/-- The four-term sums `Σ_x S(a, x) S(b, x) S̄(c, x) S̄(d, x)`. -/
def fourSum (a b c d : Fin n) : ℂ :=
  ∑ x, D.H a x * D.H b x * star (D.H c x) * star (D.H d x)

section Diagonal

variable (G : Matrix (Fin n) (Fin n) ℂ) (hG : Gᴴ * G = 1) (tri : TriangleLaw D.H G)

include hG in
/-- The columns of the host matrix are orthonormal. -/
theorem col_orth (r s : Fin n) : ∑ x, star (G x r) * G x s = if r = s then 1 else 0 := by
  have := congrFun (congrFun hG r) s
  simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using this

include hG in
/-- The columns of the host matrix are orthonormal, in the conjugate order. -/
theorem col_orth' (r s : Fin n) : ∑ x, G x r * star (G x s) = if r = s then 1 else 0 := by
  have := congrArg star (col_orth G hG r s)
  simp only [star_sum, star_mul', star_star] at this
  calc ∑ x, G x r * star (G x s) = ∑ x, star (G x r) * G x s * 0 + ∑ x, G x r * star (G x s) := by
        simp
    _ = _ := by
        rw [Finset.sum_congr rfl fun x _ => mul_comm (G x r) (star (G x s))] at this ⊢
        simp only [mul_zero, Finset.sum_const_zero, zero_add]
        rw [Finset.sum_congr rfl fun x _ => mul_comm (star (G x s)) (G x r)] at this ⊢
        rw [this]
        split_ifs <;> simp

include hG in
/-- Contraction of a `G`-column against a conjugate `G`-column. -/
theorem contract (f g : Fin n → ℂ) :
    ∑ x, (∑ r, f r * star (G x r)) * (∑ s, G x s * g s) = ∑ r, f r * g r := by
  have e : ∀ x, (∑ r, f r * star (G x r)) * (∑ s, G x s * g s) =
      ∑ r, ∑ s, f r * g s * (star (G x r) * G x s) := fun x => by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, col_orth G hG]
  rw [Finset.sum_eq_single r]
  · simp
  · intro s _ hs; simp [Ne.symm hs]
  · simp

include hG in
/-- Contracting two vectors through the host matrix and its conjugate gives their pairing. -/
theorem contract' (f g : Fin n → ℂ) :
    ∑ x, (∑ r, f r * G x r) * (∑ s, star (G x s) * g s) = ∑ r, f r * g r := by
  have e : ∀ x, (∑ r, f r * G x r) * (∑ s, star (G x s) * g s) =
      ∑ r, ∑ s, f r * g s * (G x r * star (G x s)) := fun x => by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, col_orth' G hG]
  rw [Finset.sum_eq_single r]
  · simp
  · intro s _ hs; simp [Ne.symm hs]
  · simp

include tri in
/-- The triangle multiplication is COPY conjugated by `G`. -/
theorem triT_eq (c a b : Fin n) :
    triT D c a b = n * ∑ r, G c r * (star (G a r) * star (G b r)) := by
  have := congrArg star (tri c a b)
  simp only [physicalTriangle, star_mul', star_star, star_sum, star_natCast] at this
  unfold triT
  calc D.H a b * star (D.H c a) * star (D.H c b) = star (D.H c a) * star (D.H c b) * D.H a b := by
        ring
    _ = _ := this
    _ = _ := by
        first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
        exact Finset.sum_congr rfl fun r _ => by ring

include hG tri in
/-- **Associativity** of the triangle multiplication. -/
theorem triT_assoc (a b c y : Fin n) :
    ∑ x, triT D x a b * triT D y x c = ∑ x, triT D y a x * triT D x b c := by
  have l : ∀ x, triT D x a b * triT D y x c = (n : ℂ) ^ 2 *
      ((∑ r, (star (G a r) * star (G b r)) * G x r) *
        (∑ s, star (G x s) * (G y s * star (G c s)))) := fun x => by
    rw [triT_eq D G tri x a b, triT_eq D G tri y x c]
    rw [pow_two]
    have e1 : ∑ r, G x r * (star (G a r) * star (G b r)) =
        ∑ r, (star (G a r) * star (G b r)) * G x r := Finset.sum_congr rfl fun _ _ => by ring
    have e2 : ∑ s, G y s * (star (G x s) * star (G c s)) =
        ∑ s, star (G x s) * (G y s * star (G c s)) := Finset.sum_congr rfl fun _ _ => by ring
    rw [e1, e2]
    ring
  have r' : ∀ x, triT D y a x * triT D x b c = (n : ℂ) ^ 2 *
      ((∑ r, (G y r * star (G a r)) * star (G x r)) *
        (∑ s, G x s * (star (G b s) * star (G c s)))) := fun x => by
    rw [triT_eq D G tri y a x, triT_eq D G tri x b c]
    rw [pow_two]
    have e1 : ∑ r, G y r * (star (G a r) * star (G x r)) =
        ∑ r, (G y r * star (G a r)) * star (G x r) := Finset.sum_congr rfl fun _ _ => by ring
    rw [e1]
    ring
  simp only [l, r', ← Finset.mul_sum]
  rw [contract' G hG, contract G hG]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

include hG tri in
/-- **The Frobenius law** of the triangle multiplication. -/
theorem triT_frobenius (a c y₁ y₂ : Fin n) :
    ∑ x, triT D y₁ a x * star (triT D c x y₂) = ∑ z, star (triT D z y₁ y₂) * triT D z a c := by
  have sT : ∀ c a b, star (triT D c a b) = n * ∑ r, star (G c r) * (G a r * G b r) := fun c a b => by
    rw [triT_eq D G tri c a b]
    simp only [star_mul', star_natCast, star_sum, star_star]
  have l : ∀ x, triT D y₁ a x * star (triT D c x y₂) = (n : ℂ) ^ 2 *
      ((∑ r, (G y₁ r * star (G a r)) * star (G x r)) *
        (∑ s, G x s * (star (G c s) * G y₂ s))) := fun x => by
    rw [triT_eq D G tri y₁ a x, sT c x y₂, pow_two]
    have e1 : ∑ r, G y₁ r * (star (G a r) * star (G x r)) =
        ∑ r, (G y₁ r * star (G a r)) * star (G x r) := Finset.sum_congr rfl fun _ _ => by ring
    have e2 : ∑ s, star (G c s) * (G x s * G y₂ s) =
        ∑ s, G x s * (star (G c s) * G y₂ s) := Finset.sum_congr rfl fun _ _ => by ring
    rw [e1, e2]
    ring
  have r' : ∀ z, star (triT D z y₁ y₂) * triT D z a c = (n : ℂ) ^ 2 *
      ((∑ r, (G y₁ r * G y₂ r) * star (G z r)) *
        (∑ s, G z s * (star (G a s) * star (G c s)))) := fun z => by
    rw [sT z y₁ y₂, triT_eq D G tri z a c, pow_two]
    have e1 : ∑ r, star (G z r) * (G y₁ r * G y₂ r) =
        ∑ r, (G y₁ r * G y₂ r) * star (G z r) := Finset.sum_congr rfl fun _ _ => by ring
    rw [e1]
    ring
  simp only [l, r', ← Finset.mul_sum]
  rw [contract G hG, contract G hG]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

include hG tri in
/-- (F) of Lemma 16.3. -/
theorem fourSum_frobenius (a c y₁ y₂ : Fin n) :
    star (D.H y₁ a) * D.H c y₂ * fourSum D a c y₁ y₂ =
      star (D.H y₁ y₂) * D.H a c * fourSum D y₁ y₂ a c := by
  have h := triT_frobenius D G hG tri a c y₁ y₂
  simp only [triT, star_mul, star_star] at h
  unfold fourSum
  rw [Finset.mul_sum, Finset.mul_sum]
  convert h using 1
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [D.symmetric x y₂]
    ring
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [D.symmetric y₁ x, D.symmetric y₂ x, D.symmetric a x, D.symmetric c x]
    ring

include hG tri in
/-- (A) of Lemma 16.3. -/
theorem fourSum_assoc (a b c d : Fin n) :
    D.H a b * star (D.H d c) *
        ∑ x, D.H x c * star (D.H x a) * star (D.H x b) * star (D.H x d) =
      star (D.H d a) * D.H b c *
        ∑ x, D.H a x * star (D.H x d) * star (D.H x b) * star (D.H x c) := by
  have h := triT_assoc D G hG tri a b c d
  simp only [triT] at h
  rw [Finset.mul_sum, Finset.mul_sum]
  convert h using 1
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [D.symmetric d x]
    ring
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [D.symmetric d x]
    ring

end Diagonal

/-- The numerator of the four-cycle: `S(d, u) S(a, c) S̄(d, a) S̄(u, c)`. -/
def fourNum (d u a c : Fin n) : ℂ := D.H d u * D.H a c * star (D.H d a) * star (D.H u c)

/-- The entries of the four-cycle as numerators divided by `n`. -/
theorem fourCycle_eq_num (d u a c : Fin n) : fourCycle D (d, u) (a, c) = fourNum D d u a c / n := rfl

/-- `Σ_p S(i, p) S̄(j, p) Φ(p)`-collapse in the form used below. -/
theorem sum_rows_collapse (i : Fin n) (A : Fin n → ℂ) :
    ∑ w, A w * ∑ p, D.H i p * star (D.H w p) = n * A i := by
  simp only [H_rows' D]
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro w _ hw; simp [Ne.symm hw]
  · simp

section Natural

variable (hF : ∀ a c y₁ y₂ : Fin n, star (D.H y₁ a) * D.H c y₂ * fourSum D a c y₁ y₂ =
    star (D.H y₁ y₂) * D.H a c * fourSum D y₁ y₂ a c)
  (hA : ∀ a b c d : Fin n, D.H a b * star (D.H d c) *
      ∑ x, D.H x c * star (D.H x a) * star (D.H x b) * star (D.H x d) =
    star (D.H d a) * D.H b c * ∑ x, D.H a x * star (D.H x d) * star (D.H x b) * star (D.H x c))

include hF hA in
/-- **The four-cycle passes the triangle multiplication in the second variable**, numerators. -/
theorem mult_right_num (y e' e x₁ x₂ : Fin n) :
    ∑ p₁, ∑ p₂, ∑ e₁, triT D y p₁ p₂ * (fourNum D p₁ e₁ e x₁ * fourNum D p₂ e' e₁ x₂) =
      n * ∑ y', fourNum D y e' e y' * triT D y' x₁ x₂ := by
  -- the sum over `p₁` is a four-term sum
  have s1 : ∑ p₁, ∑ p₂, ∑ e₁, triT D y p₁ p₂ * (fourNum D p₁ e₁ e x₁ * fourNum D p₂ e' e₁ x₂) =
      ∑ p₂, ∑ e₁, (star (D.H y p₂) * (D.H e x₁ * star (D.H e₁ x₁) * D.H p₂ e' * D.H e₁ x₂ * star (D.H e' x₂)) *
        star (D.H p₂ e₁)) * fourSum D p₂ e₁ y e := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [fourSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    simp only [triT, fourNum]
    simp only [D.symmetric p₁ p₂, D.symmetric p₁ e₁, D.symmetric p₁ e]
    ring
  -- (F) moves the four-term sum to the outer labels
  have s2 : ∀ p₂ e₁, (star (D.H y p₂) * (D.H e x₁ * star (D.H e₁ x₁) * D.H p₂ e' * D.H e₁ x₂ *
        star (D.H e' x₂)) * star (D.H p₂ e₁)) * fourSum D p₂ e₁ y e =
      (star (D.H y e) * star (D.H e₁ e) * (D.H e x₁ * star (D.H e₁ x₁) * D.H p₂ e' * D.H e₁ x₂ *
        star (D.H e' x₂))) * fourSum D y e p₂ e₁ := by
    intro p₂ e₁
    have f := hF p₂ e₁ y e
    have u1 := D.entry_unit e₁ e
    have u2 := D.entry_unit p₂ e₁
    linear_combination (star (D.H e₁ e) * (D.H e x₁ * star (D.H e₁ x₁) * D.H p₂ e' * D.H e₁ x₂ *
        star (D.H e' x₂)) * star (D.H p₂ e₁)) * f -
      (star (D.H y p₂) * (D.H e x₁ * star (D.H e₁ x₁) * D.H p₂ e' * D.H e₁ x₂ * star (D.H e' x₂)) *
        star (D.H p₂ e₁) * fourSum D p₂ e₁ y e) * u1 +
      (star (D.H y e) * star (D.H e₁ e) * (D.H e x₁ * star (D.H e₁ x₁) * D.H p₂ e' * D.H e₁ x₂ *
        star (D.H e' x₂)) * fourSum D y e p₂ e₁) * u2
  -- the sum over `p₂` is a row orthogonality
  have s3 : ∀ e₁, ∑ p₂, (star (D.H y e) * star (D.H e₁ e) * (D.H e x₁ * star (D.H e₁ x₁) * D.H p₂ e' *
        D.H e₁ x₂ * star (D.H e' x₂))) * fourSum D y e p₂ e₁ =
      n * (star (D.H y e) * star (D.H e₁ e) * D.H e x₁ * star (D.H e₁ x₁) * D.H e₁ x₂ * star (D.H e' x₂) *
        (D.H y e' * D.H e e' * star (D.H e₁ e'))) := by
    intro e₁
    have e : ∀ p₂, (star (D.H y e) * star (D.H e₁ e) * (D.H e x₁ * star (D.H e₁ x₁) * D.H p₂ e' *
          D.H e₁ x₂ * star (D.H e' x₂))) * fourSum D y e p₂ e₁ =
        ∑ w, (star (D.H y e) * star (D.H e₁ e) * D.H e x₁ * star (D.H e₁ x₁) * D.H e₁ x₂ * star (D.H e' x₂) *
          (D.H y w * D.H e w * star (D.H e₁ w))) * (D.H e' p₂ * star (D.H w p₂)) := by
      intro p₂
      rw [fourSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [D.symmetric p₂ e', D.symmetric p₂ w]
      ring
    simp only [e]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    rw [sum_rows_collapse D e']
  rw [s1]
  simp only [s2]
  rw [Finset.sum_comm]
  simp only [s3]
  rw [← Finset.mul_sum]
  first | refine congrArg (HMul.hMul _) ?_ | congr 1
  -- (A) identifies the two sides
  have a := hA e x₁ x₂ e'
  have u := D.entry_unit e e'
  have lhs : ∑ e₁, star (D.H y e) * star (D.H e₁ e) * D.H e x₁ * star (D.H e₁ x₁) * D.H e₁ x₂ *
        star (D.H e' x₂) * (D.H y e' * D.H e e' * star (D.H e₁ e')) =
      star (D.H y e) * D.H y e' * D.H e e' * (D.H e x₁ * star (D.H e' x₂) *
        ∑ x, D.H x x₂ * star (D.H x e) * star (D.H x x₁) * star (D.H x e')) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  have rhs : ∑ y', fourNum D y e' e y' * triT D y' x₁ x₂ =
      D.H y e' * star (D.H y e) * D.H x₁ x₂ *
        ∑ x, D.H e x * star (D.H x e') * star (D.H x x₁) * star (D.H x x₂) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [fourNum, triT]
    simp only [D.symmetric e' x]
    ring
  rw [lhs, rhs, a]
  simp only [D.symmetric e' e]
  linear_combination (star (D.H y e) * D.H y e' * D.H x₁ x₂ *
    ∑ x, D.H e x * star (D.H x e') * star (D.H x x₁) * star (D.H x x₂)) * u

include hF hA in
/-- **The four-cycle passes the triangle multiplication in the first variable**, numerators. -/
theorem mult_left_num (z x' a b z₀ : Fin n) :
    n * ∑ x, fourNum D z x' x z₀ * triT D x a b =
      ∑ p₁, ∑ p₂, ∑ y, triT D x' p₁ p₂ * (fourNum D z p₁ a y * fourNum D y p₂ b z₀) := by
  have s1 : ∑ p₁, ∑ p₂, ∑ y, triT D x' p₁ p₂ * (fourNum D z p₁ a y * fourNum D y p₂ b z₀) =
      ∑ p₁, ∑ y, (star (D.H x' p₁) * ((D.H z p₁ * D.H a y * star (D.H z a)) *
        (D.H b z₀ * star (D.H y b))) * star (D.H p₁ y)) * fourSum D p₁ y x' z₀ := by
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [fourSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    simp only [triT, fourNum]
    simp only [D.symmetric p₂ z₀]
    ring
  have s2 : ∀ p₁ y, (star (D.H x' p₁) * ((D.H z p₁ * D.H a y * star (D.H z a)) *
        (D.H b z₀ * star (D.H y b))) * star (D.H p₁ y)) * fourSum D p₁ y x' z₀ =
      (star (D.H x' z₀) * star (D.H y z₀) * ((D.H z p₁ * D.H a y * star (D.H z a)) *
        (D.H b z₀ * star (D.H y b)))) * fourSum D x' z₀ p₁ y := by
    intro p₁ y
    have f := hF p₁ y x' z₀
    have u1 := D.entry_unit y z₀
    have u2 := D.entry_unit p₁ y
    linear_combination (star (D.H y z₀) * ((D.H z p₁ * D.H a y * star (D.H z a)) *
        (D.H b z₀ * star (D.H y b))) * star (D.H p₁ y)) * f -
      ((star (D.H x' p₁) * ((D.H z p₁ * D.H a y * star (D.H z a)) *
        (D.H b z₀ * star (D.H y b))) * star (D.H p₁ y)) * fourSum D p₁ y x' z₀) * u1 +
      ((star (D.H x' z₀) * star (D.H y z₀) * ((D.H z p₁ * D.H a y * star (D.H z a)) *
        (D.H b z₀ * star (D.H y b)))) * fourSum D x' z₀ p₁ y) * u2
  have s3 : ∀ y, ∑ p₁, (star (D.H x' z₀) * star (D.H y z₀) * ((D.H z p₁ * D.H a y *
        star (D.H z a)) * (D.H b z₀ * star (D.H y b)))) * fourSum D x' z₀ p₁ y =
      n * (star (D.H x' z₀) * star (D.H y z₀) * D.H a y * star (D.H z a) * D.H b z₀ *
        star (D.H y b) * (D.H x' z * D.H z₀ z * star (D.H y z))) := by
    intro y
    have e : ∀ p₁, (star (D.H x' z₀) * star (D.H y z₀) * ((D.H z p₁ * D.H a y *
          star (D.H z a)) * (D.H b z₀ * star (D.H y b)))) * fourSum D x' z₀ p₁ y =
        ∑ w, (star (D.H x' z₀) * star (D.H y z₀) * D.H a y * star (D.H z a) * D.H b z₀ *
          star (D.H y b) * (D.H x' w * D.H z₀ w * star (D.H y w))) *
            (D.H z p₁ * star (D.H w p₁)) := by
      intro p₁
      rw [fourSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [D.symmetric p₁ w]
      ring
    simp only [e]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    rw [sum_rows_collapse D z]
  rw [s1]
  simp only [s2]
  rw [Finset.sum_comm]
  simp only [s3]
  rw [← Finset.mul_sum]
  first | refine congrArg (HMul.hMul _) ?_ | congr 1
  have ha := hA a b z₀ z
  have u := D.entry_unit z z₀
  have lhs : ∑ x, fourNum D z x' x z₀ * triT D x a b =
      D.H z x' * star (D.H x' z₀) * (D.H a b *
        ∑ x, D.H x z₀ * star (D.H x a) * star (D.H x b) * star (D.H x z)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [fourNum, triT]
    simp only [D.symmetric z x]
    ring
  have rhs : ∑ y, star (D.H x' z₀) * star (D.H y z₀) * D.H a y * star (D.H z a) * D.H b z₀ *
        star (D.H y b) * (D.H x' z * D.H z₀ z * star (D.H y z)) =
      D.H z x' * star (D.H x' z₀) * D.H z z₀ * (star (D.H z a) * D.H b z₀ *
        ∑ x, D.H a x * star (D.H x z) * star (D.H x b) * star (D.H x z₀)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [D.symmetric x' z, D.symmetric z₀ z]
    ring
  rw [lhs, rhs, ← ha]
  linear_combination (-1 : ℂ) * (D.H z x' * star (D.H x' z₀) * D.H a b *
    ∑ x, D.H x z₀ * star (D.H x a) * star (D.H x b) * star (D.H x z)) * u

end Natural

/-- The generators of the triangle multiplication alphabet: COPY, its unit, the triangle
multiplication. -/
inductive BraidGen : Word Unit → Word Unit → Type
  | copy : BraidGen (.letter ()) (.tensor (.letter ()) (.letter ()))
  | unit : BraidGen .empty (.letter ())
  | mult : BraidGen (.tensor (.letter ()) (.letter ())) (.letter ())

/-- The triangle multiplication `m(c; a, b) = S(a, b) S̄(c, a) S̄(c, b) / n`. -/
def multMatrix : Matrix (Fin n) (Fin n × Fin n) ℂ := fun c ab => triT D c ab.1 ab.2 / n

/-- **The alphabet of COPY, its unit and the triangle multiplication.** -/
def braidAlphabet : Alphabet Unit where
  dim _ := n
  Gen := BraidGen
  read
    | .copy => SymPlGH.Evaluation.Frames.copyMatrix (Fin n)
    | .unit => unitMatrix (n := n)
    | .mult => multMatrix D

/-- The composite `n⁻¹ R` of the triangle multiplication, its adjoint, COPY and the unit:
`(1 ⊗ ñ) α (δ ⊗ 1) (m ⊗ 1) α⁻¹ (1 ⊗ δ)` with `ñ = λ_ρ (1 ⊗ ε) α (m* ⊗ 1)`. -/
def fourDiagram : Diagram (braidAlphabet D).Gen (.tensor (.letter ()) (.letter ()))
    (.tensor (.letter ()) (.letter ())) :=
  let V : Word Unit := .letter ()
  let δ : Diagram (braidAlphabet D).Gen V (.tensor V V) := .gen BraidGen.copy
  let μ : Diagram (braidAlphabet D).Gen (.tensor V V) V := .gen BraidGen.mult
  let ε : Diagram (braidAlphabet D).Gen (.tensor V V) .empty :=
    .comp (.adjoint δ) (.adjoint (.gen BraidGen.unit))
  let ν : Diagram (braidAlphabet D).Gen (.tensor V V) V :=
    .comp (.comp (.comp (.tensor (.adjoint μ) (.id V)) (.assoc V V V)) (.tensor (.id V) ε)) (.unitR V)
  .comp (.comp (.comp (.comp (.comp (.tensor (.id V) δ) (.adjoint (.assoc V V V)))
    (.tensor μ (.id V))) (.tensor δ (.id V))) (.assoc V V V)) (.tensor (.id V) ν)

/-- Entrywise formula for `(1 ⊗ₖ M) * B`. -/
theorem one_kron_mul_apply {α β γ ι : Type} [Fintype α] [Fintype β] [DecidableEq α]
    (M : Matrix γ β ℂ) (B : Matrix (α × β) ι ℂ) (x : α) (y : γ) (q : ι) :
    (((1 : Matrix α α ℂ) ⊗ₖ M) * B) (x, y) q = ∑ z, M y z * B (x, z) q := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · simp [Matrix.kroneckerMap_apply]
  · intro b _ hb
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hb]
  · simp

/-- Entrywise formula for `(M ⊗ₖ 1) * B`. -/
theorem kron_one_mul_apply' {α β γ ι : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (M : Matrix γ α ℂ) (B : Matrix (α × β) ι ℂ) (x : γ) (y : β) (q : ι) :
    ((M ⊗ₖ (1 : Matrix β β ℂ)) * B) (x, y) q = ∑ z, M x z * B (z, y) q := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single y]
  · simp [Matrix.kroneckerMap_apply]
  · intro b _ hb
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hb]
  · simp

/-- Left multiplication by the matrix of an equivalence reindexes the rows. -/
theorem ofEquiv_mul_apply {α β ι : Type} [Fintype α] [DecidableEq β] (e : α ≃ β)
    (B : Matrix α ι ℂ) (y : β) (q : ι) : (ofEquiv e * B) y q = B (e.symm y) q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm y)]
  · simp [ofEquiv_apply]
  · intro b _ hb
    have : y ≠ e b := fun h => hb (by rw [h, Equiv.symm_apply_apply])
    simp [ofEquiv_apply, this]
  · simp

/-- The entries of the reading of the four-cycle diagram. -/
theorem fourDiagram_apply (d e a c : Fin n) :
    (braidAlphabet D).read' (fourDiagram D) (d, e) (a, c) =
      triT D d a c / n * (star (triT D d e c) / n) := by
  have hc : ∀ x y z : Fin n, SymPlGH.Evaluation.Frames.copyMatrix (Fin n) (x, y) z =
      if x = z ∧ y = z then 1 else 0 := fun _ _ _ => rfl
  -- the stages
  set B1 : Matrix ((Fin n × Fin n) × Fin n) (Fin n × Fin n) ℂ :=
    (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)))ᴴ *
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ SymPlGH.Evaluation.Frames.copyMatrix (Fin n)) with hB1
  have b1 : ∀ a' c₁ c₂ a c, B1 ((a', c₁), c₂) (a, c) =
      if a' = a ∧ c₁ = c ∧ c₂ = c then 1 else 0 := by
    intro a' c₁ c₂ a c
    rw [hB1, ofEquiv_adj, ofEquiv_mul_apply]
    simp only [Equiv.symm_symm, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      hc]
    by_cases h1 : a' = a <;> by_cases h2 : c₁ = c <;> by_cases h3 : c₂ = c <;> simp [h1, h2, h3]
  set B2 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
    (multMatrix D ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * B1 with hB2
  have b2 : ∀ x c₂ a c, B2 (x, c₂) (a, c) = if c₂ = c then multMatrix D x (a, c) else 0 := by
    intro x c₂ a c
    rw [hB2, kron_one_mul_apply']
    rw [Fintype.sum_eq_single (a, c)]
    · rw [b1]; by_cases h : c₂ = c <;> simp [h]
    · rintro ⟨a', c₁⟩ hne
      rw [b1]
      have : ¬ (a' = a ∧ c₁ = c ∧ c₂ = c) := fun h => hne (by rw [h.1, h.2.1])
      simp [this]
  set B3 : Matrix (Fin n × (Fin n × Fin n)) (Fin n × Fin n) ℂ :=
    ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) *
      ((SymPlGH.Evaluation.Frames.copyMatrix (Fin n) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * B2) with hB3
  have b3 : ∀ d₁ d₂ c₂ a c, B3 (d₁, (d₂, c₂)) (a, c) =
      if d₁ = d₂ ∧ c₂ = c then multMatrix D d₁ (a, c) else 0 := by
    intro d₁ d₂ c₂ a c
    rw [hB3, ofEquiv_mul_apply]
    simp only [Equiv.prodAssoc_symm_apply]
    rw [kron_one_mul_apply', Finset.sum_eq_single d₁]
    · rw [b2, hc]
      by_cases h1 : d₁ = d₂ <;> by_cases h2 : c₂ = c <;> simp [h1, h2, eq_comm]
    · intro b _ hb
      rw [hc]
      have : ¬ (d₁ = b ∧ d₂ = b) := fun h => hb h.1.symm
      simp [this]
    · simp
  -- the bent adjoint of the multiplication
  set N : Matrix (Fin n) (Fin n × Fin n) ℂ :=
    ofEquiv (Equiv.prodUnique (Fin n) Unit) *
      (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ((unitMatrix (n := n))ᴴ *
        (SymPlGH.Evaluation.Frames.copyMatrix (Fin n))ᴴ)) *
        (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) *
          ((multMatrix D)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)))) with hN
  have eps : ∀ z₁ z₂ : Fin n, ((unitMatrix (n := n))ᴴ *
      (SymPlGH.Evaluation.Frames.copyMatrix (Fin n))ᴴ) () (z₁, z₂) = if z₁ = z₂ then 1 else 0 := by
    intro z₁ z₂
    rw [Matrix.mul_apply, Finset.sum_eq_single z₁]
    · simp only [Matrix.conjTranspose_apply, unitMatrix, hc, star_one, one_mul]
      by_cases h : z₁ = z₂ <;> simp [h, eq_comm]
    · intro b _ hb
      simp only [Matrix.conjTranspose_apply, hc]
      have : ¬ (z₁ = b ∧ z₂ = b) := fun h => hb h.1.symm
      simp [this]
    · simp
  have k2 : ∀ e' d' c' z₁ z₂ : Fin n, (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) *
      ((multMatrix D)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) (e', (z₁, z₂)) (d', c') =
        star (multMatrix D d' (e', z₁)) * (if z₂ = c' then 1 else 0) := by
    intro e' d' c' z₁ z₂
    rw [ofEquiv_mul_apply]
    simp [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  have nN : ∀ e' d' c', N e' (d', c') = star (multMatrix D d' (e', c')) := by
    intro e' d' c'
    rw [hN, ofEquiv_mul_apply]
    simp only [Equiv.prodUnique_symm_apply]
    rw [one_kron_mul_apply, Fintype.sum_eq_single (c', c')]
    · rw [eps, k2]; simp
    · rintro ⟨z₁, z₂⟩ hne
      rw [eps, k2]
      by_cases h1 : z₁ = z₂
      · subst h1
        have : z₁ ≠ c' := fun h => hne (by rw [h])
        simp [this]
      · simp [h1]
  have top : (braidAlphabet D).read' (fourDiagram D) =
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ N) * B3 := by
    simp only [fourDiagram, Alphabet.read', braidAlphabet, hB3, hB2, hB1, hN, Matrix.mul_assoc]
  rw [top]
  show (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ N) * B3) (d, e) (a, c) = _
  rw [one_kron_mul_apply, Fintype.sum_eq_single (d, c)]
  · rw [nN, b3]
    simp only [and_self, ite_true, multMatrix, star_div₀, star_natCast]
    ring
  · rintro ⟨d', c'⟩ hne
    rw [b3]
    have : ¬ (d = d' ∧ c' = c) := fun h => hne (by rw [h.1, h.2])
    simp [this]

/-- **The four-cycle is `n` times the composite** `fourDiagram`. -/
theorem fourCycle_eq_read :
    fourCycle D = (n : ℂ) • (braidAlphabet D).read' (fourDiagram D) := by
  ext ⟨d, e⟩ ⟨a, c⟩
  show fourCycle D (d, e) (a, c) = (n : ℂ) * (braidAlphabet D).read' (fourDiagram D) (d, e) (a, c)
  rw [fourDiagram_apply, fourCycle_eq_num]
  have hn : (n : ℂ) ≠ 0 := D.n_ne_zero
  have u := D.entry_unit d c
  have prod : triT D d a c * star (triT D d e c) = fourNum D d e a c := by
    simp only [triT, fourNum, star_mul', star_star]
    linear_combination (D.H d e * D.H a c * star (D.H d a) * star (D.H e c)) * u
  rw [← prod]
  field_simp

section Braid

variable (hF : ∀ a c y₁ y₂ : Fin n, star (D.H y₁ a) * D.H c y₂ * fourSum D a c y₁ y₂ =
    star (D.H y₁ y₂) * D.H a c * fourSum D y₁ y₂ a c)
  (hA : ∀ a b c d : Fin n, D.H a b * star (D.H d c) *
      ∑ x, D.H x c * star (D.H x a) * star (D.H x b) * star (D.H x d) =
    star (D.H d a) * D.H b c * ∑ x, D.H a x * star (D.H x d) * star (D.H x b) * star (D.H x c))

include hF hA in
/-- A summation identity for the multiplication against the four-cycle on the right. -/
theorem mult_right_entry (y e' e x₁ x₂ : Fin n) :
    ∑ p : Fin n × Fin n, multMatrix D y p *
      (∑ e₁, fourCycle D (p.1, e₁) (e, x₁) * fourCycle D (p.2, e') (e₁, x₂)) =
    ∑ y', fourCycle D (y, e') (e, y') * multMatrix D y' (x₁, x₂) := by
  have key := mult_right_num D hF hA y e' e x₁ x₂
  have hn : (n : ℂ) ≠ 0 := D.n_ne_zero
  have l : ∑ p : Fin n × Fin n, multMatrix D y p *
      (∑ e₁, fourCycle D (p.1, e₁) (e, x₁) * fourCycle D (p.2, e') (e₁, x₂)) =
      (∑ p₁, ∑ p₂, ∑ e₁, triT D y p₁ p₂ * (fourNum D p₁ e₁ e x₁ * fourNum D p₂ e' e₁ x₂)) /
        (n : ℂ) ^ 3 := by
    rw [Fintype.sum_prod_type, Finset.sum_div]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    simp only [multMatrix, fourCycle_eq_num]
    field_simp
  have r : ∑ y', fourCycle D (y, e') (e, y') * multMatrix D y' (x₁, x₂) =
      (∑ y', fourNum D y e' e y' * triT D y' x₁ x₂) / (n : ℂ) ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y' _ => ?_
    simp only [multMatrix, fourCycle_eq_num]
    field_simp
  rw [l, r, key]
  field_simp

include hF hA in
/-- The cabled four-cycle passes the triangle multiplication (second variable). -/
theorem mult_passageNatural :
    PassageNatural (braidAlphabet D) n (fun _ => fourCycle D)
      ((braidAlphabet D).read BraidGen.mult) := by
  refine (passageNatural_iff _ _ _ _).mpr ?_
  rintro y e' e ⟨x₁, x₂⟩
  exact mult_right_entry D hF hA y e' e x₁ x₂

include hF hA in
/-- A summation identity for the multiplication against the four-cycle on the left. -/
theorem mult_left_entry (z x' a b z₀ : Fin n) :
    ∑ x, fourCycle D (z, x') (x, z₀) * multMatrix D x (a, b) =
    ∑ p : Fin n × Fin n, multMatrix D x' p *
      (∑ y, fourCycle D (z, p.1) (a, y) * fourCycle D (y, p.2) (b, z₀)) := by
  have key := mult_left_num D hF hA z x' a b z₀
  have hn : (n : ℂ) ≠ 0 := D.n_ne_zero
  have l : ∑ x, fourCycle D (z, x') (x, z₀) * multMatrix D x (a, b) =
      (∑ x, fourNum D z x' x z₀ * triT D x a b) / (n : ℂ) ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [multMatrix, fourCycle_eq_num]
    field_simp
  have r : ∑ p : Fin n × Fin n, multMatrix D x' p *
      (∑ y, fourCycle D (z, p.1) (a, y) * fourCycle D (y, p.2) (b, z₀)) =
      (∑ p₁, ∑ p₂, ∑ y, triT D x' p₁ p₂ * (fourNum D z p₁ a y * fourNum D y p₂ b z₀)) /
        (n : ℂ) ^ 3 := by
    rw [Fintype.sum_prod_type, Finset.sum_div]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [multMatrix, fourCycle_eq_num]
    field_simp
  rw [l, r, ← key]
  field_simp

include hF hA in
/-- The four-cycle passes the triangle multiplication in the first variable. -/
theorem mult_naturalLeft :
    NaturalLeft (braidAlphabet D) (fun _ _ => fourCycle D) ((braidAlphabet D).read BraidGen.mult)
      (.letter ()) := by
  rintro z x' ⟨a, b⟩ z₀
  exact mult_left_entry D hF hA z x' a b z₀

include hF hA in
/-- **The braid relation**, second variable: the cabled four-cycle passes the four-cycle. -/
theorem four_passageNatural :
    PassageNatural (structuralAlphabet D) n (fun ℓ' => structuralCross D () ℓ')
      ((structuralAlphabet D).read StructuralGen.four) := by
  have gens : ∀ {X Y : Word Unit} (g : (braidAlphabet D).Gen X Y),
      PassageNatural (braidAlphabet D) n (fun _ => fourCycle D) ((braidAlphabet D).read g) := by
    intro X Y g
    cases g with
    | copy => exact copy_passageNatural D ()
    | unit => exact unit_passageNatural D ()
    | mult => exact mult_passageNatural D hF hA
  have h := (passageNatural_of_mem (F := braidAlphabet D) (m := n) (c := fun _ => fourCycle D)
    (fun _ => fourCycle_unitary D) gens ((braidAlphabet D).read_mem (fourDiagram D))).smul (n : ℂ)
  rw [← fourCycle_eq_read] at h
  exact h

include hF hA in
/-- **The braid relation**, first variable. -/
theorem four_naturalLeft :
    NaturalLeft (structuralAlphabet D) (structuralCross D)
      ((structuralAlphabet D).read StructuralGen.four) (.letter ()) := by
  have gens : ∀ {W W' : Word Unit} (g : (braidAlphabet D).Gen W W') (ℓ : Unit),
      NaturalLeft (braidAlphabet D) (fun _ _ => fourCycle D) ((braidAlphabet D).read g)
        (.letter ℓ) := by
    intro W W' g ℓ
    cases ℓ
    cases g with
    | copy => exact copy_naturalLeft D ()
    | unit => exact unit_naturalLeft D ()
    | mult => exact mult_naturalLeft D hF hA
  have h := (naturalLeft_of_mem (braidAlphabet D) (fun _ _ => fourCycle D)
    (fun _ _ => fourCycle_unitary D) gens ((braidAlphabet D).read_mem (fourDiagram D))
      (.letter ())).smul (braidAlphabet D) (fun _ _ => fourCycle D) (n : ℂ)
  rw [← fourCycle_eq_read] at h
  exact h

end Braid

section Diagonalized

variable (G : Matrix (Fin n) (Fin n) ℂ) (hG : Gᴴ * G = 1) (tri : TriangleLaw D.H G)

include hG tri in
/-- **The braid relation from a diagonalizing unitary** (Lemma 17.4), second variable. -/
theorem four_passageNatural_of_triangleLaw :
    PassageNatural (structuralAlphabet D) n (fun ℓ' => structuralCross D () ℓ')
      ((structuralAlphabet D).read StructuralGen.four) :=
  four_passageNatural D (fourSum_frobenius D G hG tri) (fourSum_assoc D G hG tri)

include hG tri in
/-- **The braid relation from a diagonalizing unitary** (Lemma 17.4), first variable. -/
theorem four_naturalLeft_of_triangleLaw :
    NaturalLeft (structuralAlphabet D) (structuralCross D)
      ((structuralAlphabet D).read StructuralGen.four) (.letter ()) :=
  four_naturalLeft D (fourSum_frobenius D G hG tri) (fourSum_assoc D G hG tri)

end Diagonalized

end SymPlGH.Evaluation.Ordinary
