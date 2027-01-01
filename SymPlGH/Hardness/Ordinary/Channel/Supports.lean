module

public import SymPlGH.Problem.OppositeDiamond
public import SymPlGH.Core.Matrix.MatrixStochasticClassAverage

/-!
# Kernels of twin pullbacks and twins of positive semidefinite matrices

Matrix facts used in Theorem 33.4, Lemma 33.5 and Section 32:

* `mulVec_eq_zero_iff_classAverage` (T67(b), "its twin quotient is
  nonsingular, so its kernel is that of `P_{D(F_i)}`"): if `S = Q(part, part)`
  with `Q` invertible, the kernel of `S` on complex vectors is that of the
  class average of the fibres of `part`;
* `diamond_eq_zero_iff_of_kernel`: two positive semidefinite matrices with the
  same kernel have diamonds with the same zero pattern;
* `rows_eq_of_entry_eq_diag`: in a positive semidefinite matrix with constant
  diagonal `c`, an entry equal to `c` makes its two rows equal;
* `part_eq_of_rows_eq`: rows of an invertible twin pullback are equal only
  inside a fibre.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Channel

open Matrix SymPlGH.TwoSorted SymPlGH.Core
open scoped BigOperators Matrix Classical ComplexOrder

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The fibre sums `σ(k) = ∑_{part b = k} z b`. -/
def fibreSum (part : ι → κ) (z : ι → ℂ) (k : κ) : ℂ :=
  ∑ b, if part b = k then z b else 0

/-- A pulled-back matrix acts on a vector through its fibre sums. -/
theorem pullback_mulVec (Q : Matrix κ κ ℝ) (part : ι → κ) (z : ι → ℂ) (a : ι) :
    ((Q.submatrix part part).map Complex.ofRealHom *ᵥ z) a =
      ((Q.map Complex.ofRealHom) *ᵥ fibreSum part z) (part a) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply, fibreSum,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single (part b)]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · simp

/-- The class average of the kernel of a map, applied to a vector, is the fibre sum of the vector
    divided by the class size. -/
theorem classAverage_mulVec (part : ι → κ) (z : ι → ℂ) (a : ι) :
    ((matrixClassAverage (Setoid.ker part)).map Complex.ofRealHom *ᵥ z) a =
      (((matrixAverageClass (Setoid.ker part) a).card : ℝ)⁻¹ : ℂ) * fibreSum part z (part a) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, matrixClassAverage, fibreSum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hr : (Setoid.ker part).r a b ↔ part a = part b := Iff.rfl
  by_cases h : part a = part b
  · rw [ite_eq_left (hr.mpr h), ite_eq_left h.symm]; simp
  · rw [ite_eq_right (mt hr.mp h), ite_eq_right (fun h' => h h'.symm)]; simp

/-- **The kernel of an invertible twin pullback** is that of the fibre average. -/
theorem mulVec_eq_zero_iff_classAverage (Q : Matrix κ κ ℝ) (hQ : IsUnit Q) (part : ι → κ)
    (onto : Function.Surjective part) (z : ι → ℂ) :
    (Q.submatrix part part).map Complex.ofRealHom *ᵥ z = 0 ↔
      (matrixClassAverage (Setoid.ker part)).map Complex.ofRealHom *ᵥ z = 0 := by
  have hQc : IsUnit (Q.map Complex.ofRealHom) := by
    have := hQ.map (Complex.ofRealHom.mapMatrix)
    simpa using this
  obtain ⟨u, hu⟩ := hQc
  have inj : ∀ σ : κ → ℂ, Q.map Complex.ofRealHom *ᵥ σ = 0 → σ = 0 := by
    intro σ h
    have := congrArg (fun v => (↑u⁻¹ : Matrix κ κ ℂ) *ᵥ v) h
    simp only [Matrix.mulVec_zero, ← hu, Matrix.mulVec_mulVec, Units.inv_mul,
      Matrix.one_mulVec] at this
    exact this
  have zeroSum : (Q.submatrix part part).map Complex.ofRealHom *ᵥ z = 0 ↔ fibreSum part z = 0 := by
    constructor
    · intro h
      apply inj
      funext k
      obtain ⟨a, rfl⟩ := onto k
      rw [← pullback_mulVec, h]; rfl
    · intro h
      funext a
      rw [pullback_mulVec, h, Matrix.mulVec_zero]; rfl
  rw [zeroSum]
  constructor
  · intro h
    funext a
    rw [classAverage_mulVec, h]; simp
  · intro h
    funext k
    obtain ⟨a, rfl⟩ := onto k
    have := congrFun h a
    rw [classAverage_mulVec] at this
    have card : (((matrixAverageClass (Setoid.ker part) a).card : ℝ)⁻¹ : ℂ) ≠ 0 := by
      have pos : 0 < (matrixAverageClass (Setoid.ker part) a).card :=
        Finset.card_pos.mpr ⟨a, (mem_matrixAverageClass _).mpr rfl⟩
      exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr pos.ne'))
    exact (mul_eq_zero.mp this).resolve_left card

/-- **An entry equal to the constant diagonal makes two rows equal** in a
positive semidefinite matrix. -/
theorem rows_eq_of_entry_eq_diag {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {c : ℝ}
    (hd : ∀ a, S a a = c) {a b : ι} (h : S a b = c) : S a = S b := by
  have sym : ∀ x y, S x y = S y x := fun x y => by
    have := hS.isHermitian.apply y x; simpa using this
  set v : ι → ℝ := Pi.single a 1 - Pi.single b 1
  have q : star v ⬝ᵥ (S *ᵥ v) = 0 := by
    by_cases hab : a = b
    · simp [v, hab]
    · simp only [v, star_trivial, Matrix.mulVec_sub, Matrix.mulVec_single, sub_dotProduct,
        dotProduct_sub]
      simp [dotProduct, Pi.single_apply, Finset.sum_ite_eq, Finset.sum_ite_eq', hd, h, sym b a]
  have k := (hS.dotProduct_mulVec_zero_iff).mp q
  funext x
  have := congrFun k x
  simp only [v, Matrix.mulVec_sub, Matrix.mulVec_single, Pi.sub_apply,
    Pi.zero_apply, sub_eq_zero] at this
  rw [sym a x, sym b x]
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

/-- Rows of an invertible twin pullback are equal only inside a fibre. -/
theorem part_eq_of_rows_eq (Q : Matrix κ κ ℝ) (hQ : IsUnit Q) (part : ι → κ)
    (onto : Function.Surjective part) {a b : ι}
    (h : Q.submatrix part part a = Q.submatrix part part b) : part a = part b := by
  have rows : Q (part a) = Q (part b) := funext fun k => by
    obtain ⟨y, rfl⟩ := onto k
    exact congrFun h y
  have indep := Matrix.linearIndependent_rows_of_isUnit hQ
  exact indep.injective rows

end SymPlGH.Hardness.Ordinary.Channel
