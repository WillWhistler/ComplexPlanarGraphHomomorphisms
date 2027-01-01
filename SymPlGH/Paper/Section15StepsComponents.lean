module

public import SymPlGH.Paper.Section13StepsFamilyNumbering
public import SymPlGH.Algebra.Super.MinimalProjections
public import SymPlGH.Evaluation.Frames.SlotResolutionFrobenius

/-!
# Lemma 15.28(v): the components of the unit

The setting is an algebra of numberings `N` in coordinates (`NumAlg`, Section 13.7) whose product is
a dagger Frobenius product (`IsFrobenius`); the algebra of numberings of a family of label
wires is one (`famAlg_frobenius`).

* `numStar`, `leftMulM_numStar`: the adjoint of a left multiplication is a left multiplication,
  `L(a)^* = L(a^*)`; so `N` is an algebra with an involution and its centre is closed under it.
* `Summands`, `exists_summands`: the simple summands of `N`, given by their units: central
  projections with the sum `1` that span the centre (the minimal central projections).
* The two actions on `N ⊗ Y`, for a wire `Y` that the list wire passes (`ListPass`): the right action
  is `r(w) = P^{-1} (1 ⊗ ρ_w) P` (`ract_eq`); it is multiplicative and unital.
* `JoinedSummands`, `componentUnit`: two summands `α`, `β` are joined if for one of the given wires `X` the
  part of `N ⊗ X` on which the unit of `α` acts as the identity from the left and that of `β` from
  the right is not zero; a component of the unit is the sum of the units of the summands of one
  connected class.
* `components`: **the components are central projections of `N` with the sum `1`; they are the
  minimal projections among the central elements `z` with `l(z) = r(z)` on the given wires, and every
  such `z` is a scalar on each component.**
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.StepsNumberedAlgebra
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {K : Type} [Fintype K] [DecidableEq K] (A : NumAlg K)

/-! ### The involution of the algebra of numberings -/

/-- **The product is a dagger Frobenius product**: `μ^* μ = (μ ⊗ 1)(1 ⊗ μ^*)`. -/
def IsFrobenius : Prop :=
  A.mᴴ * A.m = multiplyFirstPair A.m * ((1 : Matrix K K ℂ) ⊗ₖ A.m)ᴴ

theorem isFrobenius_of_laws {η : Matrix K Unit ℂ} (laws : SpecialDaggerFrobeniusMatrix A.m η A.O) :
    IsFrobenius A :=
  laws.frobenius

/-- **The algebra of numberings of a family of label wires is a dagger Frobenius algebra.** -/
theorem famAlg_frobenius {σ : Type} [Fintype σ] [DecidableEq σ] {F : SymPlGH.Evaluation.Frames.CodeFamily σ}
    {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k) :
    IsFrobenius (SymPlGH.Paper.StepsFamilyNumbering.famAlg R) :=
  R.specialDaggerFrobenius.frobenius

/-- The Frobenius law in entries. -/
theorem numFrobenius_apply (frob : IsFrobenius A) (p q r s : K) :
    ∑ t, star (A.m t (p, q)) * A.m t (r, s) = ∑ j, A.m p (r, j) * star (A.m s (j, q)) := by
  have h := congrFun (congrFun frob (p, q)) (r, s)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, multiplyFirstPair, submatrix_apply, id,
    kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply] at h
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, apply_ite star, star_zero] at h
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero] at h
  exact h

/-- The form `ε(r, j) = u^* μ (e_r ⊗ e_j)`. -/
def numForm (r j : K) : ℂ := ∑ p, star (A.u p) * A.m p (r, j)

/-- `μ(e_r ⊗ e_s)` read through the form: `μ_q(r, s) = ∑_j ε(r, j) \bar μ_s(j, q)`. -/
theorem m_eq_numForm (frob : IsFrobenius A) (q r s : K) :
    A.m q (r, s) = ∑ j, numForm A r j * star (A.m s (j, q)) := by
  have e : ∑ p, star (A.u p) * ∑ t, star (A.m t (p, q)) * A.m t (r, s) =
      ∑ p, star (A.u p) * ∑ j, A.m p (r, j) * star (A.m s (j, q)) := by
    simp only [numFrobenius_apply A frob]
  have lhs : ∑ p, star (A.u p) * ∑ t, star (A.m t (p, q)) * A.m t (r, s) = A.m q (r, s) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ t, ∑ p, star (A.u p) * (star (A.m t (p, q)) * A.m t (r, s)) =
        star (A.O t q) * A.m t (r, s) := by
      intro t
      rw [← A.unit_left t q, star_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ => by rw [star_mul']; ring
    simp only [h1]
    have h2 : ∀ t, star (A.O t q) = A.O q t := by
      intro t
      have := congrFun (congrFun A.O_adj q) t
      rw [Matrix.conjTranspose_apply] at this
      exact this
    simp only [h2]
    exact A.out_apply q (r, s)
  rw [← lhs, e]
  simp only [numForm, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The involution** `a^*` of the algebra of numberings: `a^*_j = \overline{∑_r ε(r, j) a_r}`. -/
def numStar (a : K → ℂ) : K → ℂ := fun j => star (∑ r, numForm A r j * a r)

/-- `L(a^*)^* = L(a)`. -/
theorem leftMulM_numStar_adj (frob : IsFrobenius A) (a : K → ℂ) :
    (leftMulM A.m (numStar A a))ᴴ = leftMulM A.m a := by
  ext q s
  simp only [Matrix.conjTranspose_apply, leftMulM, Matrix.of_apply, numStar, star_sum, star_mul',
    star_star]
  simp only [m_eq_numForm A frob q, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The adjoint of a left multiplication is a left multiplication**: `L(a)^* = L(a^*)`. -/
theorem leftMulM_numStar (frob : IsFrobenius A) (a : K → ℂ) :
    (leftMulM A.m a)ᴴ = leftMulM A.m (numStar A a) := by
  rw [← leftMulM_numStar_adj A frob a, Matrix.conjTranspose_conjTranspose]

theorem numStar_inN (a : K → ℂ) : A.InNum (numStar A a) := by
  have key : ∀ r i, ∑ j, numForm A r j * A.O j i = numForm A r i := by
    intro r i
    simp only [numForm, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← A.right_apply p r i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∀ i j, A.O i j = star (A.O j i) := by
    intro i j
    have := congrFun (congrFun A.O_adj j) i
    rw [Matrix.conjTranspose_apply] at this
    rw [← this, star_star]
  funext i
  simp only [Matrix.mulVec, dotProduct, numStar]
  calc ∑ j, A.O i j * star (∑ r, numForm A r j * a r)
      = star (∑ j, A.O j i * ∑ r, numForm A r j * a r) := by
        rw [star_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [star_mul', h2 i j]
    _ = star (∑ r, (∑ j, numForm A r j * A.O j i) * a r) := by
        congr 1
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by simp only [key]

/-! ### Products, the unit and the centre -/

theorem numLmul_mul (x y : K → ℂ) :
    leftMulM A.m (A.mul x y) = leftMulM A.m x * leftMulM A.m y :=
  (StepsNumbering.leftMulM_mul_of_assoc _ A.assoc x y).symm

theorem mul_inN (x y : K → ℂ) : A.InNum (A.mul x y) := by
  funext k
  simp only [Matrix.mulVec, dotProduct, NumAlg.mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← A.out_apply k (a, b), Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem lmul_injective {x y : K → ℂ} (hx : A.InNum x) (hy : A.InNum y)
    (h : leftMulM A.m x = leftMulM A.m y) : x = y := by
  rw [← A.leftMulM_unit_vec hx, ← A.leftMulM_unit_vec hy, h]

theorem numLeftMulM_add (x y : K → ℂ) : leftMulM A.m (x + y) = leftMulM A.m x + leftMulM A.m y := by
  ext a b; simp [leftMulM, mul_add, Finset.sum_add_distrib]

theorem numLeftMulM_smul (c : ℂ) (x : K → ℂ) : leftMulM A.m (c • x) = c • leftMulM A.m x := by
  ext a b; simp [leftMulM, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem numLeftMulM_zero : leftMulM A.m (0 : K → ℂ) = 0 := by
  ext a b; simp [leftMulM]

theorem numLeftMulM_sum {ι : Type} (s : Finset ι) (f : ι → K → ℂ) :
    leftMulM A.m (∑ i ∈ s, f i) = ∑ i ∈ s, leftMulM A.m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [numLeftMulM_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, numLeftMulM_add, ih]

theorem numInN_add {x y : K → ℂ} (hx : A.InNum x) (hy : A.InNum y) : A.InNum (x + y) := by
  unfold NumAlg.InNum at *; rw [Matrix.mulVec_add, hx, hy]

theorem numInN_smul (c : ℂ) {x : K → ℂ} (hx : A.InNum x) : A.InNum (c • x) := by
  unfold NumAlg.InNum at *; rw [Matrix.mulVec_smul, hx]

theorem numInN_zero : A.InNum (0 : K → ℂ) := by
  unfold NumAlg.InNum; rw [Matrix.mulVec_zero]

theorem numInN_sum {ι : Type} (s : Finset ι) {f : ι → K → ℂ} (h : ∀ i ∈ s, A.InNum (f i)) :
    A.InNum (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using numInN_zero A
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact numInN_add A (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **The unit of `N`**, `1_N = O u`. -/
def numOne : K → ℂ := A.O *ᵥ A.u

theorem numOne_inN : A.InNum (numOne A) := by
  unfold NumAlg.InNum numOne; rw [Matrix.mulVec_mulVec, A.O_idem]

theorem leftMulM_u : leftMulM A.m A.u = A.O := by
  ext k b; simp only [leftMulM, Matrix.of_apply]; exact A.unit_left k b

theorem leftMulM_numOne : leftMulM A.m (numOne A) = A.O := by
  rw [← leftMulM_u A]
  ext k b
  simp only [leftMulM, Matrix.of_apply, numOne, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← A.left_apply k a b, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem mul_eq_mulVec (x y : K → ℂ) : A.mul x y = leftMulM A.m x *ᵥ y := by
  funext k
  simp only [NumAlg.mul, Matrix.mulVec, dotProduct, leftMulM, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem mul_numOne {x : K → ℂ} (hx : A.InNum x) : A.mul x (numOne A) = x := by
  rw [mul_eq_mulVec, numOne, Matrix.mulVec_mulVec, A.leftMulM_O, A.leftMulM_unit_vec hx]

theorem numOne_mul {x : K → ℂ} (hx : A.InNum x) : A.mul (numOne A) x = x := by
  rw [mul_eq_mulVec, leftMulM_numOne, hx]

theorem numStar_numStar (frob : IsFrobenius A) {a : K → ℂ} (ha : A.InNum a) : numStar A (numStar A a) = a :=
  lmul_injective A (numStar_inN A _) ha (by
    rw [← leftMulM_numStar A frob, ← leftMulM_numStar A frob, Matrix.conjTranspose_conjTranspose])

/-- A central element: its left multiplication commutes with every left multiplication. -/
theorem central_iff_lmul {z : K → ℂ} (hz : A.InNum z) :
    A.IsCentralNum z ↔ ∀ w, A.InNum w → leftMulM A.m z * leftMulM A.m w = leftMulM A.m w * leftMulM A.m z := by
  constructor
  · intro h w hw; rw [← numLmul_mul, ← numLmul_mul, h.2 w hw]
  · intro h
    exact ⟨hz, fun w hw => lmul_injective A (mul_inN A _ _) (mul_inN A _ _) (by
      rw [numLmul_mul, numLmul_mul, h w hw])⟩

/-- **The centre is closed under the involution.** -/
theorem central_numStar (frob : IsFrobenius A) {z : K → ℂ} (hz : A.IsCentralNum z) :
    A.IsCentralNum (numStar A z) := by
  rw [central_iff_lmul A (numStar_inN A z)]
  intro w hw
  have c := (central_iff_lmul A hz.1).1 hz (numStar A w) (numStar_inN A w)
  have c' := congrArg Matrix.conjTranspose c
  simp only [Matrix.conjTranspose_mul, leftMulM_numStar A frob, numStar_numStar A frob hw] at c'
  exact c'.symm

theorem central_add {x y : K → ℂ} (hx : A.IsCentralNum x) (hy : A.IsCentralNum y) :
    A.IsCentralNum (x + y) := by
  rw [central_iff_lmul A (numInN_add A hx.1 hy.1)]
  intro w hw
  rw [numLeftMulM_add, Matrix.add_mul, Matrix.mul_add, (central_iff_lmul A hx.1).1 hx w hw,
    (central_iff_lmul A hy.1).1 hy w hw]

theorem central_smul (c : ℂ) {x : K → ℂ} (hx : A.IsCentralNum x) : A.IsCentralNum (c • x) := by
  rw [central_iff_lmul A (numInN_smul A c hx.1)]
  intro w hw
  rw [numLeftMulM_smul, Matrix.smul_mul, Matrix.mul_smul, (central_iff_lmul A hx.1).1 hx w hw]

theorem central_zero : A.IsCentralNum (0 : K → ℂ) := by
  rw [central_iff_lmul A (numInN_zero A)]
  intro w _; rw [numLeftMulM_zero, Matrix.zero_mul, Matrix.mul_zero]

theorem central_sum {ι : Type} (s : Finset ι) {f : ι → K → ℂ} (h : ∀ i ∈ s, A.IsCentralNum (f i)) :
    A.IsCentralNum (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using central_zero A
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact central_add A (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem central_mul {x y : K → ℂ} (hx : A.IsCentralNum x) (hy : A.IsCentralNum y) :
    A.IsCentralNum (A.mul x y) := by
  rw [central_iff_lmul A (mul_inN A x y)]
  intro w hw
  rw [numLmul_mul, Matrix.mul_assoc, (central_iff_lmul A hy.1).1 hy w hw, ← Matrix.mul_assoc,
    (central_iff_lmul A hx.1).1 hx w hw, Matrix.mul_assoc]

theorem central_numOne : A.IsCentralNum (numOne A) := by
  rw [central_iff_lmul A (numOne_inN A)]
  intro w _; rw [leftMulM_numOne, A.O_leftMulM, A.leftMulM_O]

/-! ### The simple summands -/

/-- **The centre of `N`** in its left regular representation, completed by the multiples of `1 - O`
to a star algebra of matrices: `{L(z) + c (1 - O)}` for central `z`. -/
def centreMat (frob : IsFrobenius A) : StarSubalgebra ℂ (Matrix K K ℂ) where
  carrier := {M | ∃ z : K → ℂ, ∃ c : ℂ, A.IsCentralNum z ∧ M = leftMulM A.m z + c • (1 - A.O)}
  mul_mem' := by
    rintro _ _ ⟨z, c, hz, rfl⟩ ⟨z', c', hz', rfl⟩
    refine ⟨A.mul z z', c * c', central_mul A hz hz', ?_⟩
    have h1 : leftMulM A.m z * (1 - A.O) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, A.leftMulM_O, sub_self]
    have h2 : (1 - A.O) * leftMulM A.m z' = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, A.O_leftMulM, sub_self]
    have h3 : (1 - A.O) * (1 - A.O) = 1 - A.O := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, A.O_idem]
      abel
    rw [numLmul_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, h1, Matrix.smul_mul, h2,
      Matrix.smul_mul, Matrix.mul_smul, h3, smul_zero, smul_zero, smul_smul]
    abel
  one_mem' := ⟨numOne A, 1, central_numOne A, by rw [leftMulM_numOne, one_smul]; abel⟩
  add_mem' := by
    rintro _ _ ⟨z, c, hz, rfl⟩ ⟨z', c', hz', rfl⟩
    refine ⟨z + z', c + c', central_add A hz hz', ?_⟩
    rw [numLeftMulM_add, add_smul]; abel
  zero_mem' := ⟨0, 0, central_zero A, by rw [numLeftMulM_zero, zero_smul, add_zero]⟩
  algebraMap_mem' c := ⟨c • numOne A, c, central_smul A c (central_numOne A), by
    rw [numLeftMulM_smul, leftMulM_numOne, Algebra.algebraMap_eq_smul_one, ← smul_add]; abel_nf⟩
  star_mem' := by
    rintro _ ⟨z, c, hz, rfl⟩
    refine ⟨numStar A z, star c, central_numStar A frob hz, ?_⟩
    rw [star_eq_conjTranspose, Matrix.conjTranspose_add, leftMulM_numStar A frob, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_one, A.O_adj]

theorem centreMat_comm (frob : IsFrobenius A) :
    ∀ x ∈ centreMat A frob, ∀ y ∈ centreMat A frob, x * y = y * x := by
  rintro _ ⟨z, c, hz, rfl⟩ _ ⟨z', c', hz', rfl⟩
  have h1 : ∀ x : K → ℂ, leftMulM A.m x * (1 - A.O) = 0 := fun x => by
    rw [Matrix.mul_sub, Matrix.mul_one, A.leftMulM_O, sub_self]
  have h2 : ∀ x : K → ℂ, (1 - A.O) * leftMulM A.m x = 0 := fun x => by
    rw [Matrix.sub_mul, Matrix.one_mul, A.O_leftMulM, sub_self]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, h1, h2, smul_zero,
    (central_iff_lmul A hz.1).1 hz z' hz'.1, zero_add, add_zero, smul_smul, mul_comm c c']

/-- **The simple summands of `N`**, given by their units: central elements, equal to their squares and
orthogonal to each other, nonzero, whose left multiplications are self-adjoint, with the sum `1_N`,
which span the centre. -/
structure Summands where
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  q : ι → K → ℂ
  central : ∀ l, A.IsCentralNum (q l)
  orth : ∀ l l', A.mul (q l) (q l') = if l = l' then q l else 0
  ne : ∀ l, q l ≠ 0
  herm : ∀ l, (leftMulM A.m (q l))ᴴ = leftMulM A.m (q l)
  sum : ∑ l, q l = numOne A
  span : ∀ z, A.IsCentralNum z → ∃ c : ι → ℂ, z = ∑ l, c l • q l

attribute [instance] Summands.fin Summands.dec

/-- **The simple summands exist.** -/
theorem exists_summands (frob : IsFrobenius A) : Nonempty (Summands A) := by
  classical
  obtain ⟨k, P, Pmem, Pherm, Pmul, Pne, Psum, Pspan⟩ :=
    SymPlGH.Algebra.Super.exists_minimalProjections (centreMat A frob) (centreMat_comm A frob)
  choose z c hz hP using Pmem
  have h1 : ∀ x : K → ℂ, leftMulM A.m x * (1 - A.O) = 0 := fun x => by
    rw [Matrix.mul_sub, Matrix.mul_one, A.leftMulM_O, sub_self]
  have h2 : ∀ x : K → ℂ, (1 - A.O) * leftMulM A.m x = 0 := fun x => by
    rw [Matrix.sub_mul, Matrix.one_mul, A.O_leftMulM, sub_self]
  have h3 : (1 - A.O) * (1 - A.O) = 1 - A.O := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, A.O_idem]
    abel
  have hO3 : A.O * (1 - A.O) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, A.O_idem, sub_self]
  -- `P l O = L(z l)`
  have PO : ∀ l, P l * A.O = leftMulM A.m (z l) := by
    intro l
    rw [hP l, Matrix.add_mul, A.leftMulM_O, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, A.O_idem, sub_self,
      smul_zero, add_zero]
  obtain ⟨d, hd⟩ := Pspan (1 - A.O) ⟨0, 1, central_zero A, by rw [numLeftMulM_zero, one_smul, zero_add]⟩
  -- `P l (1 - O) = d l • P l`
  have Pd : ∀ l, P l * (1 - A.O) = d l • P l := by
    intro l
    rw [hd, Matrix.mul_sum]
    simp only [Matrix.mul_smul, Pmul]
    rw [Finset.sum_eq_single l]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  have Pc : ∀ l, P l * (1 - A.O) = c l • (1 - A.O) := by
    intro l
    rw [hP l, Matrix.add_mul, h1, zero_add, Matrix.smul_mul, h3]
  have Pcomm : ∀ l, (1 - A.O) * P l = c l • (1 - A.O) := by
    intro l
    rw [hP l, Matrix.mul_add, h2, zero_add, Matrix.mul_smul, h3]
  have didem : ∀ l, d l * d l = d l := by
    intro l
    have e1 : d l • P l = c l • (1 - A.O) := by rw [← Pd, Pc]
    have e2 : d l • P l = (c l * d l) • P l := by
      have a1 : P l * (1 - A.O) * P l = d l • P l := by rw [Pd, Matrix.smul_mul, Pmul, ite_eq_left rfl]
      have a2 : P l * ((1 - A.O) * P l) = (c l * d l) • P l := by
        rw [Pcomm, Matrix.mul_smul, Pd, smul_smul]
      rw [← a1, Matrix.mul_assoc, a2]
    have e3 : (d l * d l) • P l = d l • P l := by
      calc (d l * d l) • P l = (d l • P l) * (d l • P l) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, Pmul, ite_eq_left rfl, smul_smul]
        _ = (c l • (1 - A.O)) * (c l • (1 - A.O)) := by rw [e1]
        _ = c l • (c l • (1 - A.O)) := by rw [Matrix.smul_mul, Matrix.mul_smul, h3]
        _ = c l • (d l • P l) := by rw [e1]
        _ = (c l * d l) • P l := by rw [smul_smul]
        _ = d l • P l := e2.symm
    by_contra hne
    apply Pne l
    have : (d l * d l - d l) • P l = 0 := by rw [sub_smul, e3, sub_self]
    exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
  -- the good indices
  let G := {l : Fin k // d l = 0}
  have PG : ∀ l : G, leftMulM A.m (z l.1) = P l.1 := by
    intro l
    rw [← PO]
    have h0 : P l.1 * (1 - A.O) = 0 := by rw [Pd, l.2, zero_smul]
    rw [Matrix.mul_sub, Matrix.mul_one] at h0
    exact (sub_eq_zero.mp h0).symm
  have PB : ∀ l, d l ≠ 0 → leftMulM A.m (z l) = 0 := by
    intro l hl
    have d1 : d l = 1 := by
      have := didem l
      have : d l * (d l - 1) = 0 := by rw [mul_sub, this, mul_one, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hl)
    have h0 : P l * (1 - A.O) = P l := by rw [Pd, d1, one_smul]
    rw [← PO, ← h0, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, A.O_idem, sub_self, Matrix.mul_zero]
  refine ⟨⟨G, fun l => z l.1, fun l => hz l.1, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro l l'
    refine lmul_injective A (mul_inN A _ _) ?_ ?_
    · split_ifs
      · exact (hz l.1).1
      · exact numInN_zero A
    · rw [numLmul_mul, PG, PG, Pmul]
      by_cases h : l = l'
      · subst h; simp [PG]
      · have : l.1 ≠ l'.1 := fun e => h (Subtype.ext e)
        simp [h, this, numLeftMulM_zero]
  · intro l h0
    apply Pne l.1
    rw [← PG, h0, numLeftMulM_zero]
  · intro l; rw [PG]; exact Pherm l.1
  · refine lmul_injective A (numInN_sum A _ fun l _ => (hz l.1).1) (numOne_inN A) ?_
    rw [numLeftMulM_sum, leftMulM_numOne]
    have e : A.O = ∑ l, P l * A.O := by rw [← Finset.sum_mul, Psum, Matrix.one_mul]
    rw [e]
    simp only [PO]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l : Fin k => d l = 0) (fun l => leftMulM A.m (z l))]
    have hz0 : ∑ i : {x // ¬ d x = 0}, leftMulM A.m (z i.1) = 0 := Finset.sum_eq_zero fun l _ => PB l.1 l.2
    rw [hz0, add_zero]
  · intro w hw
    obtain ⟨e, he⟩ := Pspan (leftMulM A.m w) ⟨w, 0, hw, by rw [zero_smul, add_zero]⟩
    refine ⟨fun l => e l.1, lmul_injective A hw.1 (numInN_sum A _ fun l _ => numInN_smul A _ (hz l.1).1) ?_⟩
    have e2 : leftMulM A.m w = ∑ l, e l • (P l * A.O) := by
      rw [← A.leftMulM_O w, he, Finset.sum_mul]
      simp only [Matrix.smul_mul]
    rw [e2, numLeftMulM_sum]
    simp only [PO, numLeftMulM_smul]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l : Fin k => d l = 0) (fun l => e l • leftMulM A.m (z l))]
    have hz0 : ∑ i : {x // ¬ d x = 0}, e i.1 • leftMulM A.m (z i.1) = 0 :=
      Finset.sum_eq_zero fun l _ => by rw [PB l.1 l.2, smul_zero]
    rw [hz0, add_zero]

end SymPlGH.Paper.Section15Steps
