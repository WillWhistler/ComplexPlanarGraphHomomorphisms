module

public import SymPlGH.Paper.Section15StepsLiftsPad
public import SymPlGH.Paper.Section15StepsListFrobenius

/-!
# Section 15.11: the product over the list algebra

The list algebra `𝒩 = F.Tup sort`, with product `m` and unit `𝟙`, is special (`m m^* = 1`) and
satisfies the Frobenius law. Hence `m^*(1) = ∑ yᵢ ⊗ y'ᵢ` is a separability idempotent: its product is
`𝟙` and it is central, `x m^*(1) = m^*(1) x`. For a right action `r` and a left action `l` of `𝒩`
(linear, unital and multiplicative) the projection `balanceWith r l = ∑ r(yᵢ) ⊗ l(y'ᵢ)` onto the
product over `𝒩` therefore balances the two actions and is idempotent.

* `frameMul_frobenius`: the Frobenius law of the list algebra, in coordinates, for every list.
* `coUnit_sum_fst`, `coUnit_sum_snd`, `coUnit_prod`: the counit laws and the special law for
  `m^*(1)`.
* `coUnit_central_left`, `coUnit_central_right`: `m^*(1)` is central.
* `IsRightActionOf`, `IsLeftActionOf`: linear unital multiplicative right and left actions.
* `balanceWith_balance`: `B (r(η) ⊗ 1) = B (1 ⊗ l(η))`.
* `balanceWith_idem`: `B B = B`.
* `balanceWith_commute_left`, `balanceWith_commute_right`: `B` commutes with every map that commutes
  with the right action on the first factor, or with the left action on the second.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Frobenius

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- The product of the list algebra on one number is the copying product. -/
theorem frameMul_one_number (sort : Fin 1 → σ) (z x y : F.Tup sort) :
    F.frameMul sort z (x, y) = if x = z ∧ z = y then 1 else 0 := by
  have e1 : ∀ a b : F.Tup sort, a = b ↔ a 0 = b 0 := fun a b =>
    ⟨fun h => h ▸ rfl, fun h => funext fun i => by rw [Fin.fin_one_eq_zero i]; exact h⟩
  have hc : ∀ (a c : F.Tup (fun i : Fin 0 => sort i.succ)), F.headCross sort a c = 1 := by
    intro a c; simp [CodeFamily.headCross, Evaluation.Odd.Opened.cableBlocks]
  rw [CodeFamily.frameMul_succ]
  simp only [hc, CodeFamily.frameMul_zero, mul_one, e1 x z, e1 z y]
  have hu : Unique (F.Tup (fun i : Fin 0 => sort i.succ)) := Pi.uniqueOfIsEmpty _
  rw [Fintype.sum_unique]
  by_cases h1 : x 0 = z 0 <;> by_cases h2 : z 0 = y 0 <;> simp [h1, h2, Matrix.one_apply]

/-- **The Frobenius law of the list algebra**, in coordinates, for every list:
`∑_b m(x′, (x, b)) conj m(y, (b, y′)) = ∑_c conj m(c, (x′, y′)) m(c, (x, y))`. -/
theorem frameMul_frobenius : ∀ {N : ℕ} (sort : Fin N → σ) (x' y' x y : F.Tup sort),
    ∑ b, F.frameMul sort x' (x, b) * star (F.frameMul sort y (b, y')) =
      ∑ c, star (F.frameMul sort c (x', y')) * F.frameMul sort c (x, y)
  | 0, sort, x', y', x, y => by
    simp [CodeFamily.frameMul_zero]
  | 1, sort, x', y', x, y => by
    simp only [frameMul_one_number, ite_and, apply_ite star, star_one, star_zero, mul_ite, ite_mul, mul_one,
      one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero]
    split_ifs <;> simp_all
  | n + 2, sort, x', y', x, y => list_frobenius_apply F sort x' y' x y

end Frobenius

section CoUnit

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool)

local notation "G" => F.Tup sort

theorem coUnit_apply (p : G × G) :
    coUnit (F.frameMul sort) (F.frameUnit sort) p = ∑ z, star (F.frameMul sort z p) := by
  simp [coUnit, CodeFamily.frameUnit]

/-- The counit law in the second factor: `∑_b c(a, b) = 1`. -/
theorem coUnit_sum_snd (a : G) : ∑ b, coUnit (F.frameMul sort) (F.frameUnit sort) (a, b) = 1 := by
  simp only [coUnit_apply]
  rw [Finset.sum_comm]
  simp only [← star_sum, F.frame_mul_unit sort]
  simp

/-- The counit law in the first factor: `∑_a c(a, b) = 1`. -/
theorem coUnit_sum_fst (b : G) : ∑ a, coUnit (F.frameMul sort) (F.frameUnit sort) (a, b) = 1 := by
  simp only [coUnit_apply]
  rw [Finset.sum_comm]
  simp only [← star_sum, F.frame_unit_mul sort]
  simp

/-- **The special law**: the product of `m^*(1)` is the unit, `∑_p c(p) m(a, p) = 1`. -/
theorem coUnit_prod (a : G) :
    ∑ p : G × G, coUnit (F.frameMul sort) (F.frameUnit sort) p * F.frameMul sort a p = 1 := by
  simp only [coUnit_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have := fun z => F.frame_special sort a z
  simp only [Fintype.sum_prod_type]
  calc ∑ z, ∑ x, ∑ y, star (F.frameMul sort z (x, y)) * F.frameMul sort a (x, y)
      = ∑ z, (if a = z then (1 : ℂ) else 0) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← this z]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = 1 := by simp

/-- **`m^*(1)` is central**, first half: `∑_b c(b, y) m(a, (g, b)) = conj m(g, (a, y))`. -/
theorem coUnit_central_left (a y g : G) :
    ∑ b, coUnit (F.frameMul sort) (F.frameUnit sort) (b, y) * F.frameMul sort a (g, b) =
      star (F.frameMul sort g (a, y)) := by
  simp only [coUnit_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have key : ∀ z, ∑ b, star (F.frameMul sort z (b, y)) * F.frameMul sort a (g, b) =
      ∑ c, star (F.frameMul sort c (a, y)) * F.frameMul sort c (g, z) := by
    intro z
    rw [← frameMul_frobenius F sort a y g z]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [key]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, F.frame_mul_unit sort]
  simp

/-- **`m^*(1)` is central**, second half: `∑_b c(a, b) m(y, (b, g)) = conj m(g, (a, y))`. -/
theorem coUnit_central_right (a y g : G) :
    ∑ b, coUnit (F.frameMul sort) (F.frameUnit sort) (a, b) * F.frameMul sort y (b, g) =
      star (F.frameMul sort g (a, y)) := by
  simp only [coUnit_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have key : ∀ z, ∑ b, star (F.frameMul sort z (a, b)) * F.frameMul sort y (b, g) =
      ∑ c, star (F.frameMul sort c (a, y)) * F.frameMul sort c (z, g) := by
    intro z
    have h' := congrArg star (frameMul_frobenius F sort z g a y)
    simp only [star_sum, star_mul', star_star] at h'
    rw [h']
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [key]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, F.frame_unit_mul sort]
  simp

end CoUnit

section Actions

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool)

/-- **A right action of the list algebra** on a wire `X`: linear, unital, and multiplicative in the
opposite order. -/
structure IsRightActionOf {X : Type} [Fintype X] [DecidableEq X] (rX : (F.Tup sort → ℂ) → Matrix X X ℂ) :
    Prop where
  expand : ∀ η, rX η = ∑ a, η a • rX (Pi.single a 1)
  mul : ∀ η η', rX (F.frameProd sort η η') = rX η' * rX η
  unit : rX (F.frameUnit sort) = 1

/-- **A left action of the list algebra** on a wire `X`: linear, unital and multiplicative. -/
structure IsLeftActionOf {X : Type} [Fintype X] [DecidableEq X] (lX : (F.Tup sort → ℂ) → Matrix X X ℂ) :
    Prop where
  expand : ∀ η, lX η = ∑ a, η a • lX (Pi.single a 1)
  mul : ∀ η η', lX (F.frameProd sort η η') = lX η * lX η'
  unit : lX (F.frameUnit sort) = 1

variable {sort}

theorem listVec_expand (η : F.Tup sort → ℂ) : η = ∑ a, η a • (Pi.single a 1 : F.Tup sort → ℂ) := by
  funext z
  simp [Finset.sum_apply, Pi.single_apply]

/-- An additive and homogeneous map on the list algebra is the sum of its values on the points. -/
theorem listMap_expand {X : Type} [Fintype X] [DecidableEq X] (f : (F.Tup sort → ℂ) → Matrix X X ℂ)
    (hadd : ∀ η η', f (η + η') = f η + f η') (hsmul : ∀ (c : ℂ) η, f (c • η) = c • f η) (η : F.Tup sort → ℂ) :
    f η = ∑ a, η a • f (Pi.single a 1) := by
  have h0 : f 0 = 0 := by simpa using hsmul 0 0
  let φ : (F.Tup sort → ℂ) →+ Matrix X X ℂ := ⟨⟨f, h0⟩, hadd⟩
  conv_lhs => rw [listVec_expand η]
  change φ _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => hsmul _ _

theorem BimoduleWire.isLeftActionOf {X : Type} [Fintype X] [DecidableEq X]
    (B : BimoduleWire (F.frameMul sort) (F.frameUnit sort) X) : IsLeftActionOf sort B.l :=
  ⟨listMap_expand B.l B.l_add B.l_smul, B.l_mul, B.l_unit⟩

theorem BimoduleWire.isRightActionOf {X : Type} [Fintype X] [DecidableEq X]
    (B : BimoduleWire (F.frameMul sort) (F.frameUnit sort) X) : IsRightActionOf sort B.r :=
  ⟨listMap_expand B.r B.r_add B.r_smul, B.r_mul, B.r_unit⟩

theorem isLeftActionOf_adjLeft {Y : Type} [Fintype Y] [DecidableEq Y] :
    IsLeftActionOf sort (adjLeft (Y := Y) F sort) := by
  refine ⟨listMap_expand _ ?_ ?_, adjLeft_mul F sort, adjLeft_unit F sort⟩
  · intro η η'
    ext p q
    simp only [adjLeft, listLeft, Evaluation.Odd.Structure.leftMulM, Matrix.kroneckerMap_apply,
      Matrix.of_apply, Matrix.add_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_mul]
  · intro c η
    ext p q
    simp only [adjLeft, listLeft, Evaluation.Odd.Structure.leftMulM, Matrix.kroneckerMap_apply,
      Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem isRightActionOf_adjRight {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) :
    IsRightActionOf sort (adjRight F sort P) := by
  refine ⟨listMap_expand _ ?_ ?_, adjRight_mul sort P, adjRight_unit sort P⟩
  · intro η η'
    ext p q
    simp only [adjRight, Evaluation.Odd.Structure.rightActM, Matrix.of_apply, Matrix.add_apply,
      Pi.add_apply, mul_add, Finset.sum_add_distrib]
  · intro c η
    ext p q
    simp only [adjRight, Evaluation.Odd.Structure.rightActM, Matrix.of_apply, Matrix.smul_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem isRightActionOf_listRight : IsRightActionOf sort (listRight F sort) := by
  refine ⟨listMap_expand _ ?_ ?_, listRight_mul F sort, listRight_unit F sort⟩
  · intro η η'
    ext p q
    simp only [listRight, Evaluation.Odd.Structure.rightMulM, Matrix.of_apply, Matrix.add_apply,
      Pi.add_apply, mul_add, Finset.sum_add_distrib]
  · intro c η
    ext p q
    simp only [listRight, Evaluation.Odd.Structure.rightMulM, Matrix.of_apply, Matrix.smul_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- The product of two points of the list algebra. -/
theorem frameProd_single (g h : F.Tup sort) :
    F.frameProd sort (Pi.single g 1) (Pi.single h 1) = fun z => F.frameMul sort z (g, h) := by
  funext z
  simp [CodeFamily.frameProd, Pi.single_apply]

end Actions

section Balance

variable {F : CodeFamily Bool} {N : ℕ} {sort : Fin N → Bool}
  {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']

theorem sum_smul_kronecker_left {ι A B C D : Type} [Fintype ι] (x : ι → ℂ) (M : ι → Matrix A B ℂ)
    (M' : Matrix C D ℂ) : (∑ i, x i • M i) ⊗ₖ M' = ∑ i, x i • (M i ⊗ₖ M') := by
  ext p q
  simp [Matrix.sum_apply, Finset.sum_mul, mul_assoc]

theorem sum_smul_kronecker_right {ι A B C D : Type} [Fintype ι] (x : ι → ℂ) (M : Matrix A B ℂ)
    (M' : ι → Matrix C D ℂ) : M ⊗ₖ (∑ i, x i • M' i) = ∑ i, x i • (M ⊗ₖ M' i) := by
  ext p q
  simp [Matrix.sum_apply, Finset.mul_sum, mul_left_comm]

/-- **The product over `𝒩` balances the two actions**: `B (r(η) ⊗ 1) = B (1 ⊗ l(η))`. -/
theorem balanceWith_balance {rX : (F.Tup sort → ℂ) → Matrix X X ℂ} {lX' : (F.Tup sort → ℂ) → Matrix X' X' ℂ}
    (hr : IsRightActionOf sort rX) (hl : IsLeftActionOf sort lX') (η : F.Tup sort → ℂ) :
    balanceWith sort rX lX' * (rX η ⊗ₖ (1 : Matrix X' X' ℂ)) =
      balanceWith sort rX lX' * ((1 : Matrix X X ℂ) ⊗ₖ lX' η) := by
  -- both sides are `∑_{a,b} conj m(g, (a, b)) r(e_a) ⊗ l(e_b)` at a point `η = e_g`
  rw [hr.expand η, hl.expand η, sum_smul_kronecker_left, sum_smul_kronecker_right, Matrix.mul_sum,
    Matrix.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.mul_smul, Matrix.mul_smul]
  congr 1
  have eL : balanceWith sort rX lX' * (rX (Pi.single g 1) ⊗ₖ (1 : Matrix X' X' ℂ)) =
      ∑ b, ∑ a, star (F.frameMul sort g (a, b)) • (rX (Pi.single a 1) ⊗ₖ lX' (Pi.single b 1)) := by
    simp only [balanceWith, Matrix.sum_mul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      ← hr.mul, frameProd_single]
    simp only [hr.expand (fun z => F.frameMul sort z (g, _)), sum_smul_kronecker_left, Finset.smul_sum,
      smul_smul, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_smul, ← coUnit_central_left sort a b g]
  have eR : balanceWith sort rX lX' * ((1 : Matrix X X ℂ) ⊗ₖ lX' (Pi.single g 1)) =
      ∑ a, ∑ b, star (F.frameMul sort g (a, b)) • (rX (Pi.single a 1) ⊗ₖ lX' (Pi.single b 1)) := by
    simp only [balanceWith, Matrix.sum_mul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      ← hl.mul, frameProd_single]
    simp only [hl.expand (fun z => F.frameMul sort z (_, g)), sum_smul_kronecker_right, Finset.smul_sum,
      smul_smul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_smul, ← coUnit_central_right sort a b g]
  rw [eL, eR, Finset.sum_comm]

/-- **The product over `𝒩` is idempotent**: `m^*(1)` is a separability idempotent. -/
theorem balanceWith_idem {rX : (F.Tup sort → ℂ) → Matrix X X ℂ} {lX' : (F.Tup sort → ℂ) → Matrix X' X' ℂ}
    (hr : IsRightActionOf sort rX) (hl : IsLeftActionOf sort lX') :
    balanceWith sort rX lX' * balanceWith sort rX lX' = balanceWith sort rX lX' := by
  have key : ∀ a b : F.Tup sort, balanceWith sort rX lX' * (rX (Pi.single a 1) ⊗ₖ lX' (Pi.single b 1)) =
      ∑ z, F.frameMul sort z (a, b) • (balanceWith sort rX lX' * ((1 : Matrix X X ℂ) ⊗ₖ lX' (Pi.single z 1))) := by
    intro a b
    rw [show rX (Pi.single a 1) ⊗ₖ lX' (Pi.single b 1) =
        (rX (Pi.single a 1) ⊗ₖ (1 : Matrix X' X' ℂ)) * ((1 : Matrix X X ℂ) ⊗ₖ lX' (Pi.single b 1)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul], ← Matrix.mul_assoc,
      balanceWith_balance hr hl, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← hl.mul,
      frameProd_single, hl.expand (fun z => F.frameMul sort z (a, b)), sum_smul_kronecker_right, Matrix.mul_sum]
    simp only [Matrix.mul_smul]
  have hu : ∑ z, ((1 : Matrix X X ℂ) ⊗ₖ lX' (Pi.single z 1)) = (1 : Matrix X X ℂ) ⊗ₖ lX' (F.frameUnit sort) := by
    rw [hl.expand (F.frameUnit sort), sum_smul_kronecker_right]
    simp [CodeFamily.frameUnit]
  nth_rewrite 2 [balanceWith]
  rw [Matrix.mul_sum]
  simp only [Matrix.mul_smul, key, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, coUnit_prod, one_smul]
  rw [← Matrix.mul_sum, hu, hl.unit, Matrix.one_kronecker_one, Matrix.mul_one]

/-- `B` commutes with every map of the first factor that commutes with its right action. -/
theorem balanceWith_commute_left {rX : (F.Tup sort → ℂ) → Matrix X X ℂ} {lX' : (F.Tup sort → ℂ) → Matrix X' X' ℂ}
    {A : Matrix X X ℂ} (hA : ∀ η, A * rX η = rX η * A) :
    (A ⊗ₖ (1 : Matrix X' X' ℂ)) * balanceWith sort rX lX' = balanceWith sort rX lX' * (A ⊗ₖ (1 : Matrix X' X' ℂ)) := by
  simp only [balanceWith, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_kronecker_mul, hA, Matrix.one_mul, Matrix.mul_one]

/-- `B` commutes with every map of the second factor that commutes with its left action. -/
theorem balanceWith_commute_right {rX : (F.Tup sort → ℂ) → Matrix X X ℂ} {lX' : (F.Tup sort → ℂ) → Matrix X' X' ℂ}
    {A : Matrix X' X' ℂ} (hA : ∀ η, A * lX' η = lX' η * A) :
    ((1 : Matrix X X ℂ) ⊗ₖ A) * balanceWith sort rX lX' = balanceWith sort rX lX' * ((1 : Matrix X X ℂ) ⊗ₖ A) := by
  simp only [balanceWith, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_kronecker_mul, hA, Matrix.one_mul, Matrix.mul_one]

end Balance

end SymPlGH.Paper.Section15Steps
