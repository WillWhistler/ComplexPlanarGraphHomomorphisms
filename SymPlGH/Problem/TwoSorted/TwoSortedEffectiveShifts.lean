module

public import SymPlGH.Problem.TwoSorted.TwoSortedEffectiveProduct
public import SymPlGH.Problem.Cyclic.CyclicShiftResidues

/-!
# Shifts from finite unmarked unary rays

A nowhere-zero effective table has an actual inverse at the opposite
degree residue up to a scalar. A positive power that kills its
projective value and its residue gives the inverse by one fewer
copies. The resulting shift residues form a subgroup of the degree
residues.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open SymPlGH.TwoSorted.ResidueBoundaryGadget
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {a b : ZMod (R.shoreOrder side)} {f g : Colour l r side → P.field.K}

/-- A common power divisible by the shore order has residue zero.
Removing one copy realizes the inverse at the opposite residue. -/
theorem Effective.inv
    (hf : Effective R side a f) (nonzero : ∀ x, f x ≠ 0)
    (finite : (unmarkedRays R (fun _ : Fin 1 => side)).Finite)
    {rootOrder : ℕ} (positive : 0 < rootOrder) (roots : ShoreMarkRoots P side rootOrder) :
    Effective R side (-a) f⁻¹ := by
  obtain ⟨order,orderPositive,c,cLive,power⟩ := hf.exists_scalar_power nonzero finite positive roots
  let modulus := R.shoreOrder side
  let total := order * modulus
  have totalPositive : 0 < total := Nat.mul_pos orderPositive (R.shoreOrder_pos side)
  have increment : total - 1 + 1 = total := by omega
  have totalVanishes : total • a = 0 := by
    rw [nsmul_eq_mul]
    change ((order * modulus : ℕ) : ZMod modulus) * a = 0
    rw [Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_mul]
  have inverseResidue : (total - 1) • a = -a := by
    apply eq_neg_of_add_eq_zero_left
    calc
      _ = (total - 1 + 1) • a := by rw [add_nsmul,one_nsmul]
      _ = 0 := by rw [increment,totalVanishes]
  have realized := (hf.pow (total - 1)).smul (c ^ modulus)⁻¹
    (inv_ne_zero (pow_ne_zero _ cLive))
  rw [inverseResidue] at realized
  have read : (c ^ modulus)⁻¹ • f ^ (total - 1) = f⁻¹ := by
    funext x
    change (c ^ modulus)⁻¹ * f x ^ (total - 1) = (f x)⁻¹
    apply mul_right_cancel₀ (nonzero x)
    rw [inv_mul_cancel₀ (nonzero x),mul_assoc,← pow_succ,increment]
    change (c ^ modulus)⁻¹ * f x ^ (order * modulus) = 1
    rw [pow_mul,power x,inv_mul_cancel₀ (pow_ne_zero _ cLive)]
  exact read ▸ realized

/-- The collection of actual effective tables at an external residue. -/
def effectiveTables (R : ResiduePalette P) (side : Bool)
    (degree : ZMod (R.shoreOrder side)) : Set (Colour l r side → P.field.K) :=
  {table | Effective R side degree table}

/-- Multiplication by a shift carries every effective fibre exactly
onto the fibre of the translated residue. -/
def IsEffectiveShift (R : ResiduePalette P) (side : Bool)
    (grade : ZMod (R.shoreOrder side)) (table : Colour l r side → P.field.K) : Prop :=
  (∀ x, table x ≠ 0) ∧
    ∀ k, effectiveTables R side (k + grade) = (table * ·) '' effectiveTables R side k

namespace IsEffectiveShift

/-- An effective shift is effective. -/
theorem effective (shift : IsEffectiveShift R side a f) : Effective R side a f := by
  have member : f ∈ effectiveTables R side (0+a) := by
    rw [shift.2 0]
    exact ⟨1,Effective.one,mul_one _⟩
  simpa only [zero_add,effectiveTables,Set.mem_ofPred_eq] using member

/-- The constant one is an effective shift of grade zero. -/
theorem one : IsEffectiveShift R side 0 (1 : Colour l r side → P.field.K) := by
  refine ⟨fun x => one_ne_zero,fun k => ?_⟩
  rw [add_zero]
  simp

/-- Products of effective shifts are effective shifts, with grades added. -/
theorem mul (first : IsEffectiveShift R side a f) (second : IsEffectiveShift R side b g) :
    IsEffectiveShift R side (a+b) (f*g) := by
  refine ⟨fun x => mul_ne_zero (first.1 x) (second.1 x),fun k => ?_⟩
  rw [show k + (a+b) = (k+b)+a by abel,first.2 (k+b),second.2 k,Set.image_image]
  simp only [mul_assoc]

/-- The inverse of an effective shift is an effective shift of the negated grade. -/
theorem inv (shift : IsEffectiveShift R side a f) : IsEffectiveShift R side (-a) f⁻¹ := by
  refine ⟨fun x => inv_ne_zero (shift.1 x),fun k => ?_⟩
  have theSame : k + -a + a = k := by abel
  have move := shift.2 (k + -a)
  rw [theSame] at move
  have cancel (t : Colour l r side → P.field.K) : f⁻¹ * (f * t) = t := by
    funext x
    change (f x)⁻¹ * (f x * t x) = t x
    rw [← mul_assoc,inv_mul_cancel₀ (shift.1 x),one_mul]
  apply Set.Subset.antisymm
  · intro t member
    have transported : f * t ∈ effectiveTables R side k := by
      rw [move]
      exact ⟨t,member,rfl⟩
    exact ⟨f*t,transported,cancel t⟩
  · rintro _ ⟨t,member,rfl⟩
    rw [move] at member
    obtain ⟨u,inside,rfl⟩ := member
    change f⁻¹ * (f * u) ∈ _
    rwa [cancel]

end IsEffectiveShift

/-- Residues carried by literal fibre translations. -/
def shiftResidues (R : ResiduePalette P) (side : Bool) : AddSubgroup (ZMod (R.shoreOrder side)) where
  carrier := {a | ∃ table, IsEffectiveShift R side a table}
  zero_mem' := ⟨1,IsEffectiveShift.one⟩
  add_mem' := by
    rintro a b ⟨f,hf⟩ ⟨g,hg⟩
    exact ⟨f*g,hf.mul hg⟩
  neg_mem' := by
    rintro a ⟨f,hf⟩
    exact ⟨f⁻¹,hf.inv⟩

/-- A normalized shift retains the actual representative and its
original residue. Its table is divided by one specified nonzero
coordinate. -/
structure NormalizedEffectiveShift (R : ResiduePalette P) (side : Bool)
    (grade : ZMod (R.shoreOrder side)) where
  product : EffectiveProduct R side
  residue : product.residue = grade
  base : Colour l r side
  nonzero : ∀ x, product.value x ≠ 0
  order : ℕ
  positive : 0 < order
  periodic : ∀ x, (product.value x / product.value base) ^ order = 1

namespace NormalizedEffectiveShift

/-- The table of a normalized effective shift: the product value divided by its value at the base
    colour. -/
def table (S : NormalizedEffectiveShift R side a) : Colour l r side → P.field.K :=
  fun x => S.product.value x / S.product.value S.base

/-- Every value of a normalized effective shift has finite order. -/
theorem finite_order (S : NormalizedEffectiveShift R side a) (x : Colour l r side) :
    IsOfFinOrder (S.table x) :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨S.order,S.positive,S.periodic x⟩

/-- The value of a normalized effective shift is its base value times its table. -/
theorem value_eq_scale_mul (S : NormalizedEffectiveShift R side a) (x : Colour l r side) :
    S.product.value x = S.product.value S.base * S.table x := by
  unfold table
  rw [← mul_div_assoc,mul_comm (S.product.value S.base),mul_div_cancel_right₀ _ (S.nonzero S.base)]

end NormalizedEffectiveShift

/-- Every residue in the shift subgroup has a normalized finite-order
table with an actual representative. -/
theorem normalizedEffectiveShift_of_mem_shiftResidues
    (finite : (unmarkedRays R (fun _ : Fin 1 => side)).Finite)
    {rootOrder : ℕ} (positive : 0 < rootOrder) (roots : ShoreMarkRoots P side rootOrder)
    (base : Colour l r side) (member : a ∈ shiftResidues R side) :
    Nonempty (NormalizedEffectiveShift R side a) := by
  obtain ⟨table,shift⟩ := member
  obtain ⟨W,c,hc,grade,read⟩ := shift.effective
  have live (x : Colour l r side) : W.value x ≠ 0 := by
    intro zero
    apply shift.1 x
    simp [read,Pi.smul_apply,zero]
  obtain ⟨order,orderPositive,periodic⟩ :=
    (Effective.of_product W).exists_normalized_order live finite positive roots base
  exact ⟨W,grade,base,live,order,orderPositive,periodic⟩

/-- Choose a positive divisor generator of the shift subgroup, with
its actual normalized shift witness. -/
theorem exists_normalizedEffectiveShift_generator
    (finite : (unmarkedRays R (fun _ : Fin 1 => side)).Finite)
    {rootOrder : ℕ} (positive : 0 < rootOrder) (roots : ShoreMarkRoots P side rootOrder)
    (base : Colour l r side) :
    ∃ divisor : ℕ, 0 < divisor ∧ divisor ∣ R.shoreOrder side ∧
      (∀ m : ℤ, (m : ZMod (R.shoreOrder side)) ∈ shiftResidues R side ↔ (divisor : ℤ) ∣ m) ∧
      Nonempty (NormalizedEffectiveShift R side (divisor : ZMod (R.shoreOrder side))) := by
  obtain ⟨divisor,divPositive,divides,mem⟩ :=
    exists_residueSubgroup_divisor (R.shoreOrder_pos side) (shiftResidues R side)
  have generator : (divisor : ZMod (R.shoreOrder side)) ∈ shiftResidues R side := by
    simpa only [Int.cast_natCast] using (mem (divisor : ℤ)).mpr (dvd_refl _)
  exact ⟨divisor,divPositive,divides,mem,
    normalizedEffectiveShift_of_mem_shiftResidues finite positive roots base generator⟩

end SymPlGH.TwoSorted
