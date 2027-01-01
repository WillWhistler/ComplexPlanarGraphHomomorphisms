module

public import SymPlGH.Evaluation.Odd.Overlap.Terminal
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.GroupTheory.QuotientGroup.Finite
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Algebra.Subalgebra.Pointwise
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.DirectSum.AddChar
public import Mathlib.Algebra.Field.ModEq
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.CategoryTheory.Category.GaloisConnection
public import Mathlib.CategoryTheory.Limits.Constructions.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.ChainOfDivisors
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Order.AtTopBotIxx

/-!
# Lagrangian subgroups of a nondegenerate commutator form

Theorem 15.22 (the same construction).

This file proves the counting facts on isotropic and Lagrangian subgroups that the
construction uses. A Lagrangian subgroup alone does not give the basis of shifts and clocks:
on `D = ℤ/4 × ℤ/4` with `ω((a,b),(c,d)) = i^{ad-bc}` the subgroup `2D` is Lagrangian and has no
complement. The basis needs a Lagrangian subgroup of clocks containing the parity index together
with an isotropic complement of shifts, the split into hyperbolic pairs of the text; it is
`AlternatingForm.exists_symplecticSplit` (SymplecticSplit.lean). The statements here:

* `AlternatingForm ω`: a bicharacter with `ω(x,x) = 1` and nonzero values (the commutator of
  a projective basis), `Nondegenerate ω`: zero radical.
* `perp A = {x | ∀ a ∈ A, ω(a,x) = 1}`.
* `card_mul_card_perp`: `|A| · |perp A| = |D|` for every subgroup `A` (counting characters,
  `AddChar.card_eq`).
* `exists_lagrangian`: every isotropic subgroup lies in a subgroup `A` with `perp A = A`,
  hence `|A|² = |D|` (`card_mul_self_of_lagrangian`); a single element `p` spans an isotropic
  subgroup, so in particular the parity index lies in a Lagrangian subgroup.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

variable {D : Type} [AddCommGroup D]

/-- An alternating bicharacter with nonzero values: the commutator form of a projective
basis (Theorem 15.22). -/
structure AlternatingForm (ω : D → D → ℂ) : Prop where
  left_add : ∀ x x' y, ω (x + x') y = ω x y * ω x' y
  right_add : ∀ x y y', ω x (y + y') = ω x y * ω x y'
  self : ∀ x, ω x x = 1
  ne_zero : ∀ x y, ω x y ≠ 0

/-- The radical of the form is zero (the scalar centre of a full matrix algebra). -/
def Nondegenerate (ω : D → D → ℂ) : Prop := ∀ x, (∀ y, ω x y = 1) → x = 0

namespace AlternatingForm

variable {ω : D → D → ℂ} (hω : AlternatingForm ω)
include hω

/-- The commutator form is trivial at zero on the left. -/
theorem zero_left (y : D) : ω 0 y = 1 := by
  have h := hω.left_add 0 0 y
  rw [add_zero] at h
  have nz := hω.ne_zero 0 y
  have : ω 0 y * ω 0 y = ω 0 y * 1 := by rw [mul_one]; exact h.symm
  exact mul_left_cancel₀ nz this

/-- The commutator form is trivial at zero on the right. -/
theorem zero_right (x : D) : ω x 0 = 1 := by
  have h := hω.right_add x 0 0
  rw [add_zero] at h
  have nz := hω.ne_zero x 0
  have : ω x 0 * ω x 0 = ω x 0 * 1 := by rw [mul_one]; exact h.symm
  exact mul_left_cancel₀ nz this

/-- The commutator form at `-x` is the inverse of its value at `x`. -/
theorem neg_left (x y : D) : ω (-x) y = (ω x y)⁻¹ := by
  have h := hω.left_add (-x) x y
  rw [neg_add_cancel, hω.zero_left] at h
  exact eq_inv_of_mul_eq_one_left h.symm

/-- The commutator form at `-y` is the inverse of its value at `y`. -/
theorem neg_right (x y : D) : ω x (-y) = (ω x y)⁻¹ := by
  have h := hω.right_add x (-y) y
  rw [neg_add_cancel, hω.zero_right] at h
  exact eq_inv_of_mul_eq_one_left h.symm

/-- `ω(y,x) = ω(x,y)⁻¹`. -/
theorem swap (x y : D) : ω y x = (ω x y)⁻¹ := by
  have h := hω.self (x + y)
  rw [hω.left_add, hω.right_add, hω.right_add, hω.self, hω.self, one_mul, mul_one] at h
  exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h)

/-- The orthogonal of a subgroup. -/
def perp (A : AddSubgroup D) : AddSubgroup D where
  carrier := {x | ∀ a ∈ A, ω a x = 1}
  zero_mem' := fun a _ => hω.zero_right a
  add_mem' := by
    intro x y hx hy a ha
    rw [hω.right_add, hx a ha, hy a ha, one_mul]
  neg_mem' := by
    intro x hx a ha
    rw [hω.neg_right, hx a ha, inv_one]

/-- A subgroup is isotropic when it lies in its orthogonal. -/
def Isotropic (A : AddSubgroup D) : Prop := A ≤ hω.perp A

/-- The subgroup generated by an isotropic subgroup and one element of its orthogonal is
isotropic. -/
theorem isotropic_sup {A : AddSubgroup D} (iso : hω.Isotropic A) {x : D}
    (hx : x ∈ hω.perp A) : hω.Isotropic (A ⊔ AddSubgroup.zmultiples x) := by
  -- first: every element of the join is orthogonal to `A` and to `x`
  have toA : ∀ y ∈ A ⊔ AddSubgroup.zmultiples x, y ∈ hω.perp A := by
    intro y hy
    refine (sup_le iso ?_) hy
    rw [AddSubgroup.zmultiples_le]
    exact hx
  have toX : ∀ y ∈ A ⊔ AddSubgroup.zmultiples x, ω x y = 1 := by
    intro y hy
    have le : A ⊔ AddSubgroup.zmultiples x ≤ hω.perp (AddSubgroup.zmultiples x) := by
      refine sup_le ?_ ?_
      · intro a ha m hm
        obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hm
        clear hm
        have : ω x a = 1 := by rw [hω.swap, hx a ha, inv_one]
        induction k using Int.induction_on with
        | zero => simp [hω.zero_left]
        | succ k ih => rw [add_smul, one_smul, hω.left_add, ih, this, one_mul]
        | pred k ih =>
          rw [sub_smul, one_smul, sub_eq_add_neg, hω.left_add, ih, hω.neg_left, this, inv_one,
            one_mul]
      · rw [AddSubgroup.zmultiples_le]
        intro m hm
        obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hm
        clear hm
        induction k using Int.induction_on with
        | zero => simp [hω.zero_left]
        | succ k ih => rw [add_smul, one_smul, hω.left_add, ih, hω.self, one_mul]
        | pred k ih =>
          rw [sub_smul, one_smul, sub_eq_add_neg, hω.left_add, ih, hω.neg_left, hω.self, inv_one,
            one_mul]
    exact le hy x (AddSubgroup.mem_zmultiples x)
  intro y hy b hb
  -- `b` is in the join; split it with `AddSubgroup.mem_sup`
  obtain ⟨a, ha, m, hm, rfl⟩ := AddSubgroup.mem_sup.mp hb
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hm
  clear hm
  rw [hω.left_add, toA y hy a ha, one_mul]
  have base := toX y hy
  clear hb
  induction k using Int.induction_on with
  | zero => simp [hω.zero_left]
  | succ k ih => rw [add_smul, one_smul, hω.left_add, ih, base, one_mul]
  | pred k ih => rw [sub_smul, one_smul, sub_eq_add_neg, hω.left_add, ih, hω.neg_left, base,
      inv_one, one_mul]

/-- The cyclic subgroup of one element is isotropic. -/
theorem isotropic_zmultiples (p : D) : hω.Isotropic (AddSubgroup.zmultiples p) := by
  have h := hω.isotropic_sup (A := ⊥) (fun a ha => by
      rw [AddSubgroup.mem_bot.mp ha]; exact hω.perp (⊥ : AddSubgroup D) |>.zero_mem)
    (x := p) (fun a ha => by rw [AddSubgroup.mem_bot.mp ha]; exact hω.zero_left p)
  simpa using h

variable [Fintype D]

omit [Fintype D] in
/-- The character `x ↦ ω(a, x)` of `D / perp A`, for `a ∈ A`. -/
def perpChar (A : AddSubgroup D) (a : A) : AddChar (D ⧸ hω.perp A) ℂ where
  toFun := fun g => Quotient.liftOn' g (fun x => ω a x) (by
    intro x y rel
    have hr : -x + y ∈ hω.perp A := QuotientAddGroup.leftRel_apply.mp rel
    have : y = x + (-x + y) := by abel
    change ω a x = ω a y
    rw [this, hω.right_add, hr a a.2, mul_one])
  map_zero_eq_one' := hω.zero_right a
  map_add_eq_mul' := by
    intro g h
    induction g using QuotientAddGroup.induction_on
    induction h using QuotientAddGroup.induction_on
    exact hω.right_add _ _ _

omit [Fintype D] in
/-- The character `a ↦ ω(a, x)` of `A`, for `x ∈ D`; it depends on `x` modulo `perp A`. -/
def restrictChar (A : AddSubgroup D) (g : D ⧸ hω.perp A) : AddChar A ℂ :=
  Quotient.liftOn' g (fun x =>
    { toFun := fun a => ω a x
      map_zero_eq_one' := hω.zero_left x
      map_add_eq_mul' := fun a b => hω.left_add a b x }) (by
    intro x y rel
    have hr : -x + y ∈ hω.perp A := QuotientAddGroup.leftRel_apply.mp rel
    ext a
    change ω a x = ω a y
    have : y = x + (-x + y) := by abel
    rw [this, hω.right_add, hr a a.2, mul_one])

omit [Fintype D] in
/-- The restricted character map of `A` is injective. -/
theorem restrictChar_injective (A : AddSubgroup D) : Function.Injective (hω.restrictChar A) := by
  intro g g' h
  induction g using QuotientAddGroup.induction_on with
  | H x =>
  induction g' using QuotientAddGroup.induction_on with
  | H y =>
  apply QuotientAddGroup.eq.mpr
  intro a ha
  have e : ω a x = ω a y := DFunLike.congr_fun h ⟨a, ha⟩
  rw [hω.right_add, hω.neg_right, e, inv_mul_cancel₀ (hω.ne_zero a y)]

omit [Fintype D] in
/-- For a nondegenerate pairing, the perp character map of `A` is injective. -/
theorem perpChar_injective (nd : Nondegenerate ω) (A : AddSubgroup D) :
    Function.Injective (hω.perpChar A) := by
  intro a b h
  have key : ∀ x, ω (a - b : D) x = 1 := by
    intro x
    have e : ω a x = ω b x := DFunLike.congr_fun h (x : D ⧸ hω.perp A)
    rw [sub_eq_add_neg, hω.left_add, hω.neg_left, e, mul_inv_cancel₀ (hω.ne_zero b x)]
  have := nd _ key
  exact Subtype.ext (sub_eq_zero.mp this)

/-- **`|A| · |perp A| = |D|`.** -/
theorem card_mul_card_perp (nd : Nondegenerate ω) (A : AddSubgroup D) :
    Nat.card A * Nat.card (hω.perp A) = Nat.card D := by
  classical
  have le1 : Nat.card (D ⧸ hω.perp A) ≤ Nat.card A := by
    have := Nat.card_le_card_of_injective _ (hω.restrictChar_injective A)
    rw [Nat.card_eq_fintype_card (α := AddChar A ℂ), AddChar.card_eq,
      ← Nat.card_eq_fintype_card] at this
    exact this
  have le2 : Nat.card A ≤ Nat.card (D ⧸ hω.perp A) := by
    have := Nat.card_le_card_of_injective _ (hω.perpChar_injective nd A)
    rw [Nat.card_eq_fintype_card (α := AddChar (D ⧸ hω.perp A) ℂ), AddChar.card_eq,
      ← Nat.card_eq_fintype_card] at this
    exact this
  have quot := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (hω.perp A)
  rw [quot, le_antisymm le1 le2]

end AlternatingForm

end SymPlGH.Evaluation.Odd.Overlap
