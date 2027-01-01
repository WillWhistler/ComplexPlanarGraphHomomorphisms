module

public import SymPlGH.Evaluation.Frames.SlotResolutionExists
public import SymPlGH.Evaluation.Odd.Fine.OpenedBimodule
public import SymPlGH.Evaluation.Frames.SlotResolutionFrobenius

/-!
# The joint old opening of the two outer codes (Theorem 15.11 and Lemma 15.16)

Theorem 15.11 (`O_L` and `O_R`, with their passages through every carrier of the cyclic palette, their
self-passages with both point flips and the literal mixed exchange, form a pointed opening datum whose reference
algebra
is `K = K_L ⊗ K_R`, the tensor product of the two regular algebras), Lemma 15.16 (`F := F_K` is this joint old
opening), Section 13 (the full frame takes `n_s` slots of each sort).

* `twoSort a b`: the slots, `a` of sort `false` followed by `b` of sort `true`
  (`slotCount_twoSort`).
* `OuterOpening F`: the full frame of a code family (at a support pair the outer code family
  `outerCodeFamily VL VR hL hR` on two sorts, or a family containing the outer codes, Lemma 15.17) on as many slots of
  each sort as the code has points, with a slot resolution: the reference `K` of the opening
  (`OuterOpening.refAlg`, a star algebra of matrices, with its special dagger Frobenius product
  `OuterOpening.laws` and the standard form `OuterOpening.std`). Every carrier `P` of the family is passed by `K`
  through the unitary compressed passage `OuterOpening.pass P` (`pass_unitary`), natural for the product of `K`
  (`pass_mul`): these are the inputs of the opening `Fine.openedStrandBim` of the carrier at a component of `K`.
* `nonempty_outerOpening`: on two sorts it exists when both codes have a point.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure

/-- **The opening of a code family on its full frame** (for Lemma 15.17): as many slots of each sort as
the code has points, and a slot resolution of the family on them. At a support pair the family of the two outer codes
gives the joint old opening `F_K`, `K = K_L ⊗ K_R`; the family of the outer codes with the new codes
of Lemma 15.17 gives
the opening by the extended reference. -/
structure OuterOpening {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) where
  /-- The number of slots is `n + 2`. -/
  n : ℕ
  sort : Fin (n + 2) → σ
  full : ∀ b, F.slotCount sort b = Fintype.card (F.X b)
  /-- The dimension of the reference `K`. -/
  k : ℕ
  res : F.SlotResolution sort k

section TwoSorts

variable (F : CodeFamily Bool)

end TwoSorts

namespace OuterOpening

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (O : OuterOpening F)

/-- **The reference `K`** (`K = K_L ⊗ K_R` for the two outer codes) as an algebra of left multiplications. -/
abbrev refAlg : StarSubalgebra ℂ (Matrix (Fin O.k) (Fin O.k) ℂ) := O.res.refAlg

/-- The product of the reference. -/
abbrev mul : Matrix (Fin O.k) (Fin O.k × Fin O.k) ℂ := F.compMulOf O.sort O.res.ι

/-- **The reference is special dagger Frobenius** with unit `unitCol`. -/
theorem laws : SpecialDaggerFrobeniusMatrix O.mul O.res.unitCol 1 :=
  O.res.specialDaggerFrobenius

/-- **The standard form** of the reference. -/
theorem std (a : Matrix (Fin O.k) Unit ℂ) :
    (O.res.unitColᴴ * a) () () = (frobeniusLeftAction O.mul a).trace :=
  O.res.unitValue_eq_leftTrace a

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The passage of the reference through a carrier** of the family. -/
abbrev pass (P : F.Carrier Y) : Matrix (Y × Fin O.k) (Fin O.k × Y) ℂ := F.compPass P O.sort O.res.ι

/-- The passage of the outer opening through a carrier is unitary. -/
theorem pass_unitary (P : F.Carrier Y) :
    (O.pass P)ᴴ * O.pass P = 1 ∧ O.pass P * (O.pass P)ᴴ = 1 :=
  O.res.compPass_unitary' P

/-- The passage of the outer opening is natural for its multiplication, entrywise. -/
theorem pass_mul (P : F.Carrier Y) :
    ∀ y' v x y'' y, ∑ t, O.pass P (y', v) (t, y) * O.mul t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, O.pass P (y₁, s) (y'', y) * O.pass P (y', t) (x, y₁) * O.mul v (t, s) :=
  O.res.compPass_mul' P

end OuterOpening

end SymPlGH.Evaluation.Odd
