module

public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticCoset

/-!
# Quadratic phases from unit-modulus pairings
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.Core

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- A pairing multiplicative in each additive argument is quadratic
on the product. Its polarization consists of the two mixed terms. -/
theorem groupCopyEasyMark_of_pairing
    (pair : A → B → ℂ)
    (left : ∀ x y z, pair (x+y) z = pair x z * pair y z)
    (right : ∀ x y z, pair x (y+z) = pair x y * pair x z)
    (norm : ∀ x y, ‖pair x y‖ = 1) :
    GroupCopyEasyMark (fun p : A × B => pair p.1 p.2) := by
  have live (x : A) (y : B) : pair x y ≠ 0 := by
    intro gone
    have unit := norm x y
    simp only [gone,norm_zero,zero_ne_one] at unit
  let L : AddSubgroup (A × B) := ⊤
  let phase (p : L) := pair p.val.1 p.val.2
  have cross (x y : L) : groupCopyPolarization L phase x y =
      pair x.val.1 y.val.2 * pair y.val.1 x.val.2 := by
    unfold groupCopyPolarization
    change pair (x.val.1+y.val.1) (x.val.2+y.val.2) /
      (pair x.val.1 x.val.2 * pair y.val.1 y.val.2) = _
    rw [left,right,right]
    apply (div_eq_iff (mul_ne_zero (live _ _) (live _ _))).mpr
    ring
  have atZero : phase 0 = 1 := by
    have square := left 0 0 0
    rw [zero_add] at square
    exact mul_left_cancel₀ (live 0 0) (square.symm.trans (mul_one _).symm)
  right
  refine ⟨⟨L,0,1,one_ne_zero,phase,⟨atZero,fun x => norm ..,?_,?_⟩,?_,?_⟩⟩
  · intro x y z
    simp only [cross,AddSubgroup.coe_add,Prod.fst_add,Prod.snd_add,left,right]
    ring
  · intro x y z
    simp only [cross,AddSubgroup.coe_add,Prod.fst_add,Prod.snd_add,left,right]
    ring
  · intro x
    simp only [zero_add,one_mul,phase]
  · intro x outside
    exact (outside (Set.mem_univ _)).elim

end SymPlGH.Core
