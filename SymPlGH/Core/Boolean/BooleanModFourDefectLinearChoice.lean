module

public import SymPlGH.Core.Boolean.BooleanModFourQuadraticSignDefect
public import SymPlGH.Core.Boolean.BooleanSignFourierReadout
public import SymPlGH.Core.Boolean.BooleanModFourQuadraticLinearShift
public import SymPlGH.Core.CaiFuAffineParityPhase

/-!
# A linear sign twist that distinguishes the two quadratic slices

A nonzero Fourier readout of the first quadratic sign slice supplies
its magnitude. The common polar form and the single sign change then
give two unequal, nonzero readouts under the same sign twist.
-/

@[expose] public section

namespace SymPlGH.Core

open LinearMap (BilinForm)
open scoped Classical

/-- With at least three free tail bits, some single linear twist
simultaneously reads a nonzero first slice and a nonzero, different
magnitude from the second slice with one flipped sign. -/
theorem BooleanModFourQuadratic.exists_linear_onePointDefect_readouts
    {n : ℕ} (atLeast : 3 ≤ n)
    {B : BilinForm (ZMod 2) (Fin n → ZMod 2)} (Q₀ Q₁ : BooleanModFourQuadratic B)
    (bit₀ bit₁ : (Fin n → ZMod 2) → ZMod 2)
    (signed₀ : ∀ x, Q₀ x = evenLift (bit₀ x))
    (signed₁ : ∀ x, Q₁ x = evenLift (bit₁ x))
    (delta : (Fin n → ZMod 2) → ℤ) (hdelta : ∀ w, delta w = 2 ∨ delta w = -2) :
    ∃ weights : Fin n → ZMod 2,
      let linear := affineCoefficientLinear weights
      let first := ∑ x : Fin n → ZMod 2, fourthPhase Complex.I ((Q₀.addEvenLinear linear) x)
      let second := (∑ x : Fin n → ZMod 2, fourthPhase Complex.I ((Q₁.addEvenLinear linear) x)) +
        (delta weights : ℂ)
      first ≠ 0 ∧ second ≠ 0 ∧ ‖second‖ ≠ ‖first‖ := by
  let V := Fin n → ZMod 2
  have vacuum : fourthPhase Complex.I (Q₀ (0 : V)) ≠ 0 := by
    rw [Q₀.map_zero, fourthPhase_zero]
    exact one_ne_zero
  obtain ⟨weights, nonzero⟩ := exists_booleanLinearSign_sum_ne_zero
    (fun x : V => fourthPhase Complex.I (Q₀ x)) ⟨0, vacuum⟩
  let linear := affineCoefficientLinear weights
  let twisted₀ := Q₀.addEvenLinear linear
  let twisted₁ := Q₁.addEvenLinear linear
  have evalTwist (Q : BooleanModFourQuadratic B) (x : V) :
      fourthPhase Complex.I ((Q.addEvenLinear linear) x) =
        fourthPhase Complex.I (Q x) * booleanSign (K := ℂ) (∑ i, weights i * x i) := by
    rw [BooleanModFourQuadratic.addEvenLinear_apply, fourthPhase_add _ Complex.I_sq,
      fourthPhase_evenLift _ Complex.I_sq]
    rfl
  have nz₀ : (∑ x : V, fourthPhase Complex.I (twisted₀ x)) ≠ 0 := by
    simp only [twisted₀, evalTwist]
    convert nonzero using 1
    congr 2
    exact Subsingleton.elim _ _
  let L : AddSubgroup V := ⊤
  let equiv : L ≃ V := {
    toFun := Subtype.val
    invFun := fun x => ⟨x, by simp [L]⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => rfl }
  let _ : Fintype L := Fintype.ofEquiv V equiv.symm
  have card : Fintype.card L = 2 ^ n := by
    rw [Fintype.card_congr equiv]
    simp [V]
  have large : 8 ≤ Fintype.card L := by
    rw [card]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) atLeast
  have cardEven : Even (Fintype.card L) := by
    rw [card]
    have nSplit : n = n - 1 + 1 := by omega
    have power : 2 ^ n = 2 ^ (n - 1) * 2 := by
      calc
        _ = 2 ^ (n - 1 + 1) := congrArg (fun i : ℕ => 2 ^ i) nSplit
        _ = _ := pow_succ _ _
    exact ⟨2 ^ (n - 1), by rw [power]; omega⟩
  have reindex (Q : BooleanModFourQuadratic B) :
      (∑ x : L, fourthPhase Complex.I (Q x.val)) = ∑ x : V, fourthPhase Complex.I (Q x) :=
    Fintype.sum_equiv equiv _ _ (fun _ => rfl)
  have twistSigned (Q : BooleanModFourQuadratic B) (bit : V → ZMod 2)
      (signed : ∀ x, Q x = evenLift (bit x)) (x : L) :
      (Q.addEvenLinear linear) x.val = evenLift (bit x.val + linear x.val) := by
    rw [BooleanModFourQuadratic.addEvenLinear_apply, signed, evenLift_add]
  obtain ⟨secondNZ, different⟩ := twisted₀.realGauss_onePointDefect twisted₁
    (fun x => bit₀ x.val + linear x.val) (fun x => bit₁ x.val + linear x.val)
    (twistSigned Q₀ bit₀ signed₀) (twistSigned Q₁ bit₁ signed₁) large cardEven
    (by rwa [reindex]) (delta weights) (hdelta weights)
  rw [reindex] at secondNZ
  rw [reindex, reindex] at different
  exact ⟨weights, nz₀, secondNZ, different⟩

end SymPlGH.Core
