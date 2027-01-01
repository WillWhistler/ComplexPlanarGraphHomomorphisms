module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedParityActualRightUnary
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedParityHadamardUnary

/-!
# Hadamard transport of the actual mixed-parity right unary

The direct Cai–Fu extraction ends on the right shore. The right
holographic signature uses the inverse Boolean Hadamard matrix, hence
its transformed unary carries an exact factor of `2⁻¹`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem
open scoped Classical BigOperators Matrix

private theorem sum_fin_one_right_unary
    {F : Type} [AddCommMonoid F]
    (f : (Fin 1 → Fin 2) → F) :
    (∑ bits : Fin 1 → Fin 2, f bits) =
      f (fun _ => 0) + f (fun _ => 1) := by
  let e := Equiv.funUnique (Fin 1) (Fin 2)
  calc
    _ = ∑ state : Fin 2, f (e.symm state) := by
      apply Fintype.sum_equiv e
      intro bits
      simp
    _ = _ := by
      simp only [Fin.sum_univ_two, e, Equiv.funUnique,
        Equiv.piUnique_symm_apply]
      rfl

/-- The right transform of the literal projective unary, with the
inverse-kernel scalar retained. -/
theorem caiFuProjectiveRightUnary_hadamard_table
    {F : Type} [Field F] [CharZero F]
    (w : F) (state : Fin 2) :
    (Holographic.rightSignature
      (caiFuHadamardMatrix (F := F))
      (caiFuProjectiveUnarySignature w)).table ![state] =
      (2 : F)⁻¹ * (if state = 0 then 1 + w else 1 - w) := by
  change (∑ bits : Fin 1 → Fin 2,
      (caiFuProjectiveUnarySignature w).table bits *
        ∏ port : Fin 1,
          (caiFuHadamardMatrix (F := F))⁻¹
            (![state] port) (bits port)) = _
  simp only [Fin.prod_univ_one]
  rw [sum_fin_one_right_unary]
  fin_cases state <;>
    simp [caiFuProjectiveUnarySignature,
      caiFuHadamardMatrix_inv,
      caiFuHadamardMatrix, booleanHadamardEntry] <;>
    ring

/-- Outside the fourth roots, the transformed scalar and ratio are
nonzero and the transformed ratio stays outside the fourth roots. -/
theorem caiFuActualRightUnary_hadamard_hardRatio
    {F : Type} [Field F] [CharZero F]
    (a w : F) (ha : a ≠ 0) (hw : w ≠ 0)
    (hfour : w ^ 4 ≠ 1) :
    ((2 : F)⁻¹ * a * (1 + w)) ≠ 0 ∧
      (1 - w) / (1 + w) ≠ 0 ∧
      ((1 - w) / (1 + w)) ^ 4 ≠ 1 := by
  have htwo : (2 : F)⁻¹ ≠ 0 := inv_ne_zero (by norm_num)
  have hplus : (1 + w : F) ≠ 0 := by
    intro h
    have heq : w = -1 := by linear_combination h
    apply hfour
    rw [heq]
    norm_num
  exact ⟨mul_ne_zero (mul_ne_zero htwo ha) hplus,
    caiFuHadamardUnary_ratio_ne_zero w hfour,
    caiFuHadamardUnary_ratio_fourth_ne_one w hw hfour⟩

end SymPlGH.Bridge
