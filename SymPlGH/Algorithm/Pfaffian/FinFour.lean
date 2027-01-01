module

public import SymPlGH.Algorithm.Pfaffian.BlockDiagonalProduct

/-!
# Four-port Pfaffian

The normalized permutation definition specializes to the three
signed perfect pairings of four ordered ports.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

noncomputable section

/-- The Pfaffian of a skew-symmetric `4 × 4` matrix is `M₀₁ M₂₃ - M₀₂ M₁₃ + M₀₃ M₁₂`. -/
theorem pfaffian_fin_four {K : Type} [Field K] [CharZero K]
    (M : Matrix (Fin 4) (Fin 4) K)
    (hM : ∀ i j, M j i = -M i j) :
    pfaffian M =
      M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2 := by
  classical
  rw [pfaffian_eq_block (m := 2) M]
  rw [blockSummand_sum_fixedZero (m := 1) M hM]
  simp_rw [blockSummand_fixZero (m := 1) M]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, blockFirst_zero,
    blockSecond_zero, mul_one]
  norm_num
  rw [Finset.univ_perm_fin_succ, ← Finset.univ_product_univ]
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product]
  rw [Finset.univ_perm_fin_succ, ← Finset.univ_product_univ]
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product]
  norm_num [Fintype.sum_unique, Fin.sum_univ_succ,
    Equiv.Perm.decomposeFin.symm_sign,
    Equiv.Perm.decomposeFin_symm_apply_zero,
    Equiv.Perm.decomposeFin_symm_apply_succ]
  norm_num [Equiv.Perm.decomposeFin_symm_apply_succ,
    Equiv.swap_apply_def]
  have hperm0 :
      (Equiv.Perm.decomposeFin.symm
        ((0 : Fin 3), (Equiv.swap 0 1 : Equiv.Perm (Fin 2)))) 2 = 1 := by
    decide
  have hperm1 :
      (Equiv.Perm.decomposeFin.symm
        ((1 : Fin 3), (Equiv.swap 0 1 : Equiv.Perm (Fin 2)))) 2 = 0 := by
    decide
  have hperm2 :
      (Equiv.Perm.decomposeFin.symm
        ((2 : Fin 3), (Equiv.swap 0 1 : Equiv.Perm (Fin 2)))) 2 = 1 := by
    decide
  simp only [hperm0, hperm1, hperm2]
  have hsucc1 : (Fin.succ (1 : Fin 3) : Fin 4) = 2 := by decide
  have hsucc0 : (Fin.succ (0 : Fin 3) : Fin 4) = 1 := by decide
  simp only [hsucc1, hsucc0]
  rw [hM 2 3, hM 1 3, hM 1 2]
  ring

end

end SymPlGH.Algorithm.Pfaffian
