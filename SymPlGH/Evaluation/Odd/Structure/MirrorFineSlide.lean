module

public import SymPlGH.Evaluation.Odd.Structure.MixedFourCycle

@[expose] public section

attribute [local simp] Function.swap

/-!
# The mirror four-cycle carries the left fine inclusion through the mixed exchange (Lemma 15.16)

Lemma 15.16 (the actions `P_λ` of `D_L` and `Q'_μ` of `D_R` on `V`).

The plane four-cycle `E = (S_H)ᵀ` of the core is invariant under the rotation by two of its four vertices
(`sourceCrossing_rotate`), so the double fine compression `W = (J_R ⊗ J_L)^* E (J_L ⊗ J_R)` is too
(`doubleFineFourCycle_rotate`: `(W read with the other legs)^* = conj W`). With the slides of the one-shore four-cycles
(`two_probe_chart_compression`), the adjoint of the one-shore four-cycle of the mirror shore carries the left fine
inclusion `J_L ⊗ 1` to `1 ⊗ J_L` through the conjugate of `W`, which is the mixed exchange `τ` of the fine family
(`mirrorFourCycle_slide`): the products `P_x Q'_μ` with `x` in a class `λ` are combinations of the `Q'_μ' P_λ'`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
open scoped Kronecker

section Rotate

variable {q : ℕ}

/-- **The four-cycle of the core is invariant under the rotation by two vertices.** -/
theorem sourceCrossing_rotate (H : Matrix (Fin q) (Fin q) ℂ) (a b c d : Fin q) :
    (checkerboardSourceCrossing H)ᵀ (d, c) (b, a) = (checkerboardSourceCrossing H)ᵀ (a, b) (c, d) := by
  simp only [transpose_apply, checkerboardSourceCrossing, checkerboardEncoderPhase_apply, of_apply, star_mul',
    star_star]
  ring

/-- The second probe exchange is an involution. -/
theorem secondProbeExchange_secondProbeExchange {X Y : Type} (A : Matrix (Y × X) (X × Y) ℂ) :
    secondProbeExchange (secondProbeExchange A) = A := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rfl

/-- The second probe exchange of the transposed source crossing of `Hᵀ` is the transposed source
    crossing of `H`. -/
theorem sourceCrossing_swap (H : Matrix (Fin q) (Fin q) ℂ) :
    secondProbeExchange (checkerboardSourceCrossing Hᵀ)ᵀ = (checkerboardSourceCrossing H)ᵀ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [secondProbeExchange, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    Matrix.transpose_apply, checkerboardSourceCrossing, checkerboardEncoderPhase_apply,
    Matrix.of_apply, star_mul, star_star]
  ring

end Rotate

section Slide

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  (C : MaskedHadamardClassNumbering H S) (F : MaskedDoubleHadamardForm C) (D : MaskedHadamardClassNumbering Hᵀ T)
  (G : MaskedDoubleHadamardForm D) (hadamard : H.IsHadamard) [Nonempty S] [Nonempty T]

/-- The fine incidence matrix has real entries. -/
theorem fineIncidence_star_apply (x : Fin q) (l : S) : star (fineIncidence C x l) = fineIncidence C x l :=
  congrFun (congrFun (fineIncidence_real C) x) l

/-- **The double fine compression is invariant under the rotation by two vertices**: read with the other adjacent pair
of legs as input, its adjoint is its conjugate (Lemma 15.16). -/
theorem doubleFineFourCycle_rotate :
    (secondProbeExchange (doubleFineFourCycle C D))ᴴ = (doubleFineFourCycle C D).map star := by
  ext ⟨t, s⟩ ⟨s', t'⟩
  simp only [conjTranspose_apply, map_apply]
  refine congrArg star ?_
  change (((fineIncidence D ⊗ₖ fineIncidence C)ᴴ * ((checkerboardSourceCrossing H)ᵀ *
      (fineIncidence C ⊗ₖ fineIncidence D))) (t', s') (s, t)) =
    ((fineIncidence D ⊗ₖ fineIncidence C)ᴴ * ((checkerboardSourceCrossing H)ᵀ *
      (fineIncidence C ⊗ₖ fineIncidence D))) (t, s) (s', t')
  have hR := fineIncidence_star_apply D
  have hL := fineIncidence_star_apply C
  simp only [Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, star_mul', hR, hL, Finset.mul_sum]
  rw [Finset.sum_comm, ← (Equiv.prodComm (Fin q) (Fin q)).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← (Equiv.prodComm (Fin q) (Fin q)).sum_comp]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hE : (checkerboardSourceCrossing H)ᵀ r.swap p.swap = (checkerboardSourceCrossing H)ᵀ p r :=
    sourceCrossing_rotate H p.1 p.2 r.1 r.2
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, hE]
  ring

include F hadamard in
/-- **The mirror four-cycle slides the left fine inclusion through the mixed exchange** (Lemma 15.16): the adjoint
of the one-shore four-cycle of the mirror shore carries `J_L ⊗ 1` to `1 ⊗ J_L` through the conjugate of the double fine
compression. -/
theorem mirrorFourCycle_slide :
    (G.fineFourCycle)ᴴ * (fineIncidence C ⊗ₖ (1 : Matrix T T ℂ)) =
      ((1 : Matrix T T ℂ) ⊗ₖ fineIncidence C) * (doubleFineFourCycle C D).map star := by
  have fromL : (checkerboardSourceCrossing H)ᵀ * (fineIncidence C ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) =
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ fineIncidence C) * F.fineFourCycle := F.fineFourCycle_slide hadamard
  have fromR : (checkerboardSourceCrossing H)ᵀ * ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ fineIncidence D) =
      (fineIncidence D ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) * secondProbeExchange G.fineFourCycle := by
    have slide := secondProbeExchange_carrierSlide (fineIncidence D) (checkerboardSourceCrossing Hᵀ)ᵀ
      G.fineFourCycle (G.fineFourCycle_slide hadamard.transpose)
    rw [sourceCrossing_swap] at slide
    exact slide
  obtain ⟨-, -, -, rSlide⟩ := two_probe_chart_compression (fineIncidence C) (fineIncidence D)
    (fineIncidence_isometry C) (fineIncidence_isometry D) (checkerboardSourceCrossing H)ᵀ F.fineFourCycle
    (secondProbeExchange G.fineFourCycle) fromL fromR
  have rS : secondProbeExchange G.fineFourCycle * (fineIncidence C ⊗ₖ (1 : Matrix T T ℂ)) =
      ((1 : Matrix T T ℂ) ⊗ₖ fineIncidence C) * doubleFineFourCycle C D := rSlide
  have rightSlide := secondProbeExchange_carrierSlide (fineIncidence C) (secondProbeExchange G.fineFourCycle)
    (doubleFineFourCycle C D) rS
  rw [secondProbeExchange_secondProbeExchange] at rightSlide
  have hG := G.fineFourCycle_blocks.unitary
  have hX := ((doubleFineFourCycle_blocks F G hadamard).2.2).unitary
  calc (G.fineFourCycle)ᴴ * (fineIncidence C ⊗ₖ (1 : Matrix T T ℂ))
      = (G.fineFourCycle)ᴴ * ((fineIncidence C ⊗ₖ (1 : Matrix T T ℂ)) *
          (secondProbeExchange (doubleFineFourCycle C D) * (secondProbeExchange (doubleFineFourCycle C D))ᴴ)) := by
        rw [hX.2, Matrix.mul_one]
    _ = (G.fineFourCycle)ᴴ * (G.fineFourCycle * ((1 : Matrix T T ℂ) ⊗ₖ fineIncidence C)) *
          (secondProbeExchange (doubleFineFourCycle C D))ᴴ := by
        rw [← Matrix.mul_assoc (fineIncidence C ⊗ₖ (1 : Matrix T T ℂ)), ← rightSlide]
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix T T ℂ) ⊗ₖ fineIncidence C) * (doubleFineFourCycle C D).map star := by
        rw [← Matrix.mul_assoc, hG.1, Matrix.one_mul, doubleFineFourCycle_rotate]

end Slide

end SymPlGH.Evaluation.Odd
