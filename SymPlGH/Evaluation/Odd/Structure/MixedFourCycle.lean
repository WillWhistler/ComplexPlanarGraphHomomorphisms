module

public import SymPlGH.Evaluation.Odd.Structure.SHostBraid
public import SymPlGH.Problem.Masked.MaskedDoubleFinePassage

@[expose] public section

attribute [local simp] Function.swap

/-!
# The mixed exchange of the fine strands through the transit of the S-host (Lemma 15.16)

See Lemma 15.16.

The conjugate of the double fine compression of the four-cycle of the core is the transit `T` of the S-host compressed
by the right fine incidence `J_R` on the strand `A_R` (`doubleFineFourCycle_conj`):

* the double compression is the restriction by `J_R` of the one-shore compression (`doubleFineFourCycle_blocks`);
* the one-shore compression is the four-cycle `S` of the S-host (`fineFourCycle_eq_fourCycleS`), the conjugate of `T`;
* `J_R` is real (`fineIncidence_real`), and the restriction of a passage by a chart is its compression
  `(Jᴴ ⊗ 1) R (1 ⊗ J)` (`restrictProbePassage_eq_kron`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
open scoped Kronecker

section Restrict

variable {X Y P : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype P] [DecidableEq P]

/-- **The restriction of a passage by a chart is its compression** `(Jᴴ ⊗ 1) R (1 ⊗ J)`. -/
theorem restrictProbePassage_eq_kron (J : Matrix X Y ℂ) (R : Matrix (X × P) (P × X) ℂ) :
    restrictProbePassage J R = (Jᴴ ⊗ₖ (1 : Matrix P P ℂ)) * R * ((1 : Matrix P P ℂ) ⊗ₖ J) := by
  ext ⟨y, p⟩ ⟨p', y'⟩
  simp only [restrictProbePassage, of_apply, Matrix.mul_apply, passageBlock, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel]

/-- The entrywise conjugate of a Kronecker product. -/
theorem kronecker_map_star {l m n o : Type} (A : Matrix l m ℂ) (B : Matrix n o ℂ) :
    (A ⊗ₖ B).map star = A.map star ⊗ₖ B.map star := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [map_apply, kroneckerMap_apply, star_mul']

end Restrict

section FourCycle

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  (C : MaskedHadamardClassNumbering H S) (F : MaskedDoubleHadamardForm C) (D : MaskedHadamardClassNumbering Hᵀ T)
  (G : MaskedDoubleHadamardForm D) (hadamard : H.IsHadamard) [Nonempty S] [Nonempty T]

include G in
/-- **The mixed exchange of the fine strands is the transit of the S-host compressed by `J_R`** (Lemma 15.16):
`conj ((J_R ⊗ J_L)^* R_4 (J_L ⊗ J_R)) = (J_Rᴴ ⊗ 1) T (1 ⊗ J_R)`. -/
theorem doubleFineFourCycle_conj :
    (doubleFineFourCycle C D).map (starRingEnd ℂ) =
      ((fineIncidence D)ᴴ ⊗ₖ (1 : Matrix S S ℂ)) * transitS C F hadamard * ((1 : Matrix S S ℂ) ⊗ₖ fineIncidence D) := by
  have h1 : doubleFineFourCycle C D = restrictProbePassage (fineIncidence D) F.fineFourCycle :=
    (doubleFineFourCycle_blocks F G hadamard).1
  have hJ : (fineIncidence D).map star = fineIncidence D := fineIncidence_real D
  have hT : (fourCycleS C F hadamard).map star = transitS C F hadamard := by
    ext i j
    simp only [fourCycleS, map_apply, star_star]
  have h1' : ((1 : Matrix S S ℂ)).map star = 1 := by
    ext i j
    simp only [map_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [h1, fineFourCycle_eq_fourCycleS C F hadamard, restrictProbePassage_eq_kron]
  change ((((fineIncidence D)ᴴ ⊗ₖ (1 : Matrix S S ℂ)) * fourCycleS C F hadamard *
    ((1 : Matrix S S ℂ) ⊗ₖ fineIncidence D)).map star) = _
  rw [starMap_mul, starMap_mul, hT, kronecker_map_star, kronecker_map_star, starMap_conjTranspose, hJ, h1']

end FourCycle

end SymPlGH.Evaluation.Odd
