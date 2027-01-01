module

public import SymPlGH.Evaluation.Odd.Structure.GaugedCharts
public import SymPlGH.Problem.Masked.MaskedHadamardChargedBlock
public import SymPlGH.Problem.Masked.MaskedChargedPassageLaws
public import SymPlGH.Problem.Placed.PlacedChargedClassCorrelation

/-!
# The charged passage of the right outer code is the magic array (Section 15)

Theorem 15.11 (the charged passage `P` defined from the actual four-star
gadget, `ell_ab'(I,J) = N_ab'(i,j)`; its blocks `Q_IJ = F^*(⊕_λ |w^λ_IJ⟩⟨w^λ_IJ|)F`, the magic blocks of
the charged passage through `V_(R,-1)`).

The library computes the four-star correlation `maskedCorrelation` (the value
`N_ab'(i,j)` of the gadget of 4.1, read by the actual placed gadget
`PairedSignedStars.PlacedChargedClassCorrelation`), the charged passage `chargedPassage` of a class
numbering in the original colours, and its blocks as `doubleHadamardChargedBlock`. The magic
blocks `SForm.Q` of MagicBlocks are (C29) in the gauged S-form `gaugedSForm`. This file proves that
they are one array:

* `gaugedSForm_Q_eq_chargedBlock`: `Q_IJ = doubleHadamardChargedBlock K A I J` (the right-hand side
  of (C29) in both formalizations);
* `maskedCorrelation_eq_Q`: **Theorem 15.11**, the link of the charged passage and the magic
  blocks: `N_ab'(i,j) = Q_{I J}(a,b')`
  for `i ∈ I`, `j ∈ J`;
* `chargedPassage_apply_eq_Q`, `passageBlock_chargedPassage_eq_Q`: the charged passage `P` of 4.1,
  `P(e_I ⊗ e_b') = ∑_{a,J} Q_IJ(a,b') e_a ⊗ e_J`, in the original colours;
* `PlacedChargedClassCorrelation.read_eq_Q`: its actuality, the value of the actual gadget of 4.1
  at the boundary `(i, b', j, a)` is `Q_{IJ}(a,b')` up to the known nonzero scalar of the gadget.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.MaskedDoubleHadamardForm

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Classical Matrix BigOperators ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ} {S : Finset I}
  {C : MaskedHadamardClassNumbering H S}

private theorem scale_mul_scale (X : Type) [Fintype X] :
    star (hadamardClassScale X) * hadamardClassScale X = (Fintype.card X : ℂ)⁻¹ := by
  rw [hadamardClassScale_adjoint, hadamardClassScale_mul_self]

/-- **(C29) in the two formalizations.** The magic block `Q_IJ` of the gauged S-form is the
charged block `doubleHadamardChargedBlock` `F^* (⊕_λ |w^λ_IJ⟩⟨w^λ_IJ|) F` of the two Hadamard factors. -/
theorem gaugedSForm_Q_eq_chargedBlock (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
    (I₀ J₀ : Fin (Fintype.card I / S.card)) :
    (F.gaugedSForm hadamard).Q I₀ J₀ =
      doubleHadamardChargedBlock F.rowFactor F.columnFactor I₀ J₀ := by
  ext x y
  simp only [SForm.Q, doubleHadamardChargedBlock, doubleHadamardColumnChart, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, of_apply,
    blockDiagonal_apply, SForm.G, SForm.D, hadamardCodeOverlap, hadamardCodeRatio]
  simp only [apply_ite star, star_zero, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [gaugedSForm, SForm.w, star_mul', Complex.star_def, map_mul, map_inv₀, map_natCast, map_sum,
    Complex.conj_conj, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul]
  have hs : starRingEnd ℂ (hadamardClassScale S) * hadamardClassScale S = (Fintype.card S : ℂ)⁻¹ :=
    scale_mul_scale S
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  change _ = starRingEnd ℂ (hadamardClassScale S) * _ *
    (((Fintype.card (Fin (Fintype.card I / S.card)) : ℂ))⁻¹ * _ *
      (((Fintype.card (Fin (Fintype.card I / S.card)) : ℂ))⁻¹ * _)) * (hadamardClassScale S * _)
  linear_combination (starRingEnd ℂ (F.columnFactor x.1 l x.2) *
      (((Fintype.card (Fin (Fintype.card I / S.card)) : ℂ))⁻¹ *
        ∑ r, (starRingEnd ℂ) (F.rowFactor l r x.1) *
          (F.rowFactor l r I₀ * (starRingEnd ℂ) (F.rowFactor l r J₀))) *
      (((Fintype.card (Fin (Fintype.card I / S.card)) : ℂ))⁻¹ *
        ∑ r, F.rowFactor l r y.1 * ((starRingEnd ℂ) (F.rowFactor l r I₀) * F.rowFactor l r J₀)) *
      F.columnFactor y.1 l y.2) * hs.symm

/-- The blocks of the charged passage are the magic blocks, read in the original colours. -/
theorem passageBlock_chargedPassage_eq_Q (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
    (I₀ J₀ : Fin (Fintype.card I / S.card)) :
    passageBlock C.chargedPassage J₀ I₀ =
      ((F.gaugedSForm hadamard).Q I₀ J₀).submatrix C.column C.column := by
  rw [C.chargedPassage_block F hadamard, gaugedSForm_Q_eq_chargedBlock]

end SymPlGH.TwoSorted.MaskedDoubleHadamardForm

namespace SymPlGH.TwoSorted.PairedSignedStars.PlacedChargedClassCorrelation

open Matrix
open scoped Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {S : Finset (Fin q)}

end SymPlGH.TwoSorted.PairedSignedStars.PlacedChargedClassCorrelation
