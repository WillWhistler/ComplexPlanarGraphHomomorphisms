module

public import SymPlGH.Evaluation.Odd.Fine.SHostKeep
public import SymPlGH.Evaluation.Odd.Fine.FineNatural
public import SymPlGH.Evaluation.Odd.Structure.HostCornerKeep

/-!
# The S-host keeps the curries of the corner, in the carrier form (Section 15)

Section 15 (`c^S` equals the cable `c^` of `c`
transported by `U`).

* `sHostMatrix_eq_assoc`: the S-host matrix `(I ⊗ S)(R_L ⊗ I)` is
  `a_(S,I,S) (1 ⊗ S) a_(S,S,I)^* (R_L ⊗ 1) a_(S,S,I)` with the associators of the carriers;
* `SupportFinePalette.hostCorner_keep_assoc`: at the fine palette of a support pair, the keeping of the
  curries `t₀` of the corner in this form, the matrix hypothesis of `shostPassage_keep`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames
open scoped Classical Matrix Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S : Finset (Fin q)}

/-- **The S-host matrix with the associators of the carriers.** -/
theorem sHostMatrix_eq_assoc (r : Matrix (S × S) (S × S) ℂ) (s4 : Matrix (Fin q × S) (S × Fin q) ℂ) :
    sHostMatrix r s4 = CodeFamily.Carrier.assocMat S (Fin q) S * ((1 : Matrix S S ℂ) ⊗ₖ s4) *
      (CodeFamily.Carrier.assocMat S S (Fin q))ᴴ * (r ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
      CodeFamily.Carrier.assocMat S S (Fin q) := by
  ext ⟨⟨a, y⟩, f⟩ ⟨d, l, z⟩
  simp only [Matrix.mul_assoc]
  rw [CodeFamily.Carrier.assocMat_mul_apply, Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, Fine.FineCodeData.assocMat_adj_mul_apply',
    CodeFamily.Carrier.mul_assocMat_apply, kroneckerMap_apply, Matrix.one_apply, sHostMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single a (fun b _ hb => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
    simp [Ne.symm hb]) (by simp)]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_eq_single z (fun b _ hb => by simp [hb]) (by simp)]
  simp only [ite_true, one_mul, mul_one]
  ring

/-- **The S-host keeps the curries of the corner, in the carrier form** (Section 15): at the fine
palette of a support pair, `a (1 ⊗ S) a^* (R_L ⊗ 1) a (1 ⊗ t₀) = (t₀ ⊗ 1) c~`, the matrix hypothesis of
`shostPassage_keep` for the curries `t₀ = K^* T_w` and `c~ = chargedFineCrossing (star w)`. -/
theorem SupportFinePalette.hostCorner_keep_assoc {T : Finset (Fin q)} (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR) [Nonempty S] :
    let w := fun s : S => X.presentation.field.complexEmbedding (X.fieldR (CR.column.symm (CR.referenceClass, s)))
    let c := FR.chargedFineCrossing w
    let ct := FR.chargedFineCrossing (star w)
    let V := FR.referenceSourceEndInclusion
    let RL := restrictProbePassage V (reverseEndPassage (checkerboardMatePassage c))
    let hadamard : H.IsHadamard := X.core ▸ X.hadamard
    let K := (CR.maskedSource ⊗ₖ CR.maskedSource.map star)ᴴ * outerChartL H (fineIncidence CR)
    let t₀ := Kᴴ * seedColumns w
    CodeFamily.Carrier.assocMat S (Fin q) S * ((1 : Matrix S S ℂ) ⊗ₖ fourCycleS CR FR hadamard) *
        (CodeFamily.Carrier.assocMat S S (Fin q))ᴴ * (RL ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
        CodeFamily.Carrier.assocMat S S (Fin q) * ((1 : Matrix S S ℂ) ⊗ₖ t₀) =
      (t₀ ⊗ₖ (1 : Matrix S S ℂ)) * ct := by
  intro w c ct V RL hadamard K t₀
  rw [← sHostMatrix_eq_assoc]
  exact X.hostCorner_keep CR FR

end SymPlGH.TwoSorted
