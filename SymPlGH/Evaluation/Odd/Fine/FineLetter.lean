module

public import SymPlGH.Evaluation.Odd.Fine.OpenedLetter
public import SymPlGH.Evaluation.Odd.Fine.OpenedStrandLaws

/-!
# The opened fine strands at a component as Frobenius algebras of the balanced word category

Lemma 15.17, Lemma 13.19, Section 44. On a slot resolution
of the fine code family, at orthonormal coordinates `V` of a central projection `p` of the
reference passing the carrier of a strand, the opened fine strand (the letter `D_p` with the
coordinate copy, opened through the compressed passage) is an opened letter at the component
(`FineCodeData.strandLetterData`): its unit, the vector of ones, passes the passage by the row unit
law of the strand carrier. So it is a special dagger Frobenius algebra of the balanced word category
over the corner (`FineCodeData.strandFrobeniusAlgebra`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
open scoped Kronecker

section CopyUnit

variable {C : Type} [Fintype C] [DecidableEq C]

/-- Contracting the adjoint COPY with the all-ones vector on the left gives the identity. -/
theorem sum_one_mul_coordinateCopy_adj_left (y'' y₁ : C) :
    ∑ y', (fun _ => (1 : ℂ)) y' * (coordinateCopy (C := C))ᴴ y'' (y', y₁) =
      if y'' = y₁ then 1 else 0 := by
  simp only [coordinateCopy, conjTranspose_apply, one_mul, Prod.mk.injEq]
  by_cases h : y'' = y₁
  · subst h
    rw [Finset.sum_eq_single y'' (fun b _ hb => by simp [hb]) (by simp)]
    simp
  · simp only [h, ↓reduceIte]
    exact Finset.sum_eq_zero fun b _ => by
      by_cases hb : b = y''
      · subst hb; simp [Ne.symm h]
      · simp [hb]

/-- Contracting the adjoint COPY with the all-ones vector on the right gives the identity. -/
theorem sum_coordinateCopy_adj_mul_one (y'' y : C) :
    ∑ y₁, (coordinateCopy (C := C))ᴴ y'' (y, y₁) * (fun _ => (1 : ℂ)) y₁ =
      if y'' = y then 1 else 0 := by
  simp only [coordinateCopy, conjTranspose_apply, mul_one, Prod.mk.injEq]
  by_cases h : y'' = y
  · subst h
    rw [Finset.sum_eq_single y'' (fun b _ hb => by simp [hb]) (by simp)]
    simp
  · simp only [h, ↓reduceIte]
    exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm h]

end CopyUnit

open SymPlGH.TwoSorted MarkedRectangularOperator

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL) {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ}
  (R : d.codeFamily.SlotResolution sort k)

/-- **The unit of the strand passes the compressed passage.** -/
theorem strand_unitPasses (p : Bool) (s : Fin k) (y' : FineProbeLabel S T p) (b : Fin k) :
    ∑ y, (fun _ => (1 : ℂ)) y * (d.codeFamily.compPass (d.strandCarrier p) sort R.ι)ᴴ (s, y') (y, b) =
      if s = b then (fun _ => (1 : ℂ)) y' else 0 := by
  have h := congrFun (congrFun (compPass_unitA R _ (d.strandCarrier_rowUnit p)) (s, y')) ((), b)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, onesCol, of_apply,
    unitCarrierPassage, submatrix_apply, Matrix.one_apply, mul_one, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fintype.univ_punit, Finset.sum_singleton] at h
  simpa using h

variable {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ} (hV : CornerData R.refAlg V)
  (hp : V * Vᴴ ∈ R.refAlg)

/-- **The opened fine strand at a component** passing its carrier. -/
def strandLetterData (p : Bool)
    (pass : PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass (d.strandCarrier p) sort R.ι) (V * Vᴴ)) :
    OpenedLetterData R.specialDaggerFrobenius R.unitValue_eq_leftTrace hV hp where
  Y := FineProbeLabel S T p
  c := d.codeFamily.compPass (d.strandCarrier p) sort R.ι
  cu := (R.compPass_unitary' _).1
  cu' := (R.compPass_unitary' _).2
  passMul := R.compPass_mul' _
  μ := (coordinateCopy (C := FineProbeLabel S T p))ᴴ
  u := columnTensor R.unitCol (onesCol (FineProbeLabel S T p))
  hN := d.openedStrand_specialDaggerFrobenius R p
  ε := fun _ => 1
  hε := d.strand_unitPasses R p
  hεμ := sum_one_mul_coordinateCopy_adj_left
  hμε := sum_coordinateCopy_adj_mul_one
  pass := pass

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
