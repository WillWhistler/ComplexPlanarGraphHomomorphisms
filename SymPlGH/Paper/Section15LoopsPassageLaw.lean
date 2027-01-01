module

public import SymPlGH.Paper.Section15LoopsEqualizer
public import SymPlGH.Paper.Section15StepsSymmetryWays
public import SymPlGH.Paper.Section15StepsSymmetryCInstancePassages

@[expose] public section

/-!
# Section 15.12, Step 4 (Lemma 15.64 (ii)): the law of a passage for the product of the doubled wire

The product `m` of the doubled wire `𝖢`, read on the string `𝖢 𝖢`, is a realisable map between two wires that the
fine classes pass, which carries the transparent vector `𝟙` to `𝟙`. By the map rule (Lemma 15.44(i)), on the part of
grade zero of the passing string the passage of `𝖢` through `𝖢` after `1 ⊗ m` is `m ⊗ 1` after the passage through
`𝖢 𝖢` (`loopCross_mul_law`); and the passage through `𝖢 𝖢` is the passage through the first `𝖢`, then through the
second (`stringCross_append_right`).

* `loopMulJ`: the product, read on the string `𝖢 𝖢`;
* `loopMulJ_ones`: `m (𝟙 ⊗ 𝟙) = 𝟙`;
* `loopCross_mul_law`: **the law of a passage for the product** on the part of grade zero.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd SymPlGH.TwoSorted MarkedRectangularOperator
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- **The product of the doubled wire, read on the string `𝖢 𝖢`.** -/
def loopMulJ (b : Bool) : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b ++ loopWord b)) ℂ :=
  (loopMul d b).submatrix id (stringAppendEquiv d (loopWord b) (loopWord b))

theorem bankMap_loopMulJ (b : Bool) :
    BankMap (BankWire.string d (loopWord b ++ loopWord b)) (BankWire.string d (loopWord b)) (loopMulJ d b) :=
  bankMap_ofPair d (bankMap_loopMul d b)

/-- `m (𝟙 ⊗ 𝟙) = 𝟙`. -/
theorem loopMulJ_ones (b : Bool) : loopMulJ d b *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
  funext z
  simp only [loopMulJ, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, mul_one]
  rw [Equiv.sum_comp (stringAppendEquiv d (loopWord b) (loopWord b)) (fun p => loopMul d b z p),
    Fintype.sum_prod_type, Finset.sum_comm]
  simp only [loopMul_left_unit, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem transparent_smul {Xw Dw : Type} [Fintype Xw] [DecidableEq Xw] [Fintype Dw] [DecidableEq Dw] {cX : Matrix (Xw × Dw) (Dw × Xw) ℂ}
    {v : Xw → ℂ} (h : Transparent cX v) (κ : ℂ) : Transparent cX (κ • v) := by
  intro a a'
  rw [Matrix.mulVec_smul, h a a']
  split_ifs <;> simp

/-- **The law of a passage for the product of the doubled wire** (Step 4 (ii)): on the part of grade zero of the
passing string, `c_{𝖢,𝖢} (1 ⊗ m) = (m ⊗ 1) c_{𝖢,𝖢𝖢}`. -/
theorem loopCross_mul_law (b : Bool) :
    stringCross d (loopWord b) (loopWord b) *
        ((1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ) ⊗ₖ loopMulJ d b) *
        (gradeZeroProj d (loopWord b) ⊗ₖ
          (1 : Matrix (stringWire d (loopWord b ++ loopWord b)) (stringWire d (loopWord b ++ loopWord b)) ℂ)) =
      (loopMulJ d b ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)) *
        stringCross d (loopWord b) (loopWord b ++ loopWord b) *
        (gradeZeroProj d (loopWord b) ⊗ₖ
          (1 : Matrix (stringWire d (loopWord b ++ loopWord b)) (stringWire d (loopWord b ++ loopWord b)) ℂ)) := by
  obtain ⟨κ, hκ, hmem⟩ := bankMap_loopMulJ d b
  have hones : (κ • loopMulJ d b) *ᵥ (fun _ => (1 : ℂ)) = κ • fun _ => (1 : ℂ) := by
    rw [Matrix.smul_mulVec, loopMulJ_ones]
  have h := passage_twoWays (stringWireA d (loopWord b ++ loopWord b)) (stringWireA d (loopWord b))
    (κ • loopMulJ d b) hmem (stringWireA_bothSides d _) (stringWireA_bothSides d _) (fun _ => 1)
    (stringWireA_ones d _) (fun b' => by rw [hones]; exact transparent_smul (stringWireA_ones d _ b') κ)
    (by
      rw [hones]
      intro h0
      have : Nonempty (stringWire d (loopWord b)) := stringWire_nonempty d (loopWord b)
      have e := congrFun h0 this.some
      simp only [Pi.smul_apply, smul_eq_mul, mul_one, Pi.zero_apply] at e
      exact hκ e)
    (loopWord b) (GradeZeroString.ofActual d _ (gradeZeroProj_actual d _))
  simp only [Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul] at h
  exact smul_right_injective _ hκ h

end SymPlGH.Paper.Section15Steps
