module

public import SymPlGH.Paper.Section15PiecesBalancedCore
public import SymPlGH.Paper.Section15PiecesNumberedCount

/-!
# Balanced evaluation of the action on a cut piece
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Codes (FrobCodeFamily)
open scoped Matrix Kronecker

variable {Λ Y H : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y] [Fintype H]

/-- Before balancing, the lifted slices evaluate directly on the unit. -/
def chartSliceSum (A : RegAlgebra Λ ℂ) (B : H → Matrix Y Y ℂ) :
    (Λ × H → ℂ) →ₗ[ℂ] Matrix (Λ × Y) (Λ × Y) ℂ where
  toFun a := ∑ i, ∑ l, a (i,l) • ((leftMulR A (Pi.single i 1) ⊗ₖ (1 : Matrix Y Y ℂ)) *
    ((1 : Matrix Λ Λ ℂ) ⊗ₖ B l))
  map_add' a b := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply]

/-- In the uncut action each lifted input is read starting at the numbering unit. -/
theorem chartSliceSum_unitCols (A : RegAlgebra Λ ℂ)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (B : H → Matrix Y Y ℂ) (a : Λ × H → ℂ) (i : Λ) (y y' : Y) :
    (chartSliceSum A B a * unitCols (Y := Y) A) (i,y) y' = ∑ l, a (i,l) * B l y y' := by
  have elem (j : Λ) (l : H) :
      (((leftMulR A (Pi.single j 1) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        ((1 : Matrix Λ Λ ℂ) ⊗ₖ B l)) * unitCols (Y := Y) A) (i,y) y' =
        (Pi.single j 1 : Λ → ℂ) i * B l y y' := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    have h := congrFun (StepsBimoduleMaps.leftMulR_mulVec_unit A hmu (Pi.single j 1)) i
    change ∑ t, leftMulR A (Pi.single j 1) i t * A.unit t = _ at h
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      unitCols, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    simp_rw [mul_right_comm _ (B l y y') (A.unit _)]
    rw [← Finset.sum_mul, h]
  change ((∑ j, ∑ l, a (j,l) • ((leftMulR A (Pi.single j 1) ⊗ₖ (1 : Matrix Y Y ℂ)) *
    ((1 : Matrix Λ Λ ℂ) ⊗ₖ B l))) * unitCols (Y := Y) A) (i,y) y' = _
  simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply, elem,
    Pi.single_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simp

/-- Cut the balanced action at both ends. The input can subsequently be restricted
to any submodule of the numbered lift. -/
def balancedChart (A : RegAlgebra Λ ℂ) (P : RefPassage Λ Y ℂ) (B : H → Matrix Y Y ℂ)
    (E : Matrix (Λ × Y) (Λ × Y) ℂ) :
    (Λ × H → ℂ) →ₗ[ℂ] Matrix (Λ × Y) (Λ × Y) ℂ where
  toFun a := E * balancedCore A P (chartSliceSum A B a) * E
  map_add' a b := by rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c a := by rw [map_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- With a right-linear cut the chart lands in the cut piece algebra. -/
theorem balancedChart_mem {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ}
    {Cs : F.Coords} {k : ℕ} (R : Cs.FrameResolution k) (V : F.Carrier Y)
    (B : H → Matrix Y Y ℂ) (E : Matrix (Fin k × Y) (Fin k × Y) ℂ)
    (hid : E * E = E)
    (he : ∀ z, E * numberedRightAct (frobRegAlg R) (frobRefPass R V) z =
      numberedRightAct (frobRegAlg R) (frobRefPass R V) z * E) (a : Fin k × H → ℂ) :
    let T := balancedChart (frobRegAlg R) (frobRefPass R V) B E a
    E * T = T ∧ T * E = T ∧ ∀ z, T * numberedRightAct (frobRegAlg R) (frobRefPass R V) z =
      numberedRightAct (frobRegAlg R) (frobRefPass R V) z * T := by
  let Z := chartSliceSum (frobRegAlg R) B a
  let T := balancedCore (frobRegAlg R) (frobRefPass R V) Z
  have ht (z) : T * numberedRightAct (frobRegAlg R) (frobRefPass R V) z =
      numberedRightAct (frobRegAlg R) (frobRefPass R V) z * T := by
    have h := balancedCore_rightLinear _ (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) (frobRefPass R V) Z z
    rwa [passRightAct_eq_numbered _ (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) (frobRefPass R V)
      (passLeft_of_passMul _ _ (frobRefPass_productLaw R V)) (frobRefPass_unit R V) z] at h
  change E * (E * T * E) = E * T * E ∧ E * T * E * E = E * T * E ∧
    ∀ z, E * T * E * numberedRightAct (frobRegAlg R) (frobRefPass R V) z =
      numberedRightAct (frobRegAlg R) (frobRefPass R V) z * (E * T * E)
  refine ⟨?_, ?_, fun z => ?_⟩
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hid]
  · rw [Matrix.mul_assoc _ E E, hid]
  · rw [Matrix.mul_assoc _ E _, he z, ← Matrix.mul_assoc, Matrix.mul_assoc E T _, ht z,
      ← Matrix.mul_assoc, he z]
    simp only [Matrix.mul_assoc]

end SymPlGH.Paper.Section15Steps

