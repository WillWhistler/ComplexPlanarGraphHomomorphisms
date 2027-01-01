module

public import SymPlGH.Core.Native.NativeSameClassProduct
public import SymPlGH.Problem.Marked.MarkedDecoderProduct
public import SymPlGH.Problem.Masked.MaskedNeutralSelfPassage
public import SymPlGH.Problem.Numbered.NumberedCarrierPassage
public import SymPlGH.Problem.Placed.PlacedFieldReaderGram

/-!
# Coordinate COPY of a placed class

Identify the outputs of two copies of the original class mean.
The product of their two rows is supported on exactly one common
class. Its coefficient accounts for the normalized class length.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (controlEmbedding controlEmbedding_complete)
open scoped Classical Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {S : Finset (Fin q)}

local notation "read" => P.field.complexEmbedding
local notation "K" => physicalPinChart (controlEmbedding q q)
local notation "site" => (fun _ : Fin 1 => true)
local notation "Code" => Fin (Fintype.card (Fin q) / S.card)
local notation "H" => (Matrix.of fun a b : Fin q => P.field.complexEmbedding (P.block a b))

private theorem classMean_entry (C : MaskedHadamardClassNumbering H S)
    (A : PlacedClassMean R read S) (a b : Fin q) :
    read (A.rectangular.table (controlEmbedding q q a) (controlEmbedding q q b)) =
      read A.scalar⁻¹ * (if (C.column a).1 = (C.column b).1 then (S.card : ℂ)⁻¹ else 0) := by
  let pin := controlEmbedding q q
  have exactTable : A.rectangular.table.map read = read A.scalar⁻¹ • (K * balancedClassMean H S * Kᴴ) := by
    rw [A.rectangular_table C, C.classInclusion_range]
    rfl
  have h := congrFun (congrFun exactTable (pin a)) (pin b)
  have numbered : (K * balancedClassMean H S * Kᴴ) (pin a) (pin b) = balancedClassMean H S a b := by
    have sampled : (K * balancedClassMean H S * Kᴴ).submatrix pin pin = balancedClassMean H S := by
      rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
        Matrix.submatrix_mul _ _ _ id id Function.bijective_id,Matrix.submatrix_id_id,
        ← Matrix.conjTranspose_submatrix,physicalPinChart_read,
        Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
    exact congrFun (congrFun sampled a) b
  rw [Matrix.smul_apply,smul_eq_mul,numbered,C.projection] at h
  exact h

/-- Merging the paid class means is the coordinate product on
the original normalized class chart, up to the class length. -/
theorem PlacedClassMean.table_map_classProduct (C : MaskedHadamardClassNumbering H S)
    (A : PlacedClassMean R read S) :
    let J := K * C.classInclusion
    let G := (A.rectangular : MarkedRectangularOperator R site site 0 0).decoderProduct A.rectangular
    G.table.map read = (read A.scalar⁻¹ ^ 2 * hadamardClassScale S) •
      (J * (coordinateCopy (C := Code))ᴴ * (orderedProductChart J J)ᴴ) := by
  intro J G
  let pin := controlEmbedding q q
  let pair := returnAppendPins pin pin
  let L := C.classInclusion
  let Δ := coordinateCopy (C := Code)
  let α := hadamardClassScale S
  let s := read A.scalar⁻¹
  have square : α * α = (S.card : ℂ)⁻¹ := by rw [hadamardClassScale_mul_self,Fintype.card_coe]
  have copyEntry (a b c : Fin q) :
      (L * Δᴴ * (L ⊗ₖ L)ᴴ) a (b,c) =
        if (C.column a).1 = (C.column b).1 ∧ (C.column a).1 = (C.column c).1 then α^3 else 0 := by
    have inner (i : Code) :
        (Δᴴ * (L ⊗ₖ L)ᴴ) i (b,c) = star (L b i * L c i) := by
      rw [coordinateCopy_adjoint_mul_apply,Matrix.conjTranspose_apply,Matrix.kronecker_apply]
    rw [Matrix.mul_assoc,Matrix.mul_apply,Finset.sum_eq_single (C.column a).1]
    · rw [inner]
      have flip : ((C.column a).1 = (C.column b).1 ∧ (C.column a).1 = (C.column c).1) ↔
          ((C.column b).1 = (C.column a).1 ∧ (C.column c).1 = (C.column a).1) := and_congr eq_comm eq_comm
      simp only [flip]
      by_cases first : (C.column b).1 = (C.column a).1 <;>
        by_cases last : (C.column c).1 = (C.column a).1 <;>
        simp [L,C.classInclusion_apply,first,last,α,hadamardClassScale_adjoint,pow_succ,mul_assoc]
    · intro i _ off
      have zero : L a i = 0 := (C.classInclusion_apply a i).trans (ite_eq_right off.symm)
      rw [zero,zero_mul]
    · simp
  have sampled : (G.table.submatrix pin pair).map read = (s^2 * α) • (L * Δᴴ * (L ⊗ₖ L)ᴴ) := by
    ext a ⟨b,c⟩
    change read (G.table (pin a) (Fin.append (pin b) (pin c))) = _
    rw [show G.table (pin a) (Fin.append (pin b) (pin c)) =
      A.rectangular.table (pin a) (pin b) * A.rectangular.table (pin a) (pin c) from
        decoderProduct_table A.rectangular A.rectangular (pin b) (pin c) (pin a),
      map_mul,classMean_entry C A,classMean_entry C A,Matrix.smul_apply,smul_eq_mul,copyEntry]
    simp only [← square]
    by_cases first : (C.column a).1 = (C.column b).1 <;>
      by_cases last : (C.column a).1 = (C.column c).1 <;> simp [first,last,s] <;> ring
  have full := G.table_map_numberedCode pair pin
    (returnAppendPins_complete pin pin controlEmbedding_complete controlEmbedding_complete)
    controlEmbedding_complete read (L ⊗ₖ L) L ((s^2 * α) • Δᴴ) 1 (by
      rw [map_one,one_smul,Matrix.mul_smul,Matrix.smul_mul]
      exact sampled)
  rw [map_one,one_smul,Matrix.mul_smul,Matrix.smul_mul,
    show physicalPinChart pair * (L ⊗ₖ L) = orderedProductChart J J from
      (orderedProductChart_numbered pin pin L L).symm] at full
  exact full

end SymPlGH.TwoSorted
