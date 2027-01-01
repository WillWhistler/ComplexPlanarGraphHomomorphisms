module

public import SymPlGH.Problem.Masked.MaskedClassInclusion
public import SymPlGH.Core.HadamardClassIncidencePassage
public import SymPlGH.Problem.Native.NativePhysicalHostChart
public import SymPlGH.Problem.Placed.PlacedFineClassProjection
public import SymPlGH.Problem.Native.NativeSquareClassGram

/-!
# The complete physical table of the fine projection

The fine inclusion is the uniform indicator of each row class.
Its placed projection acts on the occupied original left chart and
vanishes on assignments of the other shore.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (leftColourEmbedding leftColourEmbedding_complete)
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {S : Finset (Fin q)}

local notation "read" => P.field.complexEmbedding
local notation "H" => (Matrix.of fun a b : Fin q => P.field.complexEmbedding (P.block a b))
local notation "Code" => Fin (Fintype.card (Fin q) / S.card)
local notation "L" => physicalPinChart (leftColourEmbedding q q)
abbrev PlacedFineProjectionTable.site : Fin 1 → Bool := fun _ => false
open PlacedFineProjectionTable

namespace MaskedHadamardClassNumbering

/-- Include the fine rows as normalized constant vectors on their classes. -/
def fineInclusion (C : MaskedHadamardClassNumbering H S) : Matrix (Fin q) S ℂ :=
  (hadamardClassIncidence : Matrix (Code × S) S ℂ).submatrix C.row (Equiv.refl _)

/-- The fine inclusion is an isometry. -/
theorem fineInclusion_isometry (C : MaskedHadamardClassNumbering H S) :
    C.fineInclusionᴴ * C.fineInclusion = 1 := by
  let _ : Nonempty Code := ⟨C.referenceClass⟩
  unfold fineInclusion
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    hadamardClassIncidence_isometry,Matrix.submatrix_one_equiv]

/-- In the original row numbering the projection is constant on
pairs in the same fine class and zero elsewhere. -/
theorem fineInclusion_range (C : MaskedHadamardClassNumbering H S) (a b : Fin q) :
    (C.fineInclusion * C.fineInclusionᴴ) a b =
      if (C.row a).2 = (C.row b).2 then (Fintype.card Code : ℂ)⁻¹ else 0 := by
  have entry (i : Fin q) (j : S) :
      C.fineInclusion i j = if (C.row i).2 = j then hadamardClassScale Code else 0 := rfl
  have mate (i : Fin q) (j : S) :
      C.fineInclusionᴴ j i = if (C.row i).2 = j then hadamardClassScale Code else 0 := by
    rw [Matrix.conjTranspose_apply,entry]
    split <;> simp only [hadamardClassScale_adjoint,star_zero]
  rw [Matrix.mul_apply,Finset.sum_eq_single (C.row a).2]
  · rw [entry,mate,ite_eq_left rfl]
    by_cases same : (C.row a).2 = (C.row b).2
    · rw [ite_eq_left same, ite_eq_left same.symm, hadamardClassScale_mul_self]
    · rw [ite_eq_right same, ite_eq_right (Ne.symm same), mul_zero]
  · intro j _ other
    rw [entry,ite_eq_right (Ne.symm other),zero_mul]
  · simp

/-- If the original fine classes refine the opposite outer
classes, their placed projector fixes the entire outer chart. -/
theorem fineInclusion_fixes_classInclusion (C : MaskedHadamardClassNumbering H S)
    {H' : Matrix (Fin q) (Fin q) ℂ} {T : Finset (Fin q)}
    (B : MaskedHadamardClassNumbering H' T)
    (refines : ∀ a b, (C.row a).2 = (C.row b).2 → (B.column a).1 = (B.column b).1) :
    C.fineInclusion * C.fineInclusionᴴ * B.classInclusion = B.classInclusion := by
  let d := hadamardClassScale Code
  let _ : Nonempty Code := ⟨C.referenceClass⟩
  have live : d ≠ 0 := by
    intro zero
    have square : d*d = (Fintype.card Code : ℂ)⁻¹ := hadamardClassScale_mul_self
    rw [zero,zero_mul] at square
    exact inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) square.symm
  let V : Matrix S (Fin (Fintype.card (Fin q) / T.card)) ℂ :=
    Matrix.of fun i j => d⁻¹ * B.classInclusion (C.row.symm (C.referenceClass,i)) j
  have factor : C.fineInclusion * V = B.classInclusion := by
    ext a j
    have entry (i : S) : C.fineInclusion a i = if (C.row a).2 = i then d else 0 := rfl
    rw [Matrix.mul_apply]
    simp only [entry,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    have same := refines a (C.row.symm (C.referenceClass,(C.row a).2)) (by rw [C.row.apply_symm_apply])
    change d * (d⁻¹ * B.classInclusion (C.row.symm (C.referenceClass,(C.row a).2)) j) =
      B.classInclusion a j
    rw [← mul_assoc,mul_inv_cancel₀ live,one_mul,B.classInclusion_apply,B.classInclusion_apply,same]
  calc
    _ = C.fineInclusion * (C.fineInclusionᴴ * (C.fineInclusion * V)) := by
      rw [factor,Matrix.mul_assoc]
    _ = _ := by rw [← Matrix.mul_assoc C.fineInclusionᴴ, C.fineInclusion_isometry, Matrix.one_mul, factor]

end MaskedHadamardClassNumbering

namespace PlacedFineClassProjection

/-- Read the placed fine projection as a neutral operator at the left cut. -/
def rectangular {C : MaskedHadamardClassNumbering H S} (T : PlacedFineClassProjection R C) :
    MarkedRectangularOperator R site site 0 0 where
  gadget := T.gadget
  entry i := by
    rw [Pi.zero_apply,add_zero]
    simpa only [operatorContour,Fin.append_left,Function.comp_apply] using T.neutral (Fin.castAdd 1 i.rev)
  exit i := by
    rw [Pi.zero_apply,sub_zero]
    simpa only [operatorContour,Fin.append_right] using T.neutral (Fin.natAdd 1 i)

/-- The occupied fine chart has the exact original field scale. -/
theorem rectangular_table {C : MaskedHadamardClassNumbering H S} (T : PlacedFineClassProjection R C) :
    T.rectangular.table.map read = read (T.scalar⁻¹) • ((L * C.fineInclusion) * (L * C.fineInclusion)ᴴ) := by
  have table := T.rectangular.table_map_numberedSupport (leftColourEmbedding q q) (leftColourEmbedding q q)
    leftColourEmbedding_complete leftColourEmbedding_complete read (C.fineInclusion * C.fineInclusionᴴ) T.scalar⁻¹
  have exactRead : (T.rectangular.table.submatrix (leftColourEmbedding q q) (leftColourEmbedding q q)).map read =
      read (T.scalar⁻¹) • (C.fineInclusion * C.fineInclusionᴴ) := by
    ext a b
    have entry := T.readback b a
    change read (T.gadget.tensor (operatorContour (fun _ => .inl b) (fun _ => .inl a))) =
      read (T.scalar⁻¹) * (C.fineInclusion * C.fineInclusionᴴ) a b
    have symmetric : (C.fineInclusion * C.fineInclusionᴴ) a b =
        if (C.row b).2 = (C.row a).2 then (Fintype.card Code : ℂ)⁻¹ else 0 := by
      rw [C.fineInclusion_range]
      simp only [eq_comm]
    rw [symmetric,← entry,← map_mul,inv_mul_cancel_left₀ T.scalarLive]
  rw [table exactRead,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end PlacedFineClassProjection
end SymPlGH.TwoSorted
