module

public import SymPlGH.Problem.Balanced.BalancedClassProjection
public import SymPlGH.Problem.Masked.MaskedAnnulusRowSpan

/-!
# Number the two class partitions on one Hadamard block

The row classes are indexed by the original mask. The column
classes have that same mask size, so the two numberings use
the same product sizes. The literal mask is one column class.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open Matrix
open scoped Classical Matrix BigOperators ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I]
  {H : Matrix I I ℂ} {S : Finset I}

private def numberUniformFibres {X Y Z : Type} (tag : X → Y)
    (read : ∀ y, {x : X // tag x = y} ≃ Z) : X ≃ Y × Z :=
  (Equiv.sigmaFiberEquiv tag).symm.trans (Equiv.sigmaEquivProdOfEquiv read)

omit [DecidableEq I] in
private theorem class_iff_correlation (classes : Setoid I) (nonempty : S.Nonempty)
    (value : ∀ i j, balancedClassMean H S i j = if classes.r i j then (S.card : ℂ)⁻¹ else 0)
    (i j : I) : classes.r i j ↔ balancedClassCorrelation H S i j = (S.card : ℂ) := by
  let b : ℂ := S.card
  have live : b ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr nonempty).ne'
  have scale : (b⁻¹)^2 * b = b⁻¹ := by
    rw [pow_two,mul_assoc,inv_mul_cancel₀ live,mul_one]
  have read := value i j
  change (b⁻¹)^2 * balancedClassCorrelation H S i j = _ at read
  constructor
  · intro same
    rw [ite_eq_left same] at read
    exact mul_left_cancel₀ (pow_ne_zero 2 (inv_ne_zero live)) (read.trans scale.symm)
  · intro maximal
    by_contra off
    rw [ite_eq_right off,maximal,scale] at read
    exact inv_ne_zero live read

/-- The original row and column indices in the product chart. -/
structure MaskedHadamardClassNumbering (H : Matrix I I ℂ) (S : Finset I) where
  rowChart : MaskedRadialRowChart H S
  row : I ≃ Fin (Fintype.card I / S.card) × S
  column : I ≃ Fin (Fintype.card I / S.card) × S
  anchor : S
  referenceClass : Fin (Fintype.card I / S.card)
  rowClass : ∀ a, (row a).2 = rowChart.index (maskedRadialRowClassOf H S a)
  maskClass : ∀ j, (column j).1 = referenceClass ↔ j ∈ S
  projection : ∀ i j, balancedClassMean H S i j =
    if (column i).1 = (column j).1 then (S.card : ℂ)⁻¹ else 0
  ratio : ∀ a i j, (column i).1 = (column j).1 →
    H a i * star (H a j) =
      H (MaskedRadialRowChart.representative (H := H) (S := S) a) i *
        star (H (MaskedRadialRowChart.representative (H := H) (S := S) a) j)

/-- Uniform class widths give literal product coordinates on both
shores, with a designated class equal to the mask. -/
theorem nonempty_maskedHadamardClassNumbering (hadamard : H.IsHadamard) (nonempty : S.Nonempty)
    (C : MaskedRadialRowChart H S) (support : BalancedClassSupport H S) :
    Nonempty (MaskedHadamardClassNumbering H S) := by
  let w := Fintype.card I / S.card
  let L (a : I) := C.index (maskedRadialRowClassOf H S a)
  have rowSizes (c : S) : Fintype.card {a : I // L a = c} = w := by
    let e : {a : I // L a = c} ≃ {a : I // maskedRadialRowClassOf H S a = C.index.symm c} :=
      Equiv.subtypeEquivRight (fun a => by
        change C.index (maskedRadialRowClassOf H S a) = c ↔ _
        rw [← C.index.injective.eq_iff,Equiv.apply_symm_apply])
    exact (Fintype.card_congr e).trans (C.size (C.index.symm c))
  let rowNames (c : S) : {a : I // L a = c} ≃ Fin w :=
    Fintype.equivOfCardEq ((rowSizes c).trans (Fintype.card_fin w).symm)
  let row := (numberUniformFibres L rowNames).trans (Equiv.prodComm S (Fin w))
  obtain ⟨classes,sizes,entry⟩ := balancedClassMean_uniformClasses H hadamard S nonempty
    support.projection.isIdempotentElem
  let J := Quotient classes
  let U : I → J := Quotient.mk classes
  let _ : Fintype J := Fintype.ofSurjective U Quotient.mk_surjective
  have columnSizes (c : J) : Fintype.card {a : I // U a = c} = S.card := by
    let r : I := Quotient.out c
    have rep : U r = c := Quotient.out_eq c
    let e : {a : I // U a = c} ≃ SymPlGH.Core.matrixAverageClass classes r :=
      Equiv.subtypeEquivRight (fun a => by
        rw [SymPlGH.Core.mem_matrixAverageClass,← rep]
        exact ⟨fun h => classes.symm (Quotient.exact h),
          fun h => Quotient.sound (classes.symm h)⟩)
    exact (Fintype.card_congr e).trans ((Fintype.card_coe _).trans (sizes r))
  let columnNames (c : J) : {a : I // U a = c} ≃ S :=
    Fintype.equivOfCardEq ((columnSizes c).trans (Fintype.card_coe S).symm)
  let divided := numberUniformFibres U columnNames
  have rowOrder : Fintype.card I = w * S.card := by
    simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using Fintype.card_congr row
  have colOrder : Fintype.card I = Fintype.card J * S.card := by
    simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_congr divided
  let number : J ≃ Fin w := Fintype.equivOfCardEq
    ((Nat.mul_right_cancel (Finset.card_pos.mpr nonempty) (colOrder.symm.trans rowOrder)).trans
      (Fintype.card_fin w).symm)
  let column := divided.trans (number.prodCongr (Equiv.refl S))
  have same (i j : I) : (column i).1 = (column j).1 ↔ classes.r i j := by
    change number (U i) = number (U j) ↔ _
    exact number.injective.eq_iff.trans Quotient.eq
  obtain ⟨j₀,inMask⟩ := nonempty
  have classOfMask : S = SymPlGH.Core.matrixAverageClass classes j₀ := by
    apply Finset.eq_of_subset_of_card_le _ (le_of_eq (sizes j₀))
    intro j active
    exact (SymPlGH.Core.mem_matrixAverageClass classes).mpr ((class_iff_correlation classes ⟨j₀,inMask⟩ entry j₀ j).mpr
      (C.classCorrelation_eq_card_of_mem_mask hadamard ⟨j₀,inMask⟩ ⟨j,active⟩))
  refine ⟨⟨C,row,column,⟨j₀,inMask⟩,(column j₀).1,fun _ => rfl,?_,?_,?_⟩⟩
  · intro j
    rw [same,classOfMask,SymPlGH.Core.mem_matrixAverageClass]
    exact ⟨classes.symm,classes.symm⟩
  · intro i j
    simpa only [same i j] using entry i j
  · intro a i j matched
    have h := (class_iff_correlation classes ⟨j₀,inMask⟩ entry i j).mp ((same i j).mp matched)
    exact (C.classCorrelation_eq_card_iff_constantRatio hadamard ⟨j₀,inMask⟩ i j).mp h a

end SymPlGH.TwoSorted
