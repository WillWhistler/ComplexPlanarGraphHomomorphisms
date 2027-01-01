module

public import SymPlGH.Core.GradedRightCarryChart
public import SymPlGH.Problem.Marked.MarkedDecoderProduct
public import SymPlGH.Problem.Numbered.NumberedCarrierPassage

/-!
# The original product on a neutral class chart

The shared output of the two projectors is the original colour.
Coordinate multiplication gives the class product with its
chart factor. The two projector coefficients stay in the field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.CopyPartition
open scoped Matrix Classical Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

local notation "Colour" => Fin l ⊕ Fin r

omit [Fintype J] in
private theorem classFusion_eq_product :
    rightCarryFusion (id : J → J) (fun _ => (1 : ℂ)) = (coordinateCopy (C := J))ᴴ := by
  ext j ⟨a,b⟩
  by_cases left : a = j <;> by_cases right : b = j <;>
    simp [rightCarryFusion,coordinateCopy,left,right]

omit [Fintype J] [DecidableEq J] in
private theorem numberedSandwich (pin : I ↪ (Fin 1 → Colour))
    (M : Matrix I I ℂ) (y x : I) :
    (physicalPinChart pin * M * (physicalPinChart pin)ᴴ) (pin y) (pin x) = M y x := by
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,physicalPinChart,pin.injective.eq_iff,ite_mul,mul_ite]

omit [Fintype J] [DecidableEq J] in
private theorem diagonalProduct_entry {X : Type} (A : Matrix (I × I) X ℂ) (y : I) (x : X) :
    ((coordinateCopy (C := I))ᴴ * A) y x = A (y,y) x := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (y,y)]
  · simp [coordinateCopy]
  · intro p _ off
    simp [coordinateCopy,off]
  · simp

/-- The actual class product uses the neutral projector at each
input and pays the two original projector scales. -/
theorem table_map_neutralClassProduct
    {side : Bool} (Q : MarkedRectangularOperator R (fun _ : Fin 1 => side) (fun _ : Fin 1 => side) 0 0)
    (pin : I ↪ (Fin 1 → Colour))
    (complete : ∀ x, (∀ i, shoreSide (x i) = side) → x ∈ Set.range pin)
    (embed : P.field.K →+* ℂ) (q : P.field.K)
    (label : I → J) (width : ℕ)
    (readQ :
      let V := phasedClassChart label width (fun _ => (1 : ℂ))
      let D := physicalPinChart pin * V
      Q.table.map embed = embed q • (D * Dᴴ)) :
    let V := phasedClassChart label width (fun _ => (1 : ℂ))
    let D := physicalPinChart pin * V
    (Q.decoderProduct Q).table.map embed = embed (q*q) •
      (D * ((balancedCopyScale width)⁻¹ • (coordinateCopy (C := J))ᴴ) *
        (orderedProductChart D D)ᴴ) := by
  intro V D
  let H := physicalPinChart pin
  let pair := returnAppendPins pin pin
  let μ := (coordinateCopy (C := I))ᴴ
  have point (y x : I) : embed (Q.table (pin y) (pin x)) = embed q * (V*Vᴴ) y x := by
    have h := congrFun (congrFun readQ (pin y)) (pin x)
    change embed (Q.table (pin y) (pin x)) =
      embed q * ((H * V) * (H * V)ᴴ) (pin y) (pin x) at h
    have factor : (H * V) * (H * V)ᴴ = H * (V * Vᴴ) * Hᴴ := by
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rwa [factor,numberedSandwich] at h
  have raw : ((Q.decoderProduct Q).table.submatrix pin pair).map embed =
      embed (q*q) • (μ * ((V * Vᴴ) ⊗ₖ (V * Vᴴ))) := by
    ext y ⟨x,z⟩
    change embed ((Q.decoderProduct Q).table (pin y) (Fin.append (pin x) (pin z))) = _
    rw [decoderProduct_table,map_mul,point,point,Matrix.smul_apply,smul_eq_mul,
      diagonalProduct_entry,Matrix.kronecker_apply,map_mul]
    ring
  have multiplied : μ * (V ⊗ₖ V) = (balancedCopyScale width)⁻¹ •
      (V * (coordinateCopy (C := J))ᴴ) := by
    simpa only [Function.id_comp,classFusion_eq_product] using
      coordinateProduct_phasedClassCharts label (id : J → J) width width
        (fun _ => 1) (fun _ => 1) (fun _ => 1) (by simp)
  have numbered : ((Q.decoderProduct Q).table.submatrix pin pair).map embed =
      embed (q*q) • (V * ((balancedCopyScale width)⁻¹ • (coordinateCopy (C := J))ᴴ) * (V ⊗ₖ V)ᴴ) := by
    rw [raw,Matrix.mul_kronecker_mul,← Matrix.mul_assoc,multiplied,Matrix.conjTranspose_kronecker,
      Matrix.mul_smul]
  change _ = embed (q*q) • ((H*V) * _ * (orderedProductChart (H*V) (H*V))ᴴ)
  rw [orderedProductChart_numbered pin pin V V]
  exact (Q.decoderProduct Q).table_map_numberedCode pair pin
    (returnAppendPins_complete pin pin complete complete) complete embed (V ⊗ₖ V) V _ _ numbered

end SymPlGH.TwoSorted.MarkedRectangularOperator
