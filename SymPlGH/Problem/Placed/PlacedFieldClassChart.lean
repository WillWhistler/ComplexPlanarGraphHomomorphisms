module

public import SymPlGH.Problem.Placed.PlacedFieldReaderPowers

/-!
# A field-class chart from actual finite raw type

Read both required power families from the placed mixed current.
The chart retains exact phases in the original field, its physical
colour classes, and the common class width.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Envelope

open scoped Classical

/-- The field chart records phases relative to a representative
chosen among the physical controls of each class. -/
structure FieldReaderClassChart {C I K : Type*} [Fintype C] [Fintype I] [Field K]
    (conj : K →+* K) (V : C → I → K) (mass : ℕ) where
  width : ℕ
  width_pos : 0 < width
  size : ∀ y, fieldReaderClassSize V y = width
  row : ∀ y p, V y p = fieldReaderPhase conj V mass y *
    V (fieldReaderRepresentative V (fieldReaderClass V y)) p
  unit : ∀ y, fieldReaderPhase conj V mass y * conj (fieldReaderPhase conj V mass y) = 1
  gram : ∀ y z, fieldReaderGram conj V y z =
    if fieldReaderClass V y = fieldReaderClass V z then
      (mass : K) * fieldReaderPhase conj V mass y * conj (fieldReaderPhase conj V mass z)
    else 0

end SymPlGH.Envelope

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {p : Fin 1 → R.PortCurrent}

/-- The literal square Gram and a marked field Gram use the same
finite raw type argument on the charged right cut. -/
theorem nonempty_fieldReaderClassChart_of_rightGram
    (H : MarkedRectangularOperator R rightControl rightControl p p)
    (M : MarkedMirrorPlacement R) (order : 0 < r)
    (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ x, embed (conj x) = star (embed x))
    (edge : ∀ x y, P.block x y ^ (M.period-1) = conj (P.block x y))
    (left : ∀ m x, P.leftFields.get (M.leftLabel m) x = conj (P.leftFields.get m x))
    (right : ∀ m y, P.rightFields.get (M.rightLabel m) y = conj (P.rightFields.get m y))
    {I : Type*} [Fintype I] (V : Fin r → I → P.field.K) (scale : P.field.K) (scaleLive : scale ≠ 0)
    (gramRead : H.table.submatrix (controlEmbedding l r) (controlEmbedding l r) =
      scale • fieldReaderGramMatrix conj V)
    (mass : ℕ) (positive : 0 < mass)
    (squaredNorm : ∀ y, ∑ i, ‖embed (V y i)‖^2 = (mass : ℝ))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour rightControl rightControl)).Finite) :
    Nonempty (FieldReaderClassChart conj V mass) := by
  let _ : CharZero P.field.K := Algebra.charZero_of_charZero ℚ P.field.K
  have serial := finite_serial_powers_of_actual_rightLine H (fieldReaderGramMatrix conj V) scale scaleLive gramRead finite
  have schur := finite_schur_powers_of_actual_rightLine H M conj edge left right (fieldReaderGramMatrix conj V) scale scaleLive
    gramRead mass (Nat.cast_ne_zero.mpr positive.ne') finite
  have split := fieldReaderSquaredGram_zero_or_one_of_finite_powers
    embed conj compatible V mass positive squaredNorm schur
  have size := fieldReaderClassSize_eq_of_finite_serial_powers
    embed conj compatible V mass positive squaredNorm split serial
  have diagonal := fieldReaderGram_diagonal embed conj compatible V mass squaredNorm
  let base : Fin r := ⟨0,order⟩
  exact ⟨{
    width := fieldReaderClassSize V base
    width_pos := fieldReaderClassSize_pos V base
    size := fun y => size y base
    row := fieldReaderPhase_read conj V mass positive diagonal
    unit := fieldReaderPhase_mul_conj conj V mass positive diagonal
    gram := fieldReaderGram_class_eq embed conj compatible V mass positive squaredNorm split }⟩

variable {u : Fin 2 → R.PortCurrent}

/-- Finite raw type for the actual marked right boundary suffices.
The Gram uses the genuine mirror and serial/parallel placements in
the same palette. The scale is the known nonzero reader prefactor. -/
theorem nonempty_fieldReaderClassChart_of_actual
    (F : MarkedRectangularOperator R rightControl leftOutputs p u)
    (M : MarkedMirrorPlacement R) (order : 0 < r)
    (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ x, embed (conj x) = star (embed x))
    (edge : ∀ x y, P.block x y ^ (M.period-1) = conj (P.block x y))
    (left : ∀ m x, P.leftFields.get (M.leftLabel m) x = conj (P.leftFields.get m x))
    (right : ∀ m y, P.rightFields.get (M.rightLabel m) y = conj (P.rightFields.get m y))
    (V : Fin r → Fin l × Fin l → P.field.K) (scalar : P.field.K) (scalarLive : scalar ≠ 0)
    (read : ∀ y p, F.table (outputEmbedding l r p) (controlEmbedding l r y) = scalar * V y p)
    (mass : ℕ) (positive : 0 < mass)
    (squaredNorm : ∀ y, ∑ p, ‖embed (V y p)‖^2 = (mass : ℝ))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour rightControl rightControl)).Finite) :
    Nonempty (FieldReaderClassChart conj V mass) := by
  let H := placedReaderGram F M
  let scale := scalar * conj scalar
  have scaleLive : scale ≠ 0 := mul_ne_zero scalarLive ((map_ne_zero conj).mpr scalarLive)
  have gramRead : H.table.submatrix (controlEmbedding l r) (controlEmbedding l r) =
      scale • fieldReaderGramMatrix conj V :=
    placedReaderGram_table F M embed conj compatible edge left right V scalar read
  exact nonempty_fieldReaderClassChart_of_rightGram H M order embed conj compatible edge left right
    V scale scaleLive gramRead mass positive squaredNorm finite

end SymPlGH.TwoSorted.FieldReaderCycle
