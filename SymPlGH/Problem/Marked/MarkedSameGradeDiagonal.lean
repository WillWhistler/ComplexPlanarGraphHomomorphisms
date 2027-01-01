module

public import SymPlGH.Core.CopyExchangeProjection
public import SymPlGH.Problem.Marked.MarkedDecoderProduct
public import SymPlGH.Problem.Numbered.NumberedCarrierPassage

/-!
# The physical diagonal of two equal carrier grades

Identifying the output of two equality wires adds their currents.
Their exact placed adjoint splits the common site. The composite
is the diagonal projection on the original pair of numbered sites.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.CopyPartition Matrix
open scoped Classical Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool} {d : R.PortCurrent}
local notation "Colour" => Fin l ⊕ Fin r
local notation "Site" => (fun _ : Fin 1 => side)
local notation "Current[" c "]" => (fun _ : Fin 1 => c)

/-- The common output of two equality wires reads the literal
coordinate COPY merge on their occupied numbered cuts. -/
theorem table_map_mergeCarrierWires {e : R.PortCurrent} {X : Type} [Fintype X] [DecidableEq X]
    (wire : MarkedRectangularOperator R Site Site Current[d] Current[d])
    (other : MarkedRectangularOperator R Site Site Current[e] Current[e])
    (embed : P.field.K →+* ℂ) (pins : X ↪ (Fin 1 → Colour))
    (complete : ∀ x, (∀ i, shoreSide (x i) = side) → x ∈ Set.range pins)
    (w v : P.field.K)
    (readWire : ∀ a b, wire.table (pins a) (pins b) = if a = b then w else 0)
    (readOther : ∀ a b, other.table (pins a) (pins b) = if a = b then v else 0) :
    let K := physicalPinChart pins
    (wire.mergeMarkedOutputs other).table.map embed =
      embed (w*v) • (K * (coordinateCopy (C := X))ᴴ * (orderedProductChart K K)ᴴ) := by
  let B := returnAppendPins pins pins
  let merge := wire.mergeMarkedOutputs other
  have readMerge : (merge.table.submatrix pins B).map embed = embed (w*v) • (coordinateCopy (C := X))ᴴ := by
    ext a ⟨b,c⟩
    change embed (merge.table (pins a) (Fin.append (pins b) (pins c))) =
      embed (w*v) * star (coordinateCopy (C := X) (b,c) a)
    rw [show merge.table (pins a) (Fin.append (pins b) (pins c)) =
      wire.table (pins a) (pins b) * other.table (pins a) (pins c) from
        table_mergeMarkedOutputs wire other (pins b) (pins c) (pins a), readWire,readOther]
    by_cases first : a = b
    · subst b
      by_cases second : a = c
      · subst c
        simp [coordinateCopy]
      · simp [second,Ne.symm second,coordinateCopy]
    · simp [first,Ne.symm first,coordinateCopy]
  change merge.table.map embed = embed (w*v) •
    (physicalPinChart pins * (coordinateCopy (C := X))ᴴ *
      (orderedProductChart (physicalPinChart pins) (physicalPinChart pins))ᴴ)
  rw [← physicalPinChart_returnAppendPins]
  exact merge.table_map_numberedSupport B pins (returnAppendPins_complete pins pins complete complete)
    complete embed _ (w*v) readMerge

/-- The common output of two equality wires reads the literal
coordinate COPY merge on their occupied numbered cuts. -/
theorem table_map_mergeSameGrade {X : Type} [Fintype X] [DecidableEq X]
    (wire : MarkedRectangularOperator R Site Site Current[d] Current[d])
    (embed : P.field.K →+* ℂ) (pins : X ↪ (Fin 1 → Colour))
    (complete : ∀ x, (∀ i, shoreSide (x i) = side) → x ∈ Set.range pins)
    (w : P.field.K)
    (readWire : ∀ a b, wire.table (pins a) (pins b) = if a = b then w else 0) :
    let K := physicalPinChart pins
    (wire.mergeMarkedOutputs wire).table.map embed =
      embed (w^2) • (K * (coordinateCopy (C := X))ᴴ * (orderedProductChart K K)ᴴ) := by
  simpa only [pow_two] using table_map_mergeCarrierWires wire wire embed pins complete w w readWire readWire

/-- Glue the merge to its exact placed adjoint. Both carrier pairs
retain the same charge and the common colour is projected onto
the original diagonal. -/
def placedSameGradeDiagonal (wire : MarkedRectangularOperator R Site Site Current[d] Current[d])
    (M : MarkedMirrorPlacement R) :
    MarkedRectangularOperator R (Fin.append Site Site) (Fin.append Site Site)
      (Fin.append Current[d] Current[d]) (Fin.append Current[d] Current[d]) :=
  (wire.mergeMarkedOutputs wire).series ((wire.mergeMarkedOutputs wire).adjoint M)

/-- The full projection has the exact product of the merge scale
and its embedded complex conjugate. It is read at the original
same-charge pair of ports. -/
theorem table_map_placedSameGradeDiagonal {X : Type} [Fintype X] [DecidableEq X]
    (wire : MarkedRectangularOperator R Site Site Current[d] Current[d])
    (M : MarkedMirrorPlacement R) (embed : P.field.K →+* ℂ)
    (edge : ∀ x y, embed (P.block x y ^ (M.period-1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (M.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m y, embed (P.rightFields.get (M.rightLabel m) y) = star (embed (P.rightFields.get m y)))
    (pins : X ↪ (Fin 1 → Colour))
    (complete : ∀ x, (∀ i, shoreSide (x i) = side) → x ∈ Set.range pins)
    (w : P.field.K) (readWire : ∀ a b, wire.table (pins a) (pins b) = if a = b then w else 0) :
    let K := physicalPinChart pins
    let B := orderedProductChart K K
    (wire.placedSameGradeDiagonal M).table.map embed =
      (star (embed (w^2)) * embed (w^2)) • (B * (pairProjection (C := X)) * Bᴴ) := by
  let K := physicalPinChart pins
  let B := orderedProductChart K K
  let D := coordinateCopy (C := X)
  have readMerge : (wire.mergeMarkedOutputs wire).table.map embed = embed (w^2) • (K * Dᴴ * Bᴴ) :=
    table_map_mergeSameGrade wire embed pins complete w readWire
  have iso := physicalPinChart_isometry pins
  change (wire.placedSameGradeDiagonal M).table.map embed =
    (star (embed (w^2)) * embed (w^2)) • (B * (pairProjection (C := X)) * Bᴴ)
  rw [placedSameGradeDiagonal,table_map_series,table_map_adjoint _ M embed edge left right,readMerge]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have combine : (B * D * Kᴴ) * (K * Dᴴ * Bᴴ) = B * (pairProjection (C := X)) * Bᴴ := by
    calc
      _ = B * (D * ((Kᴴ * K) * (Dᴴ * Bᴴ))) := by simp only [Matrix.mul_assoc]
      _ = B * (D * (Dᴴ * Bᴴ)) := by rw [show Kᴴ*K = 1 from iso,Matrix.one_mul]
      _ = _ := by
        rw [← Matrix.mul_assoc D,show D * Dᴴ = (pairProjection (C := X)) from coordinateCopy_mul_adjoint]
        exact (Matrix.mul_assoc B (pairProjection (C := X)) Bᴴ).symm
  simpa only [Matrix.mul_assoc, mul_comm (embed (w^2)) (star (embed (w^2)))] using congrArg (fun A => (star (embed (w^2)) * embed (w^2)) • A) combine

end SymPlGH.TwoSorted.MarkedRectangularOperator
