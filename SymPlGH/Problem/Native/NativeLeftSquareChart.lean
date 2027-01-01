module

public import SymPlGH.Problem.Marked.MarkedShoreSwap
public import SymPlGH.Problem.Native.NativeSquareSourceCompression

/-!
# The positive left square-current charts

Shore exchange gives the same square classes in the original
left numbering. Coefficient conjugation converts the inverse
right chart at the exchanged cut to the positive left chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)

/-- The actual left two-port finite raw type gives the class
chart of the original row square, keeping the old numbering. -/
theorem nonempty_leftSquareClassChart_of_frt (M : MarkedMirrorPlacement R) (order : 0 < q)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, P.block x y ^ (M.period-1) = conj (P.block x y))
    (left : ∀ m x, P.leftFields.get (M.leftLabel m) x = conj (P.leftFields.get m x))
    (right : ∀ m y, P.rightFields.get (M.rightLabel m) y = conj (P.rightFields.get m y))
    (unit : ∀ x y, ‖embed (P.block x y)‖ = 1)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour (fun _ : Fin 1 => false) (fun _ : Fin 1 => false))).Finite) :
    Nonempty (FieldReaderClassChart conj (leftSquareRows P) q) := by
  have swappedFinite := ResidueBoundaryGadget.finite_rays_transpose R _ (operatorContour rightControl rightControl)
    (by intro i; fin_cases i <;> rfl) finite
  exact nonempty_squareClassChart_of_frt M.swapShores order order embed conj compatible
    (fun x y => edge y x) right left (fun x y => unit y x) swappedFinite

variable (chart : FieldReaderClassChart conj (leftSquareRows P) q)

/-- The normalized positive left class at charge `2 * k`. -/
def leftSquareCarrierChart (k : ℕ) : Matrix (Fin q) (FieldReaderClass (leftSquareRows P)) ℂ :=
  classDecoder (fieldReaderClass (leftSquareRows P)) (fun y =>
    (Real.sqrt (chart.width : ℝ) : ℂ)⁻¹ * (embed (fieldReaderPhase conj (leftSquareRows P) q y))^k)

/-- The fundamental positive chart has the source's original
left phase and class labels. -/
theorem leftSquareCarrierChart_one : leftSquareCarrierChart embed conj chart 1 = fieldClassInclusion chart embed := by
  ext y a
  simp only [leftSquareCarrierChart,fieldClassInclusion,classDecoder,pow_one]

/-- Conjugating the occupied inverse chart of the exchanged
shore recovers the positive chart in place. -/
theorem mapStar_transpose_inverseSquareCarrierChart
    (compatible : ∀ z, embed (conj z) = star (embed z)) (k : ℕ) :
    (inverseSquareCarrierChart (P := P.transpose) embed conj chart k).map (starRingEnd ℂ) =
      leftSquareCarrierChart embed conj chart k := by
  have real : star (Real.sqrt (chart.width : ℝ) : ℂ) = (Real.sqrt (chart.width : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  ext y a
  change star (inverseSquareCarrierChart (P := P.transpose) embed conj chart k y a) =
    leftSquareCarrierChart embed conj chart k y a
  have phase (x : Fin q) : embed (inverseSquareClassPhase (P := P.transpose) conj k x) =
      star ((embed (fieldReaderPhase conj (leftSquareRows P) q x))^k) := by
    change embed (conj ((fieldReaderPhase conj (leftSquareRows P) q x)^k)) = _
    rw [compatible,map_pow]
  by_cases same : fieldReaderClass (leftSquareRows P) y = a
  · have transposed : fieldReaderClass (rightSquareRows P.transpose) y = a := same
    simp only [inverseSquareCarrierChart,leftSquareCarrierChart,classDecoder,ite_eq_left transposed,ite_eq_left same,
      star_mul,star_inv₀,real,mul_comm]
    have read := congrArg star (phase y)
    rw [star_star] at read
    exact congrArg ((Real.sqrt (chart.width : ℝ) : ℂ)⁻¹ * ·) read
  · have transposed : fieldReaderClass (rightSquareRows P.transpose) y ≠ a := same
    simp only [inverseSquareCarrierChart,leftSquareCarrierChart,classDecoder,ite_eq_right transposed,ite_eq_right same,
      star_zero]

/-- The ordered left class coordinates are orthonormal at any
positive or neutral charge representative. -/
theorem leftSquareCarrierChart_isometry
    (compatible : ∀ z, embed (conj z) = star (embed z)) (k : ℕ) :
    (leftSquareCarrierChart embed conj chart k)ᴴ * leftSquareCarrierChart embed conj chart k = 1 := by
  apply fieldClassInclusion_weights_isometry chart
  intro y
  have unit := congrArg embed (chart.unit y)
  rw [map_mul,compatible,map_one] at unit
  rw [star_pow,← mul_pow,unit,one_pow]

end SymPlGH.TwoSorted.FieldReaderCycle
