module

public import SymPlGH.Problem.Odd.OddDerivativeCubeTiedGauge
public import SymPlGH.Problem.Odd.OddDerivativeCubeRead

/-!
# Signed mark and terminal gauges in the mixed cube

The private vertex data include their actual signed degree powers.
After absorbing those powers, the two unmarked terminal colours
retain the stated unit gauge factors.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.DerivativeCube.Tied

open SymPlGH.TwoSorted.StarCube (Corner Axis evenCorner)
open scoped Classical BigOperators ComplexConjugate

variable {l r : ℕ} {P : Presentation l r}

/-- The two unmarked corner gauges after the selected degree stamp. -/
def terminalGauge {C : Type*} (gauge : C → ℂ) (stamp : ℕ) (x y : C) : ℂ :=
  gauge x ^ stamp * (gauge y ^ stamp)⁻¹

/-- If every gauge value has modulus one, so does every terminal gauge value. -/
theorem norm_terminalGauge {C : Type*} (gauge : C → ℂ) (stamp : ℕ)
    (unit : ∀ x, ‖gauge x‖ = 1) (x y : C) : ‖terminalGauge gauge stamp x y‖ = 1 := by
  simp [terminalGauge,norm_pow,unit]

/-- Exact compensated mark product, with actual physical degree
powers and precisely the two original terminal pins. -/
theorem gauged_cornerWeights (embed : P.field.K →+* ℂ)
    (period : ℕ) (periodPos : 0 < period) (mark : Axis → ℕ) (count : ℕ) (tieBound : count ≤ period)
    (stamp : ℕ) (positive : (∑ a, mark a) ≡ stamp [MOD period])
    (negative : (∑ a, (period - mark a)) + stamp ≡ 0 [MOD period])
    (gauge : Fin r → ℂ) (root : ∀ j, gauge j ^ period = 1)
    (pos neg : List (Fin P.rightFields.length)) (f : Fin r → ℂ)
    (posRead : ∀ j, embed ((pos.map fun i => P.rightFields.get i j).prod) * gauge j ^ stamp = f j)
    (negRead : ∀ j, embed ((neg.map fun i => P.rightFields.get i j).prod) * (gauge j ^ stamp)⁻¹ = conj (f j))
    (y : Corner → Fin r) (colour : Fin 2 → Fin r) :
    (∏ c : Corner, gauge (y c) ^ (DerivativeCube.plane period mark).val.rightDegree c) *
      (∏ c : Corner, embed (pinnedMarkWeight P.rightFields.get
        (DerivativeCube.cornerMarks pos neg c) (DerivativeCube.pinCorners colour c) (y c))) =
      if y 0 = colour 0 ∧ y 4 = colour 1 then
        terminalGauge gauge stamp (colour 0) (colour 1) * signedCornerField f y else 0 := by
  let bare (j : Fin r) := embed ((pos.map fun i => P.rightFields.get i j).prod)
  let power (j : Fin r) := gauge j ^ stamp
  have unit (j : Fin r) : ‖power j‖ = 1 := by
    simp only [power,norm_pow,Complex.norm_eq_one_of_pow_eq_one (root j) periodPos.ne',one_pow]
  have invConj (j : Fin r) : (power j)⁻¹ = conj (power j) := Complex.inv_eq_conj (unit j)
  have negBare (j : Fin r) : embed ((neg.map fun i => P.rightFields.get i j).prod) = conj (bare j) := by
    have live : power j ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; exact one_ne_zero)
    apply mul_right_cancel₀ (inv_ne_zero live)
    change _ * (power j)⁻¹ = _
    rw [show _ * (power j)⁻¹ = conj (f j) from negRead j,← posRead j,map_mul]
    exact congrArg (conj (bare j) * ·) (invConj j).symm
  have marked := DerivativeCube.mapped_corner_weights (P := P) embed id bare colour pos neg
    (fun j => rfl) negBare y
  simp only [Function.id_comp] at marked
  rw [marked]
  by_cases pin : y 0 = colour 0 ∧ y 4 = colour 1
  · simp only [ite_eq_left pin]
    have signed (c : Corner) : gauge (y c) ^ (DerivativeCube.plane period mark).val.rightDegree c =
        if evenCorner c then power (y c) else (power (y c))⁻¹ :=
      (cornerGauge_pow_eq_untied period mark count tieBound (root (y c)) c).symm.trans
        (cornerGauge_pow_eq_signed period periodPos mark count tieBound stamp positive negative (root (y c)) c)
    simp only [signed,DerivativeCube.prod_corner_terms,
      show evenCorner (0 : Corner) = true by decide,show evenCorner (1 : Corner) = false by decide,
      show evenCorner (2 : Corner) = false by decide,show evenCorner (3 : Corner) = true by decide,
      show evenCorner (4 : Corner) = false by decide,show evenCorner (5 : Corner) = true by decide,
      show evenCorner (6 : Corner) = true by decide,show evenCorner (7 : Corner) = false by decide,
      ite_true,Bool.false_eq_true,ite_false]
    rw [terminalGauge,← pin.1,← pin.2]
    have markedPowered (j : Fin r) : bare j * power j = f j := posRead j
    simp only [signedCornerField,← markedPowered,map_mul,← invConj]
    change _ = power (y 0) * (power (y 4))⁻¹ * _
    ring
  · simp only [ite_eq_right pin,mul_zero]

end SymPlGH.TwoSorted.DerivativeCube.Tied
