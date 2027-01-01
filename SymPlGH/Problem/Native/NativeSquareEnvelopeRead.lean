module

public import SymPlGH.Problem.ChargedClassFanRead
public import SymPlGH.Problem.Marked.MarkedChargedLineFan
public import SymPlGH.Problem.Native.NativeInverseSquareProjector

/-!
# The native right square-carrier envelope read

The ordered outputs are fundamental right square carriers.
The input is the inverse square carrier at their total charge.
A conjugated input projector closes each class phase locally
at the shared vertex of the charged fan.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
  (chart : FieldReaderClassChart conj (rightSquareRows P) l)
  [Fintype (FieldReaderClass (rightSquareRows P))]

local notation "Class" => FieldReaderClass (rightSquareRows P)
local notation "classOf" => fieldReaderClass (rightSquareRows P)
local notation "invRoot" => (Real.sqrt (chart.width : ℝ) : ℂ)⁻¹
local notation "rightPins" => controlEmbedding l r

/-- The normalized occupied inverse square carrier, with its
literal right-shore class numbering. -/
def inverseSquareCarrierChart (n : ℕ) : Matrix (Fin r) Class ℂ :=
  classDecoder classOf (fun y => invRoot * embed (inverseSquareClassPhase conj n y))

omit [Fintype Class] in
private theorem table_rightLine_zero_of_leftInput {p q : Fin 1 → R.PortCurrent}
    (G : MarkedRectangularOperator R rightControl rightControl p q) (out : Fin 1 → Fin l ⊕ Fin r)
    (x : Fin l) : G.table out (fun _ => Sum.inl x) = 0 := by
  change G.gadget.tensor (operatorContour (fun _ : Fin 1 => Sum.inl x) out) = _
  rw [ResidueBoundaryGadget.tensor,ite_eq_right]
  intro legal
  have wrong := legal (0 : Fin 2)
  change false = true at wrong
  cases wrong

omit [Fintype Class] in
private theorem inverseSquareCarrierChart_phasePowers (m : ℕ) :
    inverseSquareCarrierChart embed conj chart m =
      classDecoder classOf (fun y => invRoot * (embed (inverseSquareClassPhase conj 1 y))^m) := by
  ext y a
  simp only [inverseSquareCarrierChart,classDecoder,inverseSquareClassPhase,pow_one,map_pow]

/-- The occupied input class includes isometrically into every
positive ordered word of the fundamental carrier. Its native fan
reads the inclusion multiplied by the supplied arm scalars and
the fixed normalization power of the class width. -/
theorem table_inverseSquareCarrierFan
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (n : ℕ) (g : R.PortCurrent)
    (arm : MarkedRectangularOperator R rightControl rightControl (fun _ => g) (fun _ => g))
    (input : MarkedRectangularOperator R rightControl rightControl (fun _ => (n+1) • g) (fun _ => (n+1) • g))
    (s t : P.field.K)
    (armRead : (arm.table.submatrix rightPins rightPins).map embed =
      embed s • (inverseSquareCarrierChart embed conj chart 1 * (inverseSquareCarrierChart embed conj chart 1)ᴴ))
    (inputRead : (input.table.submatrix rightPins rightPins).map embed =
      embed t • (inverseSquareCarrierChart embed conj chart (n+1) * (inverseSquareCarrierChart embed conj chart (n+1))ᴴ))
    (M : MarkedMirrorPlacement R)
    (edge : ∀ x y, P.block x y ^ (M.period-1) = conj (P.block x y))
    (left : ∀ m x, P.leftFields.get (M.leftLabel m) x = conj (P.leftFields.get m x))
    (right : ∀ m y, P.rightFields.get (M.rightLabel m) y = conj (P.rightFields.get m y)) :
    let J := inverseSquareCarrierChart embed conj chart 1
    let K := inverseSquareCarrierChart embed conj chart (n+1)
    let W := repeatedClassInclusion J (n+1)
    let G := chargedLineFan (input.conjugate M) arm
    (G.table.submatrix (fun out : Fin (n+1) → Fin r => Sum.inr ∘ out) rightPins).map embed =
      (star (embed t) * (embed s)^(n+1) * invRoot^n) • (W*Kᴴ) := by
  dsimp only
  let J := inverseSquareCarrierChart embed conj chart 1
  let K := inverseSquareCarrierChart embed conj chart (n+1)
  let W := repeatedClassInclusion J (n+1)
  let phase := fun y : Fin r => embed (inverseSquareClassPhase conj 1 y)
  have armEntry (y x : Fin r) : embed (arm.table (rightPins y) (rightPins x)) = embed s * (J*Jᴴ) y x := by
    exact congrFun (congrFun armRead y) x
  have inputEntry (y x : Fin r) : embed ((input.conjugate M).table (rightPins y) (rightPins x)) =
      star (embed t) * star ((K*Kᴴ) y x) := by
    rw [input.table_conjugate M conj edge left right]
    change embed (conj (input.table (rightPins y) (rightPins x))) = _
    rw [compatible]
    have h : embed (input.table (rightPins y) (rightPins x)) = embed t * (K*Kᴴ) y x :=
      congrFun (congrFun inputRead y) x
    rw [h,star_mul,mul_comm]
  have uniform (y : Fin r) : (Finset.univ.filter fun z => classOf z = classOf y).card = chart.width :=
    chart.size y
  have rootReal : star (Real.sqrt (chart.width : ℝ) : ℂ) = (Real.sqrt (chart.width : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  have real : star invRoot = invRoot := by rw [star_inv₀,rootReal]
  have square : ((Real.sqrt (chart.width : ℝ) : ℂ)^2) = (chart.width : ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
  have normalized : invRoot^2 * (chart.width : ℂ) = 1 := by
    rw [inv_pow,square,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr chart.width_pos.ne')]
  ext out y
  change embed ((chargedLineFan (input.conjugate M) arm).table (Sum.inr ∘ out) (rightPins y)) =
    (star (embed t) * (embed s)^(n+1) * invRoot^n) * (W*Kᴴ) out y
  rw [table_chargedLineFan,map_sum,Fintype.sum_sum_type]
  have zero : (∑ x : Fin l, embed ((input.conjugate M).table (rightPins y) (fun _ => Sum.inl x) *
      ∏ i, arm.table (fun _ => (Sum.inr ∘ out) i) (fun _ => Sum.inl x))) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    rw [table_rightLine_zero_of_leftInput (input.conjugate M),zero_mul,map_zero]
  rw [zero,zero_add]
  have term (x : Fin r) : embed ((input.conjugate M).table (rightPins y) (rightPins x) *
        ∏ i, arm.table (rightPins (out i)) (rightPins x)) =
      (star (embed t) * (embed s)^(n+1)) *
        (star ((K*Kᴴ) y x) * ∏ i, (J*Jᴴ) (out i) x) := by
    simp only [map_mul,map_prod,inputEntry,armEntry,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin]
    ac_rfl
  change (∑ x : Fin r, embed ((input.conjugate M).table (rightPins y) (rightPins x) *
        ∏ i, arm.table (rightPins (out i)) (rightPins x))) = _
  simp_rw [term]
  rw [← Finset.mul_sum]
  have read := chargedClassFan_read classOf phase chart.width uniform invRoot real normalized
    (inverseSquareClassPhase_unit chart embed compatible 1) n out y
  dsimp only at read
  rw [← inverseSquareCarrierChart_phasePowers embed conj chart (n+1)] at read
  change (∑ x : Fin r, star ((K*Kᴴ) y x) * ∏ i, (J*Jᴴ) (out i) x) =
    invRoot^n * (W*Kᴴ) out y at read
  simp only [read,mul_assoc]

end SymPlGH.TwoSorted.FieldReaderCycle
