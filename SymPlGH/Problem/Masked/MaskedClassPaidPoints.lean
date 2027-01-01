module

public import SymPlGH.Problem.BlackFace.BlackFaceMarkedPoint
public import SymPlGH.Problem.Masked.MaskedClassPaidBraid
public import SymPlGH.Problem.Native.NativePaidCoordinateCode

/-!
# The uniform unit and the original point of a masked class code

The two columns use the same class chart. An isolated old vertex
reads the uniform unit. The original neutral support indicator reads the
single class point. Their normalization is paid by the same fixed square
root of the class size as the coordinate product.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (controlEmbedding)
open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Classical Matrix

section Unary

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}

namespace PlacedUnaryField

variable {f : Colour l r side → P.field.K} (F : PlacedUnaryField R side 0 f)

theorem singleton_word : (fun _ : Fin 1 => side) =
    operatorContour (fun _ : Fin 0 => side) (fun _ : Fin 1 => side) := by
  funext i
  fin_cases i
  rfl

/-- The neutral unary is a rectangular state on the same actual
physical port, with an empty input cut. -/
def neutralState : UniformNeutralMarkedOperator R side 0 1 where
  gadget := singleton_word ▸ F.gadget
  entry i := i.elim0
  exit i := by
    have pos : Fin.natAdd 0 i = (0 : Fin 1) := Fin.eq_zero (Fin.natAdd 0 i)
    rw [pos,ResidueBoundaryGadget.castMarkedWord_current,sub_zero]
    have zero : F.gadget.unaryCurrent = 0 := neg_eq_zero.mp F.compensated
    cases side
    · change (F.gadget.portCurrent 0).1 = 0
      rwa [← F.gadget.unaryCurrent_left]
    · change (F.gadget.portCurrent 0).2 = 0
      rwa [← F.gadget.unaryCurrent_right]

/-- The state reads the exact original unary coefficient at the
same typed colour. -/
theorem neutralState_table (y : Fin 1 → Fin l ⊕ Fin r) (x : Fin 0 → Fin l ⊕ Fin r) :
    F.neutralState.table y x = if fits : shoreSide (y 0) = side then F.scale * f ⟨y 0,fits⟩ else 0 := by
  change (singleton_word ▸ F.gadget).tensor (operatorContour x y) = _
  rw [ResidueBoundaryGadget.castMarkedWord_tensor]
  have one : operatorContour x y = (fun _ : Fin 1 => y 0) := by
    funext i
    fin_cases i
    rfl
  rw [one]
  by_cases fits : shoreSide (y 0) = side
  · rw [dite_eq_left fits]
    exact F.read ⟨y 0,fits⟩
  · rw [dite_eq_right fits]
    unfold ResidueBoundaryGadget.tensor
    exact ite_eq_right (fun ok => fits (ok 0))

end PlacedUnaryField
end Unary

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {D X : Type} [Fintype D] [Fintype X] [DecidableEq X]
  {E : ExactFieldPresentation}

local notation "read" => P.field.complexEmbedding
local notation "site" => (fun _ : Fin 1 => side)
local notation "emptyWord" => (fun _ : Fin 0 => side)
local notation "Z" => (emptyPacketChart : Matrix (Fin 0 → Fin l ⊕ Fin r) Unit ℂ)

/-- A normalized class column has a paid native state when its
literal unscaled table is the original placed unary. -/
theorem PlacedUnaryField.mem_extendedClassColumn
    (lift : P.field.K →+* E.K) (keep : ∀ z, E.complexEmbedding (lift z) = P.field.complexEmbedding z)
    {f : Colour l r side → P.field.K} (F : PlacedUnaryField R side 0 f)
    (pins : X ↪ (Fin 1 → Fin l ⊕ Fin r))
    (typed : ∀ i, shoreSide (pins i 0) = side)
    (complete : ∀ x, (∀ i, shoreSide (x i) = side) → x ∈ Set.range pins)
    (J : Matrix X D ℂ) (v : Matrix D Unit ℂ) (root : E.K) (live : root ≠ 0)
    (readback : ∀ i, read (f ⟨pins i 0,typed i⟩) = E.complexEmbedding root * (J * v) i ()) :
    v ∈ (R.coefficientExtend lift).currentCodeMapBank emptyWord site 0 0 Z (physicalPinChart pins * J) := by
  let s := lift F.scale * root
  have sLive : s ≠ 0 := mul_ne_zero ((map_ne_zero lift).mpr F.scaleLive) live
  apply currentCodeMapBank_coefficientExtend_read lift keep F.neutralState s sLive
  ext y x
  have left := F.neutralState_table y x
  have output : ((physicalPinChart pins * J) * v * Zᴴ) y x =
      ∑ i : X, physicalPinChart pins y i * (J * v) i () := by
    rw [Matrix.mul_assoc (physicalPinChart pins),Matrix.mul_apply,Fintype.sum_unique,Matrix.conjTranspose_apply]
    simp only [emptyPacketChart,Matrix.of_apply,star_one,mul_one,Matrix.mul_apply]
  rw [Matrix.map_apply,left,Matrix.smul_apply,smul_eq_mul,output]
  by_cases fits : shoreSide (y 0) = side
  · obtain ⟨i,rfl⟩ := complete y (fun t => by rw [Fin.eq_zero t]; exact fits)
    rw [dite_eq_left (typed i),map_mul,readback,show s = lift F.scale * root from rfl,map_mul,keep]
    have sampled : (∑ j : X, physicalPinChart pins (pins i) j * (J * v) j ()) = (J * v) i () := by
      simp [physicalPinChart,pins.injective.eq_iff]
    rw [sampled,mul_assoc]
  · rw [dite_eq_right fits,map_zero]
    have unsupported (i : X) : physicalPinChart pins y i = 0 := by
      change (if y = pins i then (1 : ℂ) else 0) = 0
      exact ite_eq_right fun h => fits (by rw [h]; exact typed i)
    simp [unsupported]


namespace MaskedHadamardClassNumbering

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {side : Bool} {E : ExactFieldPresentation}
  {H : Matrix (Fin q) (Fin q) ℂ} {S : Finset (Fin q)} (C : MaskedHadamardClassNumbering H S)

local notation "Code" => Fin (Fintype.card (Fin q) / S.card)
local notation "em" => P.field.complexEmbedding
local notation "empty" => (emptyPacketChart : Matrix (Fin 0 → Fin q ⊕ Fin q) Unit ℂ)
local notation "ones" => (Matrix.of fun (_ : Code) (_ : Unit) => (1 : ℂ))
local notation "point" => (Matrix.of fun (i : Code) (_ : Unit) => ite (i = C.referenceClass) (1 : ℂ) 0)

/-- On either original shore the unmarked root reads the class unit,
and the actual neutral mask reads its distinguished copied point. -/
theorem paid_class_states_in_extension
    (lift : P.field.K →+* E.K) (keep : ∀ z, E.complexEmbedding (lift z) = P.field.complexEmbedding z)
    (pins : Fin q ↪ (Fin 1 → Fin q ⊕ Fin q))
    (typed : ∀ i, shoreSide (pins i 0) = side)
    (complete : ∀ x, (∀ i, shoreSide (x i) = side) → x ∈ Set.range pins)
    {f : Colour q q side → P.field.K} (mask : PlacedUnaryField R side 0 f)
    (maskRead : ∀ i, em (f ⟨pins i 0,typed i⟩) = if i ∈ S then 1 else 0)
    (root : E.K) (rootRead : E.complexEmbedding root = balancedCopyScale S.card) :
    let J := physicalPinChart pins * C.classInclusion
    let word := fun _ : Fin 1 => side
    let zero := fun _ : Fin 0 => side
    let Q := R.coefficientExtend lift
    ones ∈ Q.currentCodeMapBank zero word 0 0 empty J ∧
      point ∈ Q.currentCodeMapBank zero word 0 0 empty J := by
  intro J word zero Q
  have scaleLive := balancedCopyScale_ne_zero S.card (Finset.card_pos.mpr ⟨C.anchor.val,C.anchor.property⟩)
  have rootLive : root ≠ 0 := (map_ne_zero E.complexEmbedding).mp (rootRead ▸ scaleLive)
  have cancel : E.complexEmbedding root * hadamardClassScale S = 1 := by
    rw [rootRead,hadamardClassScale,Fintype.card_coe,Complex.ofReal_inv]
    exact mul_inv_cancel₀ scaleLive
  let unit : PlacedUnaryField R side 0 (fun _ => 1) := by
    rw [← show shoreWordValue P side [] = (fun _ => 1) from rfl]
    simpa only [EffectiveProduct.markGrade,List.map_nil,List.sum_nil,Nat.cast_zero] using
      PlacedUnaryField.ofWord R side []
  have unitRead (i : Fin q) : (C.classInclusion * ones) i () = hadamardClassScale S := by
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply,mul_one,C.classInclusion_apply,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have pointRead (i : Fin q) : (C.classInclusion * point) i () = C.classInclusion i C.referenceClass := by
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  refine ⟨unit.mem_extendedClassColumn lift keep pins typed complete _ ones root rootLive (fun i => ?_),
    mask.mem_extendedClassColumn lift keep pins typed complete _ point root rootLive (fun i => ?_)⟩
  · rw [map_one,unitRead,cancel]
  · rw [maskRead,pointRead,C.classInclusion_point,mul_ite,cancel,mul_zero]

end MaskedHadamardClassNumbering

end SymPlGH.TwoSorted
