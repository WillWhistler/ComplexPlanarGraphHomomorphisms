module

public import SymPlGH.Problem.Placed.PlacedChargedCarrierSupport
public import SymPlGH.Problem.Placed.PlacedCyclicCarrierPowers

/-!
# All charged carriers of the placed class code

The original charged rectangle supplies the right passage. The
same rectangle between an edge and its mirror supplies the left
passage. The period of the original interaction therefore gives
each cyclic grade on both numbered shores in the original field.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.PlacedMaskedHadamardForm

open SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (controlEmbedding controlEmbedding_complete leftColourEmbedding leftColourEmbedding_complete)
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {S : Finset (Fin q)}

local notation "read" => P.field.complexEmbedding
local notation "H₀" => (Matrix.of fun a b => read (P.block a b))
local notation "Colour" => (Fin q ⊕ Fin q)
local notation "rightSite" => (fun _ : Fin 1 => true)
local notation "leftSite" => (fun _ : Fin 1 => false)
local notation "word" => (Fin.append rightSite rightSite)
local notation "K" => physicalPinChart (controlEmbedding q q)
local notation "L" => physicalPinChart (leftColourEmbedding q q)

/-- The original right carrier uses the negative exponent. -/
def rightCyclicCharge (R : ResiduePalette P) (n : ℕ) : R.PortCurrent :=
  (0,-(n : ZMod R.rightOrder))

/-- The transported left carrier uses the positive exponent. -/
def leftCyclicCharge (R : ResiduePalette P) (n : ℕ) : R.PortCurrent :=
  ((n : ZMod R.leftOrder),0)

private theorem scale_real (n : ℕ) :
    star (read (cyclicFineWireScale (P := P) R.leftOrder 1 n)) =
      read (cyclicFineWireScale (P := P) R.leftOrder 1 n) := by
  simp only [cyclicFineWireScale,SymPlGH.Record.checkerboardCyclicFaceCapScale,one_pow,mul_one,
    map_pow,map_natCast,star_pow,star_natCast]

private theorem right_wires (common : R.rightOrder = R.leftOrder)
    (periodic : ∀ a b, P.block a b ^ R.leftOrder = 1)
    (hadamard : Matrix.IsHadamard H₀) (size : 0 < q) (n : ℕ) :
    ∃ G : MarkedRectangularOperator R rightSite rightSite (fun _ => rightCyclicCharge R n)
        (fun _ => rightCyclicCharge R n),
      ∃ w : P.field.K, w ≠ 0 ∧ star (read w) = read w ∧
        ∀ x y, G.table (controlEmbedding q q x) (controlEmbedding q q y) = if x = y then w else 0 := by
  let i := (R.leftOrder - 1)*n
  have grade : (i : ZMod R.rightOrder) = -(n : ZMod R.rightOrder) := by
    rw [show i = (R.leftOrder-1)*n from rfl,Nat.cast_mul,classCarrierWire_minusOneGrade common,neg_one_mul]
  let G := classCarrierWire (R := R) common i _ grade
  let w := cyclicFineWireScale (P := P) R.leftOrder 1 i
  refine ⟨G,w,cyclicFineWireScale_ne_zero _ _ size one_ne_zero i,scale_real i,fun x y => ?_⟩
  have paid := classCarrierWire_table (R := R) common periodic hadamard i _ grade (.inr x) (.inr y)
  have side : shoreSide (.inr y : Colour) = true := rfl
  simp only [side,Sum.inr.injEq,and_true] at paid
  exact paid

private theorem left_wires (common : R.rightOrder = R.leftOrder)
    (periodic : ∀ a b, P.block a b ^ R.leftOrder = 1)
    (hadamard : Matrix.IsHadamard H₀) (size : 0 < q) (n : ℕ) :
    ∃ G : MarkedRectangularOperator R leftSite leftSite (fun _ => leftCyclicCharge R n) (fun _ => leftCyclicCharge R n),
      ∃ w : P.field.K, w ≠ 0 ∧ star (read w) = read w ∧
        ∀ x y, G.table (leftColourEmbedding q q x) (leftColourEmbedding q q y) = if x = y then w else 0 := by
  let F := cyclicLeftFineWire R R.leftOrder R.leftPositive (dvd_refl _) (common ▸ dvd_refl _) n
  let G : MarkedRectangularOperator R leftSite leftSite (fun _ => leftCyclicCharge R n) (fun _ =>
      leftCyclicCharge R n) :=
    ⟨F.gadget,fun i => F.entry i,fun i => F.exit i⟩
  let w := cyclicFineWireScale (P := P) R.leftOrder 1 n
  refine ⟨G,w,cyclicFineWireScale_ne_zero _ _ size one_ne_zero n,scale_real n,fun x y => ?_⟩
  have paid := cyclicLeftFineWire_table (H := P) R R.leftOrder R.leftPositive (dvd_refl _)
    (common ▸ dvd_refl _) (RingHom.id _) 1 (fun _ _ => by simp) periodic hadamard n (.inl x) (.inl y)
  have side : shoreSide (.inl y : Colour) = false := rfl
  simp only [side,Sum.inl.injEq,and_true] at paid
  exact paid

/-- The original class code has its charged passages at every
cyclic grade on both shores, with the full physical table paid
in the original field. -/
theorem nonempty_cyclicClassCarriers (A : PlacedMaskedHadamardForm R read S)
    (common : R.rightOrder = R.leftOrder) (periodic : ∀ a b, P.block a b ^ R.leftOrder = 1)
    (hadamard : Matrix.IsHadamard H₀) (M : MarkedMirrorPlacement R)
    (edge : ∀ a b, read (P.block a b ^ (M.period - 1)) = star (read (P.block a b)))
    (left : ∀ m a, read (P.leftFields.get (M.leftLabel m) a) = star (read (P.leftFields.get m a)))
    (right : ∀ m b, read (P.rightFields.get (M.rightLabel m) b) = star (read (P.rightFields.get m b)))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite) (n : ℕ) :
    let T := A.numbering.chargedPassage
    let U := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource H₀) T
    let J := K * A.numbering.classInclusion
    Nonempty (PlacedCarrierRead (code := rightSite) (g := 0) (side := true)
      read J K (rightCyclicCharge R n) (carrierPowerPassage T n)) ∧
    Nonempty (PlacedCarrierRead (code := rightSite) (g := 0) (side := false)
      read J L (leftCyclicCharge R n) (carrierPowerPassage U n)) := by
  let C := A.numbering
  let T := C.chargedPassage
  let U := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource H₀) T
  let J := K * C.classInclusion
  let E := A.classMean.rectangular
  let s := A.classMean.scalar⁻¹
  have kIso := physicalPinChart_isometry (controlEmbedding q q)
  have jIso : Jᴴ * J = 1 := by
    rw [show J = K * C.classInclusion from rfl,Matrix.conjTranspose_mul,
      Matrix.mul_assoc,← Matrix.mul_assoc Kᴴ,kIso,Matrix.one_mul,C.classInclusion_isometry]
  have codeRead : E.table.map read = read s • (J * Jᴴ) := by
    rw [PlacedClassMean.rectangular_table C A.classMean,show J = K * C.classInclusion from rfl,
      Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rfl
  have size : 0 < q := Fin.pos C.anchor.val
  have mask : S.Nonempty := ⟨C.anchor.val,C.anchor.property⟩
  have card : (S.card : P.field.K) ≠ 0 := (map_ne_zero read).mp (by
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr mask).ne')
  let p := (A.charged.scalar * (S.card : P.field.K)⁻¹)⁻¹
  have pLive : p ≠ 0 := inv_ne_zero (mul_ne_zero A.charged.scalarLive (inv_ne_zero card))
  have ownBase : PlacedCarrierRead (code := rightSite) (g := 0) (side := true) read J K (0,-1) T :=
    ⟨A.charged.orderedPassage,p,pLive,A.charged.orderedPassage_table C A.form hadamard⟩
  have oppositeBase : PlacedCarrierRead (code := rightSite) (g := 0) (side := false) read J L (1,0) U :=
    ⟨A.charged.onOppositeShore A.classMean M,A.charged.oppositeShoreScale A.classMean,
      A.charged.oppositeShoreScale_ne_zero A.classMean mask,
      A.charged.onOppositeShore_table A.classMean C A.form hadamard M edge left right⟩
  have rAdd (i j : ℕ) : rightCyclicCharge R (i+j) = rightCyclicCharge R i + rightCyclicCharge R j := by
    simp [rightCyclicCharge,Nat.cast_add,add_comm]
  have lAdd (i j : ℕ) : leftCyclicCharge R (i+j) = leftCyclicCharge R i + leftCyclicCharge R j := by
    simp [leftCyclicCharge,Nat.cast_add]
  have rPeriod : rightCyclicCharge R R.leftOrder = 0 := by
    have zero : (R.leftOrder : ZMod R.rightOrder) = 0 := by rw [← common,ZMod.natCast_self]
    simp [rightCyclicCharge,zero]
  have lPeriod : leftCyclicCharge R R.leftOrder = 0 := by simp [leftCyclicCharge]
  have own := A.chargedCarrierSupport_of_finiteRays common periodic hadamard M edge left right finite
  have opposite := A.form.chargedSourceTransport_support hadamard
  have seam := A.chargedCycle_source_and_period common periodic hadamard M edge left right finite
  exact ⟨nonempty_placedCarrierPowers M read edge left right J jIso (controlEmbedding q q)
      controlEmbedding_complete E s (inv_ne_zero A.classMean.scalarLive) codeRead
      (rightCyclicCharge R) rAdd (right_wires common periodic hadamard size) T own.1 own.2
      (by simpa only [rightCyclicCharge,Nat.cast_one] using ownBase) R.leftOrder R.leftPositive rPeriod seam.2.1 n,
    nonempty_placedCarrierPowers M read edge left right J jIso (leftColourEmbedding q q)
      leftColourEmbedding_complete E s (inv_ne_zero A.classMean.scalarLive) codeRead
      (leftCyclicCharge R) lAdd (left_wires common periodic hadamard size) U opposite.1 opposite.2
      (by simpa only [leftCyclicCharge,Nat.cast_one] using oppositeBase) R.leftOrder R.leftPositive lPeriod seam.2.2 n⟩

end SymPlGH.TwoSorted.PlacedMaskedHadamardForm
