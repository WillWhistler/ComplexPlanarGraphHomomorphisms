module

public import SymPlGH.Core.Checkerboard.CheckerboardEncoderProductSupport
public import SymPlGH.Problem.Marked.MarkedCompleteEncoderProduct
public import SymPlGH.Problem.Marked.MarkedSerialPowerRays
public import SymPlGH.Problem.Marked.MarkedRectangularAdjoint
public import SymPlGH.Core.OnePortGramProjection
/-!
# Complete encoders on a fixed marked control

The output word, currents, physical numbering and isometric
chart belong to the encoder. Its analytic matching and opposite
square use that same chart. The original neutral wire and mirror
supply the ordered marked COPY product.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical Kronecker

variable {l r : ℕ} {P : Presentation l r} {I : Type} [Fintype I] [DecidableEq I]

local notation "Colour" => Fin l ⊕ Fin r
local notation "site[" s "]" => (fun _ : Fin 1 => s)

/-- The exact resources on the one-site control of the encoder bank. -/
structure CheckerboardEncoderControl (R : ResiduePalette P) (side : Bool)
    (colour : I ↪ Colour) (embed : P.field.K →+* ℂ) where
  complete : ∀ x, shoreSide x = side → x ∈ Set.range colour
  wire : UniformNeutralMarkedOperator R side 1 1
  wireScale : P.field.Kˣ
  readWire : ∀ i j : I,
    wire.table (singleHostNumbering colour i) (singleHostNumbering colour j) =
      if i = j then (wireScale : P.field.K) else 0
  mirror : MarkedMirrorPlacement R
  conjugate : P.field.K →+* P.field.K
  compatible : ∀ z, embed (conjugate z) = star (embed z)
  edge : ∀ x y, embed (P.block x y ^ (mirror.period-1)) = star (embed (P.block x y))
  left : ∀ i x, embed (P.leftFields.get (mirror.leftLabel i) x) = star (embed (P.leftFields.get i x))
  right : ∀ i y, embed (P.rightFields.get (mirror.rightLabel i) y) = star (embed (P.rightFields.get i y))

/-- A complete encoder with its exact placed map and occupied output chart. -/
structure MarkedCheckerboardEncoder (R : ResiduePalette P) (side : Bool)
    (colour : I ↪ Colour) (embed : P.field.K →+* ℂ) (H : Matrix I I ℂ) where
  arity : ℕ
  word : Fin arity → Bool
  currents : Fin arity → R.PortCurrent
  States : Type
  [statesFinite : Fintype States]
  [statesDecidable : DecidableEq States]
  Pins : Type
  [pinsFinite : Fintype Pins]
  pins : Pins ↪ (Fin arity → Colour)
  completePins : ∀ t, (∀ i, shoreSide (t i) = word i) → t ∈ Set.range pins
  chart : Matrix Pins States ℂ
  isometry : chartᴴ * chart = 1
  map : Matrix States I ℂ
  own : Matrix (States × I) (I × States) ℂ
  opposite : Matrix (States × I) (I × States) ℂ
  completeEncoder : CheckerboardCompleteEncoder H own opposite map
  placed : MarkedRectangularOperator R site[side] word 0 currents
  scale : P.field.Kˣ
  read : (placed.table.submatrix pins (singleHostNumbering colour)).map embed =
    embed (scale : P.field.K) • (chart * map)

attribute [instance] MarkedCheckerboardEncoder.statesFinite MarkedCheckerboardEncoder.statesDecidable
  MarkedCheckerboardEncoder.pinsFinite

namespace MarkedCheckerboardEncoder

variable {R : ResiduePalette P} {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
    {H : Matrix I I ℂ}

local notation "Encoder" => MarkedCheckerboardEncoder R side colour embed H
local notation "pin" => singleHostNumbering colour

/-- The actual product uses the original two output words and the
original neutral COPY. Its scale records that of all three maps. -/
def copyProduct (control : CheckerboardEncoderControl R side colour embed)
    (hadamard : H.IsHadamard) (A B : Encoder) : Encoder where
  arity := A.arity + B.arity
  word := Fin.append A.word B.word
  currents := Fin.append A.currents B.currents
  States := A.States × B.States
  statesFinite := inferInstance
  statesDecidable := inferInstance
  Pins := A.Pins × B.Pins
  pinsFinite := inferInstance
  pins := returnAppendPins A.pins B.pins
  completePins := returnAppendPins_complete A.pins B.pins A.completePins B.completePins
  chart := A.chart ⊗ₖ B.chart
  isometry := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,A.isometry,B.isometry,
      Matrix.one_kronecker_one]
  map := checkerboardEncoderCopyProduct A.map B.map
  own := successiveCarrierPassage A.own B.own
  opposite := successiveCarrierPassage A.opposite B.opposite
  completeEncoder := A.completeEncoder.copyProduct hadamard B.completeEncoder
  placed := completeEncoderProduct control.wire control.mirror A.placed B.placed
  scale := (A.scale * B.scale) * Units.map control.conjugate.toMonoidHom (control.wireScale^2)
  read := by
    simpa only [Units.val_mul,Units.coe_map,Units.val_pow_eq_pow_val,RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass] using
      table_completeEncoderProduct colour A.pins B.pins embed control.complete
        control.wire A.placed B.placed A.chart B.chart A.map B.map _ _ _ control.readWire A.read B.read
        control.mirror control.conjugate control.compatible control.edge control.left control.right

/-- The normalized support of an encoder, with the exact scale
of its original marked Gram on the one-site control. -/
structure Gram (A : Encoder) (mirror : MarkedMirrorPlacement R) where
  projection : Matrix I I ℂ
  hermitian : projection.IsHermitian
  idempotent : IsIdempotentElem projection
  mass : ℝ
  positive : 0 < mass
  support : A.mapᴴ * A.map = (mass : ℂ) • projection
  scale : P.field.Kˣ
  read : ((A.placed.series (A.placed.adjoint mirror)).table.submatrix pin pin).map embed =
    embed (scale : P.field.K) • projection

end MarkedCheckerboardEncoder
end SymPlGH.TwoSorted
