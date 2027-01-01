module

public import SymPlGH.Diagram.OrderedGadgetScalar
public import SymPlGH.Diagram.OrderedGadgetCorollaMachine
public import SymPlGH.Diagram.OrderedGadgetHorizontalMachine
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Standard-machine scalar gadgets and scaling

A nullary signature contains exactly one coefficient. Under an encoding whose
nullary tensor bytes are those coefficient bytes, the fixed-arity corolla
machine prints the actual scalar gadget. Typed juxtaposition then gives a
standard polynomial-time machine for scaling any typed open gadget.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {R : Type} {d : ℕ}

def emptyAssignment : Assignment d 0 :=
  fun port => port.elim0

/-- Encode a nullary tensor by the exact bytes of its single coefficient. -/
def nullarySignatureEncoding
    (valueEncoding : BitEncoding R) :
    BitEncoding (Signature R d 0) where
  encode tensor := valueEncoding.encode (tensor emptyAssignment)
  decode bits :=
    (fun value (_ : Assignment d 0) => value) <$>
      valueEncoding.decode bits
  decode_encode tensor := by
    rw [valueEncoding.decode_encode]
    change some (fun _ => tensor emptyAssignment) = some tensor
    congr 1
    funext assignment
    congr 1
    funext port
    exact port.elim0

/-- A constant nullary signature is encoded by its value. -/
@[simp] theorem nullarySignatureEncoding_constant_encode
    (valueEncoding : BitEncoding R) (value : R) :
    (nullarySignatureEncoding (d := d) valueEncoding).encode
        (fun _ => value) = valueEncoding.encode value := rfl

/-- Replace the nullary member of any arity-indexed signature encoding by
the coefficient-compatible representation. Positive arities retain the
supplied encoders. -/
def signatureEncodingWithNullary
    (valueEncoding : BitEncoding R)
    (positiveEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    (arity : ℕ) → BitEncoding (Signature R d arity)
  | 0 => nullarySignatureEncoding valueEncoding
  | arity + 1 => positiveEncoding (arity + 1)

/-- At arity zero the signature encoding encodes the value. -/
@[simp] theorem signatureEncodingWithNullary_zero_encode
    (valueEncoding : BitEncoding R)
    (positiveEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (value : R) :
    (signatureEncodingWithNullary valueEncoding
      positiveEncoding 0).encode (fun _ => value) =
        valueEncoding.encode value := rfl

private theorem scalar_shape_eq_corolla :
    ShapeCode.scalar = ShapeCode.corolla 0 := by
  unfold ShapeCode.scalar ShapeCode.corolla
  simp only [ShapeCode.mk.injEq]
  repeat' constructor
  all_goals try (apply heq_of_eq; funext x; exact x.elim0)
  all_goals try (apply heq_of_eq; funext x port; exact port.elim0)

/-- The nullary physical-signature corolla is exactly the typed
scalar gadget, including its full numeric record and vertex signature. -/
theorem scalar_eq_corollaFromVertexSignature (value : R) :
    scalar R d value =
      corollaFromVertexSignature 0 (fun _ => value) := by
  apply toLabelledCode_injective
  change (⟨ShapeCode.scalar, fun _ _ => value⟩ :
      LabelledCode (Signature R d)) =
    ⟨ShapeCode.corolla 0, fun _ _ => value⟩
  simp only [LabelledCode.mk.injEq]
  exact ⟨scalar_shape_eq_corolla, HEq.rfl⟩

/-- A coefficient can be viewed as its one-entry nullary signature by a
standard TM2 whenever the selected nullary signature encoding uses exactly
the coefficient bytes. -/
noncomputable def valueAsNullarySignatureProgram
    (valueEncoding : BitEncoding R)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (hzero : ∀ value : R,
      (signatureEncoding 0).encode (fun _ => value) =
        valueEncoding.encode value) :
    Program R (Signature R d 0)
      valueEncoding (signatureEncoding 0) where
  run value := fun _ => value
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (function := fun value : R =>
        (fun _ => value : Signature R d 0))
      (raw := (Program.identity valueEncoding).outputSize)
    · intro _
      rfl
    · intro value
      exact (hzero value).symm
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := fun value : R =>
        (fun _ => value : Signature R d 0))
      (raw := (Program.identity valueEncoding).polytime)
    · intro _
      rfl
    · intro value
      exact (hzero value).symm

/-- Standard polynomial-time TM2 for a scalar gadget with a variable
coefficient, with a polynomial bound on the complete encoded gadget. -/
noncomputable def scalarProgramRawBacked
    (valueEncoding : BitEncoding R)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (hzero : ∀ value : R,
      (signatureEncoding 0).encode (fun _ => value) =
        valueEncoding.encode value) :
    Program R (OrderedGadget R d 0)
      valueEncoding (rawBackedBitEncoding signatureEncoding) :=
  ((corollaFromVertexSignatureProgramRawBacked
      signatureEncoding 0).comp
    (valueAsNullarySignatureProgram
      valueEncoding signatureEncoding hzero)).transport
        (scalar R d)
        (by
          intro value
          exact (scalar_eq_corollaFromVertexSignature value).symm)

/-- `scalarProgramRawBacked` computes `scalar`. -/
@[simp] theorem scalarProgramRawBacked_run
    (valueEncoding : BitEncoding R)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (hzero : ∀ value : R,
      (signatureEncoding 0).encode (fun _ => value) =
        valueEncoding.encode value)
    (value : R) :
    (scalarProgramRawBacked
      valueEncoding signatureEncoding hzero).run value =
        scalar R d value := rfl

/-- An unconditional coefficient-compatible scalar program obtained by
choosing the concrete nullary encoding above. -/
noncomputable def scalarProgramWithNullary
    (valueEncoding : BitEncoding R)
    (positiveEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program R (OrderedGadget R d 0)
      valueEncoding
      (rawBackedBitEncoding
        (signatureEncodingWithNullary
          valueEncoding positiveEncoding)) :=
  scalarProgramRawBacked valueEncoding
    (signatureEncodingWithNullary
      valueEncoding positiveEncoding)
    (by intro value; rfl)

/-- `scalarProgramWithNullary` computes `scalar`. -/
@[simp] theorem scalarProgramWithNullary_run
    (valueEncoding : BitEncoding R)
    (positiveEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (value : R) :
    (scalarProgramWithNullary
      valueEncoding positiveEncoding).run value =
        scalar R d value := rfl

/-- Standard polynomial-time TM2 for attaching a nullary scalar vertex to
an arbitrary typed gadget of fixed boundary width. -/
noncomputable def scaleProgramRawBacked {n : ℕ}
    (valueEncoding : BitEncoding R)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (hzero : ∀ value : R,
      (signatureEncoding 0).encode (fun _ => value) =
        valueEncoding.encode value) :
    Program (R × OrderedGadget R d n) (OrderedGadget R d n)
      (prodBitEncoding valueEncoding
        (rawBackedBitEncoding signatureEncoding))
      (rawBackedBitEncoding signatureEncoding) := by
  let makeScalar := scalarProgramRawBacked
    valueEncoding signatureEncoding hzero
  let prepared := makeScalar.parallel
    (Program.identity
      (rawBackedBitEncoding (n := n) signatureEncoding))
  let joined := juxtaposeProgramRawBacked
    (m := 0) (n := n) signatureEncoding
  let castWidth := castPortCountProgramRawBacked
    (R := R) (d := d)
    (show 0 + n = n by omega) signatureEncoding
  exact ((castWidth.comp joined).comp prepared).transport
    (fun input => input.2.scale input.1)
    (by
      rintro ⟨value, gadget⟩
      simp only [castWidth, joined, prepared, makeScalar,
        Program.comp_run, Program.parallel_run,
        castPortCountProgramRawBacked_run,
        scalarProgramRawBacked_run, Program.identity_run]
      rfl)

/-- The scale program scales the gadget. -/
@[simp] theorem scaleProgramRawBacked_run {n : ℕ}
    (valueEncoding : BitEncoding R)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (hzero : ∀ value : R,
      (signatureEncoding 0).encode (fun _ => value) =
        valueEncoding.encode value)
    (value : R) (gadget : OrderedGadget R d n) :
    (scaleProgramRawBacked valueEncoding
      signatureEncoding hzero).run (value, gadget) =
        gadget.scale value := rfl

/-- The scalar-scaling machine under an explicit coefficient-compatible
signature encoding, with no additional encoding hypothesis. -/
noncomputable def scaleProgramWithNullary {n : ℕ}
    (valueEncoding : BitEncoding R)
    (positiveEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program
      (R × OrderedGadget R d n) (OrderedGadget R d n)
      (prodBitEncoding valueEncoding
        (rawBackedBitEncoding
          (signatureEncodingWithNullary
            valueEncoding positiveEncoding)))
      (rawBackedBitEncoding
        (signatureEncodingWithNullary
          valueEncoding positiveEncoding)) :=
  scaleProgramRawBacked valueEncoding
    (signatureEncodingWithNullary
      valueEncoding positiveEncoding)
    (by intro value; rfl)

/-- The scale program with nullary signatures scales the gadget. -/
@[simp] theorem scaleProgramWithNullary_run {n : ℕ}
    (valueEncoding : BitEncoding R)
    (positiveEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (value : R) (gadget : OrderedGadget R d n) :
    (scaleProgramWithNullary
      valueEncoding positiveEncoding).run (value, gadget) =
        gadget.scale value := rfl

end SymPlGH.Diagram.OrderedGadget
