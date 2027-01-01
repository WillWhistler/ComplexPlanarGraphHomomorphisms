module

public import SymPlGH.Diagram.OrderedGadgetAnyWidthMachine
public import SymPlGH.Diagram.OrderedGadgetScalarMachine

/-!
# Scaling typed gadgets at input-selected boundary widths

The coefficient-to-scalar machine prints a nullary vertex, and the uniform
juxtaposition machine attaches it to a gadget whose boundary width comes
from its encoded shape. This gives one standard TM2 for scaling across all
input widths. The coefficient encoding and tensor encoding agree on nullary
signatures, as witnessed by `signatureEncodingWithNullary`.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {R : Type} {d : ℕ}

/-- Attach a scalar vertex to a width-carrying typed gadget. -/
def AnyWidthGadget.scale
    (gadget : AnyWidthGadget R d) (value : R) :
    AnyWidthGadget R d :=
  ⟨gadget.1, gadget.2.scale value⟩

/-- Uniform scaling preserves componentwise outer-planarity. -/
theorem AnyWidthGadget.scale_isComponentwiseOuterPlane
    (gadget : AnyWidthGadget R d) (value : R)
    (hplanar : gadget.IsComponentwiseOuterPlane) :
    (gadget.scale value).IsComponentwiseOuterPlane :=
  gadget.2.scale_isComponentwiseOuterPlane value hplanar

/-- The width-carrying scalar operation multiplies the complete tensor. -/
theorem AnyWidthGadget.evaluate_scale [CommSemiring R]
    (gadget : AnyWidthGadget R d) (value : R)
    (assignment : Fin gadget.1 → Domain d) :
    (gadget.scale value).2.evaluate assignment =
      value * gadget.2.evaluate assignment :=
  gadget.2.evaluate_scale value assignment

/-- The scalar printer has the same bytes when the zero width is packed
into the existential typed gadget. -/
noncomputable def anyWidthScalarProgramRawBacked
    (valueEncoding : BitEncoding R)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (hzero : ∀ value : R,
      (signatureEncoding 0).encode (fun _ => value) =
        valueEncoding.encode value) :
    Program R (AnyWidthGadget R d)
      valueEncoding (anyWidthGadgetBitEncoding signatureEncoding) where
  run value := ⟨0, scalar R d value⟩
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (function := fun value : R =>
        (⟨0, scalar R d value⟩ : AnyWidthGadget R d))
      (raw :=
        (scalarProgramRawBacked
          valueEncoding signatureEncoding hzero).outputSize)
    · intro value
      rfl
    · intro value
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := fun value : R =>
        (⟨0, scalar R d value⟩ : AnyWidthGadget R d))
      (raw :=
        (scalarProgramRawBacked
          valueEncoding signatureEncoding hzero).polytime)
    · intro value
      rfl
    · intro value
      rfl

/-- The scalar program returns the scalar gadget of width zero. -/
@[simp] theorem anyWidthScalarProgramRawBacked_run
    (valueEncoding : BitEncoding R)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (hzero : ∀ value : R,
      (signatureEncoding 0).encode (fun _ => value) =
        valueEncoding.encode value)
    (value : R) :
    (anyWidthScalarProgramRawBacked
      valueEncoding signatureEncoding hzero).run value =
        ⟨0, scalar R d value⟩ := rfl

private theorem castPortCount_heq {m n : ℕ}
    (hcount : m = n) (gadget : OrderedGadget R d m) :
    gadget ≍ gadget.castPortCount hcount := by
  cases hcount
  rfl

theorem scalar_juxtapose_eq_scale
    (value : R) (gadget : AnyWidthGadget R d) :
    AnyWidthGadget.juxtapose
        (⟨0, scalar R d value⟩ : AnyWidthGadget R d)
        gadget = gadget.scale value := by
  rcases gadget with ⟨width, gadget⟩
  simp only [AnyWidthGadget.juxtapose, AnyWidthGadget.scale,
    OrderedGadget.scale]
  have hwidth : 0 + width = width := Nat.zero_add width
  apply Sigma.ext hwidth
  exact castPortCount_heq hwidth
    ((scalar R d value).juxtapose gadget)

/-- One standard polynomial-time TM2 scales a typed gadget at any encoded
boundary width, with polynomial complete-output size. -/
noncomputable def anyWidthScaleProgramRawBacked
    (valueEncoding : BitEncoding R)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (hzero : ∀ value : R,
      (signatureEncoding 0).encode (fun _ => value) =
        valueEncoding.encode value) :
    Program (R × AnyWidthGadget R d) (AnyWidthGadget R d)
      (prodBitEncoding valueEncoding
        (anyWidthGadgetBitEncoding signatureEncoding))
      (anyWidthGadgetBitEncoding signatureEncoding) :=
  ((anyWidthJuxtaposeProgramRawBacked signatureEncoding).comp
    ((anyWidthScalarProgramRawBacked
      valueEncoding signatureEncoding hzero).mapFirst
        (anyWidthGadgetBitEncoding signatureEncoding))).transport
          (fun input => input.2.scale input.1)
          (by
            rintro ⟨value, gadget⟩
            exact scalar_juxtapose_eq_scale value gadget)

/-- The scale program scales the gadget. -/
@[simp] theorem anyWidthScaleProgramRawBacked_run
    (valueEncoding : BitEncoding R)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (hzero : ∀ value : R,
      (signatureEncoding 0).encode (fun _ => value) =
        valueEncoding.encode value)
    (value : R) (gadget : AnyWidthGadget R d) :
    (anyWidthScaleProgramRawBacked
      valueEncoding signatureEncoding hzero).run
        (value, gadget) = gadget.scale value := rfl

/-- Supply the concrete nullary tensor encoding and arbitrary encoders for
positive arities to obtain an unconditional uniform scaling program. -/
noncomputable def anyWidthScaleProgramWithNullary
    (valueEncoding : BitEncoding R)
    (positiveEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (R × AnyWidthGadget R d) (AnyWidthGadget R d)
      (prodBitEncoding valueEncoding
        (anyWidthGadgetBitEncoding
          (signatureEncodingWithNullary
            valueEncoding positiveEncoding)))
      (anyWidthGadgetBitEncoding
        (signatureEncodingWithNullary
          valueEncoding positiveEncoding)) :=
  anyWidthScaleProgramRawBacked valueEncoding
    (signatureEncodingWithNullary
      valueEncoding positiveEncoding)
    (by intro value; rfl)

/-- The scale program with nullary signatures scales the gadget. -/
@[simp] theorem anyWidthScaleProgramWithNullary_run
    (valueEncoding : BitEncoding R)
    (positiveEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (value : R) (gadget : AnyWidthGadget R d) :
    (anyWidthScaleProgramWithNullary
      valueEncoding positiveEncoding).run
        (value, gadget) = gadget.scale value := rfl

end SymPlGH.Diagram.OrderedGadget
