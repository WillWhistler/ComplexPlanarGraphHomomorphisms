module

public import SymPlGH.Diagram.OrderedGadgetAnyWidthIdentityMachine
public import SymPlGH.Diagram.OrderedGadgetPlanarAnyWidthMachine

/-!
# Uniform planar operator constructors

The operator width is checked against the complete gadget word. Adding an
erased componentwise-planarity proof changes no bytes. The uniform identity
and horizontal-product programs therefore transport directly to certified
planar operators, retaining their complete-output bounds.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {R : Type} {d : ℕ}

/-- An operator with a checked unary width and a planar shape. -/
def PlanarAnyWidthOperator (R : Type) (d : ℕ) :=
  {operator : AnyWidthOperator R d //
    operator.2.IsComponentwiseOuterPlane}

/-- The planarity proof contributes no bytes to the operator word. -/
noncomputable def planarAnyWidthOperatorBitEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    BitEncoding (PlanarAnyWidthOperator R d) :=
  BitEncoding.restrict
    (anyWidthOperatorBitEncoding signatureEncoding)
    (fun operator => operator.2.IsComponentwiseOuterPlane)

/-- The printed identity row with its componentwise-planarity proof. -/
def PlanarAnyWidthOperator.identity (width : ℕ) :
    PlanarAnyWidthOperator R d :=
  ⟨⟨width, OrderedGadget.identity R d width⟩,
    identity_isComponentwiseOuterPlane R d width⟩

/-- The planar identity operator is the identity gadget. -/
@[simp] theorem PlanarAnyWidthOperator.identity_val (width : ℕ) :
    (PlanarAnyWidthOperator.identity (R := R) (d := d) width).val =
      (⟨width, OrderedGadget.identity R d width⟩ :
        AnyWidthOperator R d) :=
  rfl

/-- Side-by-side composition retains componentwise planarity. -/
def PlanarAnyWidthOperator.horizontalJuxtapose
    (first second : PlanarAnyWidthOperator R d) :
    PlanarAnyWidthOperator R d :=
  ⟨first.val.horizontalJuxtapose second.val,
    AnyWidthOperator.horizontalJuxtapose_planar
      first.val second.val first.property second.property⟩

/-- The certified identity operator has the expected matrix. -/
theorem PlanarAnyWidthOperator.operatorMatrix_identity
    [CommSemiring R] (width : ℕ) :
    ((PlanarAnyWidthOperator.identity
      (R := R) (d := d) width).val.2).operatorMatrix = 1 :=
  OrderedGadget.operatorMatrix_identity d width

/-- Horizontal composition has the same tensor-product coordinates as its
unrestricted gadget operation. -/
theorem PlanarAnyWidthOperator.operatorMatrix_horizontalJuxtapose
    [CommSemiring R]
    (first second : PlanarAnyWidthOperator R d)
    (row column : Fin (first.val.1 + second.val.1) → Domain d) :
    (first.horizontalJuxtapose second).val.2.operatorMatrix row column =
      first.val.2.operatorMatrix
        (row ∘ Fin.castAdd second.val.1)
        (column ∘ Fin.castAdd second.val.1) *
      second.val.2.operatorMatrix
        (row ∘ Fin.natAdd first.val.1)
        (column ∘ Fin.natAdd first.val.1) :=
  OrderedGadget.operatorMatrix_horizontalJuxtapose
    first.val.2 second.val.2 row column

/-- One standard TM2 prints a certified planar identity operator for
every unary input width. -/
noncomputable def planarAnyWidthIdentityProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program ℕ (PlanarAnyWidthOperator R d)
      unaryNatBitEncoding
      (planarAnyWidthOperatorBitEncoding signatureEncoding) where
  run := PlanarAnyWidthOperator.identity
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (function := PlanarAnyWidthOperator.identity (R := R) (d := d))
      (raw := (anyWidthIdentityProgramRawBacked
        signatureEncoding).outputSize)
    · intro _; rfl
    · intro _; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := PlanarAnyWidthOperator.identity (R := R) (d := d))
      (raw := (anyWidthIdentityProgramRawBacked
        signatureEncoding).polytime)
    · intro _; rfl
    · intro _; rfl

/-- The planar identity program returns the planar identity operator. -/
@[simp] theorem planarAnyWidthIdentityProgramRawBacked_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (width : ℕ) :
    (planarAnyWidthIdentityProgramRawBacked
      signatureEncoding).run width =
        PlanarAnyWidthOperator.identity (R := R) (d := d) width :=
  rfl

/-- One standard TM2 places two certified planar operators side by side
at arbitrary input-selected unary widths. -/
noncomputable def planarAnyWidthHorizontalJuxtaposeProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program
      (PlanarAnyWidthOperator R d × PlanarAnyWidthOperator R d)
      (PlanarAnyWidthOperator R d)
      (prodBitEncoding
        (planarAnyWidthOperatorBitEncoding signatureEncoding)
        (planarAnyWidthOperatorBitEncoding signatureEncoding))
      (planarAnyWidthOperatorBitEncoding signatureEncoding) where
  run input := input.1.horizontalJuxtapose input.2
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := fun input :
        PlanarAnyWidthOperator R d × PlanarAnyWidthOperator R d =>
          (input.1.val, input.2.val))
      (function := fun input :
        PlanarAnyWidthOperator R d × PlanarAnyWidthOperator R d =>
          input.1.horizontalJuxtapose input.2)
      (raw := (anyWidthHorizontalJuxtaposeProgramRawBacked
        signatureEncoding).outputSize)
    · intro input; rfl
    · intro input; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input :
        PlanarAnyWidthOperator R d × PlanarAnyWidthOperator R d =>
          (input.1.val, input.2.val))
      (function := fun input :
        PlanarAnyWidthOperator R d × PlanarAnyWidthOperator R d =>
          input.1.horizontalJuxtapose input.2)
      (raw := (anyWidthHorizontalJuxtaposeProgramRawBacked
        signatureEncoding).polytime)
    · intro input; rfl
    · intro input; rfl

/-- The planar horizontal program juxtaposes two operators. -/
@[simp] theorem planarAnyWidthHorizontalJuxtaposeProgramRawBacked_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (first second : PlanarAnyWidthOperator R d) :
    (planarAnyWidthHorizontalJuxtaposeProgramRawBacked
      signatureEncoding).run (first, second) =
        first.horizontalJuxtapose second :=
  rfl

end SymPlGH.Diagram.OrderedGadget
