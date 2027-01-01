module

public import SymPlGH.Diagram.CodeLabelledDisjointUnionMachine
public import SymPlGH.Diagram.OrderedGadgetCorolla
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# Fixed-arity dependent-labelled corollas

For each fixed arity, a finite machine prints the planar radial shape and
copies one encoded vertex label into its singleton table. The machine may
depend on the fixed arity; there is no claim of polynomial time when an
unbounded arity is supplied only as a binary numeral.
-/

@[expose] public section

namespace SymPlGH.Diagram.LabelledCode

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- One arity-dependent vertex with `arity` ordered external wires. -/
def corollaDependent
    {SignatureCode : ℕ → Type}
    (arity : ℕ) (label : SignatureCode arity) :
    LabelledCode SignatureCode where
  shape := ShapeCode.corolla arity
  signatureCode := fun _ => label

/-- The labelled corolla of each arity is well formed. -/
theorem corollaDependent_wellFormed
    {SignatureCode : ℕ → Type}
    (arity : ℕ) (label : SignatureCode arity) :
    (corollaDependent arity label).shape.WellFormed :=
  ShapeCode.corolla_wellFormed arity

/-- The canonical map of a labelled corolla has total genus zero. -/
theorem corollaDependent_isComponentwiseOuterPlane
    {SignatureCode : ℕ → Type}
    (arity : ℕ) (label : SignatureCode arity) :
    (SymPlGH.Source.canonicalMap
      (corollaDependent arity label).shape
      (corollaDependent_wellFormed arity label)).HasTotalGenus 0 :=
  ShapeCode.canonicalMap_corolla_hasTotalGenus_zero arity

/-- A label at the radial vertex reads the external assignment in reverse
order. The typed corolla compensates for this when it starts from an
external tensor; this law exposes the label-level convention directly. -/
theorem evaluate_denote_corollaDependent
    {R : Type} [CommSemiring R]
    {domainCardinality : ℕ} {SignatureCode : ℕ → Type}
    (arity : ℕ) (label : SignatureCode arity)
    (decodeSignature :
      (n : ℕ) → SignatureCode n →
        Signature R domainCardinality n)
    (assignment : Fin arity → Domain domainCardinality) :
    ((corollaDependent arity label).denote
      (corollaDependent_wellFormed arity label)
      decodeSignature).evaluate assignment =
      decodeSignature arity label
        (assignment ∘ Fin.revPerm) := by
  let tensor : Signature R domainCardinality arity :=
    fun values => decodeSignature arity label (values ∘ Fin.revPerm)
  let gadget := OrderedGadget.corolla domainCardinality arity tensor
  have hboundary : assignment ∘ gadget.boundaryEquiv =
      assignment := by
    funext boundary
    exact congrArg assignment
      (Fin.ext (gadget.boundaryEquiv_val boundary))
  have hsignature : gadget.signature =
      fun _ => decodeSignature arity label := by
    funext vertex values
    simp [gadget, tensor, OrderedGadget.corolla,
      Function.comp_def, Fin.revPerm_apply, Fin.rev_rev]
  have h := OrderedGadget.evaluate_corolla
    domainCardinality arity tensor assignment
  change gadget.evaluate assignment = tensor assignment at h
  unfold OrderedGadget.evaluate at h
  rw [hboundary, hsignature] at h
  exact h

/-- A standard finite two-tape program which prints a fixed radial shape
and frames the supplied label as a singleton list. -/
noncomputable def flatCorollaProgram
    {α : Type} (encoding : BitEncoding α) (arity : ℕ) :
    Program α (ShapeCode × List α)
      encoding (flatEncoding encoding) :=
  (constant encoding ShapeCode.rawBackedBitEncoding
    (ShapeCode.corolla arity)).fanout
      (singletonFramedList encoding)

/-- For each fixed arity, a finite standard two-tape machine constructs a
dependent-labelled corolla under its raw-backed output encoding. -/
noncomputable def corollaDependentProgramRawBacked
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (arity : ℕ) :
    Program (SignatureCode arity) (LabelledCode SignatureCode)
      (signatureEncoding arity)
      (rawBackedBitEncoding signatureEncoding) where
  run := corollaDependent arity
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (function := corollaDependent arity)
      (raw :=
        (flatCorollaProgram
          (signatureEncoding arity) arity).outputSize)
    · intro label
      rfl
    · intro label
      change (flatEncoding (signatureEncoding arity)).encode
        (ShapeCode.corolla arity, [label]) =
        (rawBackedBitEncoding signatureEncoding).encode
          (corollaDependent arity label)
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := corollaDependent arity)
      (raw :=
        (flatCorollaProgram
          (signatureEncoding arity) arity).polytime)
    · intro label
      rfl
    · intro label
      change (flatEncoding (signatureEncoding arity)).encode
        (ShapeCode.corolla arity, [label]) =
        (rawBackedBitEncoding signatureEncoding).encode
          (corollaDependent arity label)
      rfl

end SymPlGH.Diagram.LabelledCode
