module

public import SymPlGH.Problem.TwoSorted.TwoSortedTaggedPublicInput
public import SymPlGH.Problem.ComponentPublicProgram
public import PlanarHom.LocalProgramBridge

/-!
# Costed erasure of intrinsic shore records

A typed connected component can be passed to the connected
mixed-to-public writer after deleting only its intrinsic unary labels.
The deletion and all proof erasure are physical standard TM2 programs.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarHom.Complexity
open PlanarHom.HomogeneousSourceOrientation
open SymPlGH.GHStatement
open SymPlGH.Complexity.Structured

noncomputable section

def ErasedConnected (code : MixedCode) : Prop :=
  code.PlanarValid 1 0 ∧
    (PlanarHom.GraphComponentCode.support code).Connected

abbrev ErasedConnectedCode :=
  {code : MixedCode // ErasedConnected code}

def TaggedComponent.erasedConnectedCode
    (code : TaggedComponent) : ErasedConnectedCode :=
  ⟨code.erasedInput.val,
    code.erasedInput.property,
    code.erasedInput_connected⟩

/-- The bit encoding of `TaggedComponent`. -/
def taggedComponentBits :
    SymPlGH.BitEncoding TaggedComponent :=
  SymPlGH.BitEncoding.restrict
    MixedCode.encoding.toFinEncoding connectedTypedGraph

def erasedConnectedBits :
    SymPlGH.BitEncoding ErasedConnectedCode :=
  SymPlGH.BitEncoding.restrict
    MixedCode.encoding.toFinEncoding ErasedConnected

/-- Erase only the source-paid shore metadata while retaining the
connected plane graph and its proof-only promises. -/
def taggedErasedConnectedProgram :
    Program TaggedComponent ErasedConnectedCode
      taggedComponentBits erasedConnectedBits := by
  have hraw : FP (MixedCode.encoding.restrict connectedTypedGraph)
      MixedCode.encoding
      (fun code : TaggedComponent =>
        eraseDomains code.val) :=
    FP.transportInput Subtype.val (by intro _; rfl)
      fp_eraseDomains
  have hcert : FP (MixedCode.encoding.restrict connectedTypedGraph)
      (MixedCode.encoding.restrict ErasedConnected)
      TaggedComponent.erasedConnectedCode :=
    hraw.transportOutput (by intro _; rfl)
  exact hcert.toLocalProgram erasedConnectedBits
    (by intro _; rfl)

/-- Running `taggedErasedConnectedProgram` on `code` returns `code.erasedConnectedCode`. -/
@[simp] theorem taggedErasedConnectedProgram_run
    (code : TaggedComponent) :
    taggedErasedConnectedProgram.run code =
      code.erasedConnectedCode := rfl

def taggedConnectedPublicProgram :
    Program TaggedComponent ConnectedPublicGraphInput
      taggedComponentBits connectedPublicGraphBits :=
  connectedComponentPublicInputProgram.comp
    taggedErasedConnectedProgram

/-- The intrinsic shore-tag component writes the exact public connected
nonempty GH graph word in polynomial time. -/
def taggedComponentPublicInputProgram :
    Program TaggedComponent ConnectedNonemptyPlaneGraphInput
      taggedComponentBits connectedNonemptyPublicBits where
  run := TaggedComponent.publicRootInput
  outputSize := by
    apply SymPlGH.Complexity.PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (function := TaggedComponent.publicRootInput)
      (raw := taggedConnectedPublicProgram.outputSize)
    · intro _
      rfl
    · intro code
      rfl
  polytime := by
    apply SymPlGH.Complexity.PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := TaggedComponent.publicRootInput)
      (raw := taggedConnectedPublicProgram.polytime)
    · intro _
      rfl
    · intro code
      rfl

/-- Running `taggedComponentPublicInputProgram` on `code` returns `code.publicRootInput`. -/
@[simp] theorem taggedComponentPublicInputProgram_run
    (code : TaggedComponent) :
    taggedComponentPublicInputProgram.run code =
      code.publicRootInput := rfl

end
end SymPlGH.TwoSorted
