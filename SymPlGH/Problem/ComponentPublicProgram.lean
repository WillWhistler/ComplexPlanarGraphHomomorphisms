module

public import SymPlGH.Problem.ComponentConnectedBridge
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetMachine
public import PlanarHom.LocalProgramBridge

/-!
# Costed public GH component queries

The source component writer supplies a framed list of mixed codes.
Connectivity and planarity proofs are erased from that list. A standard
TM2 converts each mixed code into the exact public graph word, while
the connectedness proof is attached only in the Lean type.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Complexity.Structured

noncomputable section

def ComponentPromise (code : MixedCode) : Prop :=
  code.PlanarValid 1 0 ∧
    (PlanarHom.GraphComponentCode.support code).Connected

/-- The computed component list with proof-only promises at every entry. -/
def certifiedComponentMixedCodesProgram :
    Program PlaneGraphInput
      (List {code : MixedCode // ComponentPromise code})
      publicInputBits.toFinEncoding
      (SymPlGH.listBitEncoding
        (SymPlGH.BitEncoding.restrict
          MixedCode.encoding.toFinEncoding ComponentPromise)) := by
  have hcert : ∀ input : PlaneGraphInput,
      ∀ code ∈ componentMixedCodesProgram.run input,
        ComponentPromise code := by
    intro input code hmem
    have h := componentMixedCodes_promises input code hmem
    exact ⟨h.1, h.2.1⟩
  exact (proofErasedForallListProgram
    ComponentPromise MixedCode.encoding.toFinEncoding).comp
      (componentMixedCodesProgram.certifyOutput hcert)

/-- Running `certifiedComponentMixedCodesProgram` on `input` returns `certifiedComponentMixedCodes
    input`. -/
@[simp] theorem certifiedComponentMixedCodesProgram_run
    (input : PlaneGraphInput) :
    certifiedComponentMixedCodesProgram.run input =
      certifiedComponentMixedCodes input := rfl

/-- On the connected-component promise, the physical mixed-to-
public writer emits the public GH word and its proof-erased connectivity
certificate. -/
def connectedComponentPublicInputProgram :
    Program {code : MixedCode // ComponentPromise code}
      ConnectedPublicGraphInput
      (SymPlGH.BitEncoding.restrict
        MixedCode.encoding.toFinEncoding ComponentPromise)
      connectedPublicGraphBits := by
  have hbase : FP
      (MixedCode.encoding.restrict (MixedCode.PlanarValid 1 0))
      publicInputBits
      PlaneGraphInput.ofPlanarHomMixedInput := by
    have hbitize : Nonempty (Turing.TM2ComputableInPolyTime
        encodePlaneGraphInput publicInputBits.encode
        (id : PlaneGraphInput → PlaneGraphInput)) :=
      ⟨SymPlGH.Bridge.AlphabetMachine.bitizeOutputWitness
        encodePlaneGraphInput encodePlaneGraphInput_injective⟩
    exact SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
      PlaneGraphInput.ofPlanarHomMixedInput_polytime hbitize
  let view : {code : MixedCode // ComponentPromise code} →
      {code : MixedCode // code.PlanarValid 1 0} :=
    fun code => ⟨code.val, code.property.1⟩
  have hrestricted : FP
      (MixedCode.encoding.restrict ComponentPromise)
      publicInputBits
      (PlaneGraphInput.ofPlanarHomMixedInput ∘ view) :=
    FP.transportInput view (by intro _; rfl) hbase
  let raw := hrestricted.toLocalProgram
    publicInputBits.toFinEncoding (by intro _; rfl)
  have hcert : ∀ code : {code : MixedCode // ComponentPromise code},
      ConnectedPublicGraph (raw.run code) := by
    intro code
    exact ofPlanarHomMixedInput_connected (view code)
      code.property.2
  exact (raw.certifyOutput hcert).transport
    connectedComponentPublicInput (by
      intro code
      apply Subtype.ext
      rfl)

/-- Running `connectedComponentPublicInputProgram` on `code` returns `connectedComponentPublicInput
    code`. -/
@[simp] theorem connectedComponentPublicInputProgram_run
    (code : {code : MixedCode // ComponentPromise code}) :
    connectedComponentPublicInputProgram.run code =
      connectedComponentPublicInput code := rfl

/-- A public planar GH graph writes one connected public graph for each
computed component, including every isolated vertex. -/
def componentPublicInputsProgram :
    Program PlaneGraphInput (List ConnectedPublicGraphInput)
      publicInputBits.toFinEncoding
      (SymPlGH.listBitEncoding connectedPublicGraphBits) :=
  (mapFramedList connectedComponentPublicInputProgram).comp
    certifiedComponentMixedCodesProgram

/-- The program computes `componentPublicInputs` of a plane graph input. -/
@[simp] theorem componentPublicInputsProgram_run
    (input : PlaneGraphInput) :
    componentPublicInputsProgram.run input =
      componentPublicInputs input := rfl

end
end SymPlGH.GHStatement
