module

public import SymPlGH.Problem.NormalizedCrossFiniteLanguage
public import SymPlGH.Problem.TwoSorted.TwoSortedBareHardness

/-!
# Public comparison with the normalized cross-block language

The bare two-sorted graph writer inserts its declared shore records.
The resulting typed value agrees with the bare value, including at
isolated vertices. Composing with the public two-orientation
comparison gives the reverse reduction from arbitrary plane inputs
to the normalized finite language.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.GHStatement
open PlanarHom.Complexity
open PlanarHom.PrescribedDomains
open PlanarHom.HomogeneousSourceOrientation
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

/-- Write one intrinsic shore record for every original vertex. -/
def bareToCrossTypedProgram : Program PlaneInput CrossTypedInput publicInputBits crossTypedBits := by
  have decode : Nonempty (Turing.TM2ComputableInPolyTime
      publicInputBits.encode encodePlaneInput (id : PlaneInput → PlaneInput)) :=
    ⟨SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
      encodePlaneInput encodePlaneInput_injective⟩
  have machine := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    decode PlaneInput.public_to_markedMixed_polytime
  let program := Program.ofPolytime publicInputBits MixedCode.encoding.toFinEncoding
    PlaneInput.markedMixedCode (by exact machine)
  exact program.certifyOutput (fun input => input.markedMixedCode_encodedInput)

end SymPlGH.TwoSorted
