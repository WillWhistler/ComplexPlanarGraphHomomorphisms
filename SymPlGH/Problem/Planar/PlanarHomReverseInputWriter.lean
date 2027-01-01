module

public import SymPlGH.Problem.Planar.PlanarHomReverseGraphWriter
public import SymPlGH.Problem.Planar.PlanarHomUnderlyingMachine

/-!
# Promised one-label mixed inputs in the public GH word

The source mixed-code projection and graph-word writer compose to a
standard polynomial-time TM2. On the one-label, no-unary promise its
output is the exact public plane GH input selected by the semantic
inverse; the planarity proof adds no bytes.
-/

@[expose] public section

namespace PlanarCounting.Statement

open PlanarHom.Complexity

/-- A promised PlanarHom one-label mixed input is physically converted
to the exact public plane GH graph word in polynomial time. -/
theorem PlaneGraphInput.ofPlanarHomMixedInput_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      (MixedCode.encoding.restrict (MixedCode.PlanarValid 1 0)).encode
      encodePlaneGraphInput
      PlaneGraphInput.ofPlanarHomMixedInput) := by
  have hraw := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    MixedCode.fp_underlying planarHomGraph_to_public_polytime
  obtain ⟨machine⟩ := hraw
  refine ⟨{
    tm := machine.tm
    inputAlphabet := machine.inputAlphabet
    outputAlphabet := machine.outputAlphabet
    time := machine.time
    outputsFun := ?_
  }⟩
  intro input
  simpa [BitEncoding.restrict, BitEncoding.toFinEncoding,
    PlaneGraphInput.ofPlanarHomMixedInput,
    PlaneGraphInput.ofPlanarHomPlanarValid,
    encodePlaneGraphInput] using machine.outputsFun input.val

end PlanarCounting.Statement
