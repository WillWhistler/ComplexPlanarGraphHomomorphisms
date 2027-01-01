module

public import SymPlGH.Problem.EvenInput
public import SymPlGH.Problem.Public.PublicBitPromise
public import SymPlGH.Problem.Planar.PlanarHomInputWriter
public import SymPlGH.Problem.Planar.PlanarHomAnswerReverse
public import SymPlGH.Problem.Planar.PlanarHomAnswerWriter
public import PlanarHom.FixedPowerMachines
public import PlanarHom.FixedFieldArithmeticMachines

/-!
# Polynomial-time recovery of even-degree GH from its selector

On an even-degree plane multigraph the selector interaction evaluates
to `2 ^ vertices` times the original GH value. The fixed-field power,
division and exact answer codecs give a standard TM2 evaluator
transfer under that precise promise.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity

/-- The vertex count of a plane graph input is computable in polynomial time, with unary output. -/
theorem fp_publicVertexCount :
    FP publicInputBits BitEncoding.unaryNat
      (fun input : PlaneGraphInput => input.val.vertices) := by
  have hdecode : Nonempty (Turing.TM2ComputableInPolyTime
      publicInputBits.encode encodePlaneGraphInput
      (id : PlaneGraphInput → PlaneGraphInput)) := by
    exact ⟨SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
      encodePlaneGraphInput encodePlaneGraphInput_injective⟩
  have hfirst := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    hdecode PlaneGraphInput.toPlanarHomMixedInput_polytime
  have htyped : FP
      (MixedCode.encoding.restrict (MixedCode.PlanarValid 1 0))
      BitEncoding.unaryNat
      (fun g => g.val.vertices) :=
    FP.transportInput Subtype.val (fun _ => rfl) MixedCode.fp_vertices
  have h : FP publicInputBits BitEncoding.unaryNat
      (fun input : PlaneGraphInput =>
        (PlaneGraphInput.toPlanarHomMixedInput input).val.vertices) := by
    have hh : FP publicInputBits
        (MixedCode.encoding.restrict (MixedCode.PlanarValid 1 0))
        PlaneGraphInput.toPlanarHomMixedInput := by
      simpa only [FP, BitEncoding.toFinEncoding, Function.comp_def, id_eq]
        using hfirst
    exact hh.comp htyped
  exact h.congr (fun _ => rfl)

end SymPlGH.GHStatement
