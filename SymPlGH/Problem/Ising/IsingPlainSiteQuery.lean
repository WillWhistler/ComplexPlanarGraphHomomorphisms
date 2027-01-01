module

public import SymPlGH.Problem.Ising.IsingPlainRecordCompiler
public import SymPlGH.Problem.Planar.PlanarHomUnderlyingMachine

/-!
# Official spin-site queries for the no-field Ising-grid palette

The public graph code and one computed site bit per vertex form an
actual `SitePlaneGraphInput`. The source writer, local twin readout,
list machine and official requested-site Ising evaluator all operate
on finite binary words with polynomial cost.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity

/-- The public graph code is printed from the bitized GH input by an
actual source writer and mixed-code projection. -/
theorem fp_publicPlanarHomGraphCode :
    FP publicInputBits
      PlanarHom.Complexity.GraphCode.encoding
      (fun input : PlaneGraphInput =>
        input.val.toPlanarHomCode) := by
  have hdecode : Nonempty (Turing.TM2ComputableInPolyTime
      publicInputBits.encode encodePlaneGraphInput
      (id : PlaneGraphInput → PlaneGraphInput)) :=
    ⟨SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
      encodePlaneGraphInput encodePlaneGraphInput_injective⟩
  have hinput : FP publicInputBits
      (PlanarHom.Complexity.MixedCode.encoding.restrict
        (PlanarHom.Complexity.MixedCode.PlanarValid 1 0))
      PlaneGraphInput.toPlanarHomMixedInput :=
    SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
      hdecode PlaneGraphInput.toPlanarHomMixedInput_polytime
  have hview : FP
      (PlanarHom.Complexity.MixedCode.encoding.restrict
        (PlanarHom.Complexity.MixedCode.PlanarValid 1 0))
      PlanarHom.Complexity.MixedCode.encoding Subtype.val :=
    fp_code_view _ _ _ (fun _ => rfl)
  exact ((hinput.comp hview).comp
    PlanarHom.Complexity.MixedCode.fp_underlying).congr
      (fun input => by
        simp [PlaneGraphInput.toPlanarHomMixedInput,
          GraphCode.toPlanarHomMixedCode_underlying])

end SymPlGH.GHStatement
