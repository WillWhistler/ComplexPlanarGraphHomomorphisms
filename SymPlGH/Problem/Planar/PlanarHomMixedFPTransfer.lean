module

public import SymPlGH.Problem.Planar.PlanarHomFieldPresentation
public import PlanarHom.PromisePolynomialTime

/-!
# Polynomial-time evaluator transport from PlanarHom to GH

PlanarHom's evaluator runs on a proof-carrying one-label mixed graph
with a binary word. The public GH evaluator runs on the same planar
graph with a `Γ′` word. A costed input writer and exact-answer writer
therefore suffice to carry any PlanarHom FP leaf to the public GH
challenge. The source theorem itself stays at its actual hypothesis.
-/

@[expose] public section

namespace PlanarCounting.Statement

/-- A public plane graph input as a planar valid one-label mixed code. -/
def PlaneGraphInput.toPlanarHomMixedInput
    (input : PlaneGraphInput) :
    {g : PlanarHom.Complexity.MixedCode // g.PlanarValid 1 0} :=
  ⟨input.val.toPlanarHomMixedCode,
    input.to_planar_hom_mixed_planar_valid⟩

end PlanarCounting.Statement

namespace SymPlGH.GHStatement

open PlanarCounting.Statement

/-- A polynomial-time algorithm for the mixed problem transfers to planar GH. -/
theorem hasPolynomialTimeAlgorithm_of_planarHomMixed
    {q : ℕ} (P : Presentation q)
    (inputWriter : Nonempty
      (Turing.TM2ComputableInPolyTime
        encodePlaneGraphInput
        (PlanarHom.Complexity.MixedCode.encoding.restrict
          (PlanarHom.Complexity.MixedCode.PlanarValid 1 0)).encode
        PlaneGraphInput.toPlanarHomMixedInput))
    (answerWriter : Nonempty
      (Turing.TM2ComputableInPolyTime
        (PlanarHom.Complexity.numberFieldEncoding
          P.field.planarHomBasis).encode
        (encodeValue P.field)
        (id : P.field.K → P.field.K)))
    (sourceAlgorithm :
      (PlanarHom.Complexity.MixedCode.evaluationProblem
        P.field.planarHomBasis
        (fun _ : Fin 1 => P.interaction.table)
        (fun u : Fin 0 => Fin.elim0 u)
        (fun _ => 1)).InFP) :
    HasPolynomialTimeAlgorithm P := by
  have evaluator :=
    (PlanarHom.Complexity.MixedCode.evaluation_inFP_iff
      P.field.planarHomBasis
      (fun _ : Fin 1 => P.interaction.table)
      (fun u : Fin 0 => Fin.elim0 u)
      (fun _ => 1)).mp sourceAlgorithm
  have first := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    inputWriter evaluator
  have composed :=
    SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
      first answerWriter
  obtain ⟨machine⟩ := composed
  refine ⟨{
    tm := machine.tm
    inputAlphabet := machine.inputAlphabet
    outputAlphabet := machine.outputAlphabet
    time := machine.time
    outputsFun := ?_
  }⟩
  intro input
  rw [value_eq_planarHomMixed P input]
  exact machine.outputsFun input

end SymPlGH.GHStatement
