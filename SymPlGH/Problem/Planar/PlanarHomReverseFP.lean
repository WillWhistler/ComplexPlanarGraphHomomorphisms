module

public import SymPlGH.Problem.Planar.PlanarHomReverseInputWriter
public import SymPlGH.Problem.Planar.PlanarHomMixedInverse
public import PlanarHom.PromisePolynomialTime

/-!
# Public GH polynomial time to PlanarHom polynomial time

The public graph and exact-answer words can be converted back to the
one-label PlanarHom code and fixed-basis field word. This lets source
component and support-block closure theorems consume public GH child
algorithms directly.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity

/-- A public GH polynomial-time evaluator supplies the corresponding
one-label no-unary PlanarHom evaluator over the same fixed field. The
conversion preserves edge order, loops, parallel edges and isolates. -/
theorem planarHomMixed_inFP_of_public
    {q : ℕ} (P : Presentation q)
    (hpublic : HasPolynomialTimeAlgorithm P) :
    (MixedCode.evaluationProblem P.field.planarHomBasis
      (fun _ : Fin 1 => P.interaction.table)
      (fun u : Fin 0 => Fin.elim0 u)
      (fun _ => 1)).InFP := by
  have hfirst :=
    SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
      PlaneGraphInput.ofPlanarHomMixedInput_polytime hpublic
  have hsecond :=
    SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
      hfirst P.field.planar_hom_answer_reader
  apply (MixedCode.evaluation_inFP_iff P.field.planarHomBasis
    (fun _ : Fin 1 => P.interaction.table)
    (fun u : Fin 0 => Fin.elim0 u) (fun _ => 1)).2
  obtain ⟨machine⟩ := hsecond
  refine ⟨{
    tm := machine.tm
    inputAlphabet := machine.inputAlphabet
    outputAlphabet := machine.outputAlphabet
    time := machine.time
    outputsFun := ?_
  }⟩
  intro input
  simpa [BitEncoding.toFinEncoding, Function.comp_def, id_eq,
    planarHomMixed_value_eq_public] using machine.outputsFun input

end SymPlGH.GHStatement
