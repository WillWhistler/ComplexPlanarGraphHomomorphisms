module

public import PlanarHom.RankOneEvaluationMachine
public import PlanarHom.RootedHomogeneousSemantics

/-!
# Exact evaluator for a singleton colour domain

The one-colour partition value is the fixed interaction entry raised to
the number of edge occurrences. This uses no square root of that entry
and works over the original fixed number field. The physical program
counts edges and runs the exact fixed-field power machine.
-/

@[expose] public section

open Classical
open scoped BigOperators

namespace PlanarHom.Complexity.MixedCode

/-- Every assignment has the same colour, so loops and parallel edges
each contribute one copy of the fixed interaction entry. -/
theorem singleton_evaluate {K : Type} [Field K]
    (g : MixedCode) (hg : g.Valid 1 0) (m : K) :
    g.evaluate hg (fun _ : Fin 1 => fun _ _ : Fin 1 => m)
      (fun u : Fin 0 => Fin.elim0 u) (fun _ => 1) =
      m ^ g.edges.length := by
  have he := evaluate_homogeneous g hg
    (fun _ _ : Fin 1 => m) (fun _ => 1)
  rw [he]
  simp [MultiGraph.partition, MultiGraph.assignmentWeight]

open PlanarHom.Complexity

/-- One-colour evaluation is polynomial time for every fixed field entry,
including zero and entries without a square root in the field. -/
theorem singleton_evaluation_inFP {K : Type} [Field K] [Algebra ℚ K]
    {dimension : ℕ} (basis : Module.Basis (Fin dimension) ℚ K)
    (m : K) :
    (evaluationProblem basis
      (fun _ : Fin 1 => fun _ _ : Fin 1 => m)
      (fun u : Fin 0 => Fin.elim0 u)
      (fun _ : Fin 1 => 1)).InFP := by
  have hpower : FP MixedCode.encoding (numberFieldEncoding basis)
      (fun g : MixedCode => m ^ g.edges.length) :=
    (MixedCode.fp_edges.comp
      (PlanarHom.ListUnaryLengthMachine.fp_length
        (BitEncoding.nat.prod
          (BitEncoding.nat.prod BitEncoding.nat)))).comp
      (PlanarHom.FixedPowerMachines.fp_power basis m)
  have hvalid :
      (restrictedEvaluationProblem basis
        (fun _ : Fin 1 => fun _ _ : Fin 1 => m)
        (fun u : Fin 0 => Fin.elim0 u)
        (fun _ : Fin 1 => 1) (Valid 1 0)).InFP := by
    apply (restrictedEvaluation_inFP_iff basis _ _ _
      (Valid 1 0) (fun _ h => h)).mpr
    have hv : FP (MixedCode.encoding.restrict (Valid 1 0))
        MixedCode.encoding Subtype.val :=
      fp_code_view _ _ _ (fun _ => rfl)
    apply (hv.comp hpower).congr
    intro g
    exact (singleton_evaluate g.val g.property m).symm
  apply hvalid.mono
  · rintro raw ⟨g, hd, hg⟩
    exact ⟨g, hd, hg.1⟩
  · intro _ _
    rfl

end PlanarHom.Complexity.MixedCode
