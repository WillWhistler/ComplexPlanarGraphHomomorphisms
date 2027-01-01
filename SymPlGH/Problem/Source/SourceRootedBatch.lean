module

public import SymPlGH.Reduction.SourceCertifiedBatchFiniteQuery
public import PlanarHom.RootedRestrictionReduction

/-!
# Costed rooted colour restriction

The source computes finitely many fixed rooted planar attachments and
their coefficients from a positive weighted homogeneous matrix. Each
attachment is a planar query in the original one-label language. The
root index and the complete graph word are part of the encoded input.
-/

@[expose] public section

noncomputable section
open Classical

namespace PlanarHom.RootedRestriction

open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open SymPlGH.Reduction.Exact

variable {C K : Type} [Fintype C] [Field K] [Algebra ℚ K]
  [LinearOrder K] [IsStrictOrderedRing K]
variable {dimension : ℕ}

/-- The rooted value on a raw pair. On the certified input subtype the
validity and root branches are true. -/
def rootedEvaluation (M : Matrix C C K) (w : C → K)
    (X : Set C) (input : ℕ × MixedCode) : K :=
  if hg : input.2.Valid 1 0 then
    if hr : input.1 < input.2.vertices then
      (input.2.toMultiGraph hg).rootRestricted ⟨input.1, hr⟩ M w X
    else 0
  else 0

/-- Positive weights supply the finite rooted tests. Their source TM2
preparation and recovery programs yield a typed finite-query reduction
from rooted evaluation to the original homogeneous planar language. -/
def rootedStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Matrix C C K) (w : C → K)
    (hw : ∀ i, 0 < w i) (X : Set C) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict
        RootedCodeMachines.inputEncoding.toFinEncoding
        (fun input : ℕ × MixedCode =>
          input.2.PlanarValid 1 0 ∧ input.1 < input.2.vertices))
      (SymPlGH.BitEncoding.restrict
        MixedCode.encoding.toFinEncoding (MixedCode.PlanarValid 1 0))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun input : {input : ℕ × MixedCode //
          input.2.PlanarValid 1 0 ∧ input.1 < input.2.vertices} =>
        rootedEvaluation M w X input.val)
      (fun graph : {graph : MixedCode // graph.PlanarValid 1 0} =>
        totalEvaluation (fun _ : Fin 1 => M)
          (fun label : Fin 0 => label.elim0) w graph.val) := by
  let data := exists_computed_root_queries M w hw X
  let graphs := Classical.choose (Classical.choose_spec data)
  let coefficients :=
    Classical.choose (Classical.choose_spec
      (Classical.choose_spec data))
  have correct := Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec data))
  apply sourceCertifiedPipelineFiniteQuery
    RootedCodeMachines.inputEncoding MixedCode.encoding
    PlanarHom.Complexity.BitEncoding.nat
    (numberFieldEncoding basis) (numberFieldEncoding basis)
    (fun input : ℕ × MixedCode =>
      input.2.PlanarValid 1 0 ∧ input.1 < input.2.vertices)
    (MixedCode.PlanarValid 1 0)
    (rootedEvaluation M w X)
    (totalEvaluation (fun _ : Fin 1 => M)
      (fun label : Fin 0 => label.elim0) w)
    (prepare graphs) (recover coefficients)
    (fp_prepare graphs) (fp_recover basis coefficients)
  · intro input hinput query hquery
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hquery
    exact RootedCodeMachines.attach_planarValid
      (graphs j).2.2.val (graphs j).2.2.property 0
      input.2 hinput.1 ⟨input.1, hinput.2⟩ (by decide)
  · intro input hinput
    have hcorrect := correct input.2 hinput.1
      ⟨input.1, hinput.2⟩
    rw [PlanarHom.MultiGraph.atRoot_restricted] at hcorrect
    have hrecover : recover coefficients
        ((prepare graphs input).1,
          (prepare graphs input).2.map
            (totalEvaluation (fun _ : Fin 1 => M)
              (fun label : Fin 0 => label.elim0) w)) =
        (input.2.toMultiGraph hinput.1.1).rootRestricted
          ⟨input.1, hinput.2⟩ M w X := by
      simp only [prepare, List.map_ofFn, recover_ofFn]
      exact hcorrect.symm
    simpa only [rootedEvaluation, dite_eq_left hinput.1.1,
      dite_eq_left hinput.2] using hrecover

end PlanarHom.RootedRestriction
