module

public import SymPlGH.Problem.Source.SourceRootedBatch
public import SymPlGH.Problem.Source.SourceConnectedBatch
public import PlanarHom.ConnectedColorRestrictionReduction
public import PlanarHom.FisherExpansionMachines

/-!
# Connected weighted colour restriction

For a nonempty connected planar graph, the source's colour-closed
submatrix value is one rooted restricted value at vertex zero. A
fixed finite attachment batch then evaluates that rooted value from
the original homogeneous weighted language.
-/

@[expose] public section

noncomputable section
open Classical

namespace PlanarHom.RootedRestriction

open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Reduction.Exact

variable {C K : Type} [Fintype C] [Field K] [Algebra ℚ K]
  [LinearOrder K] [IsStrictOrderedRing K]
variable {dimension : ℕ}

/-- One encoded root-index/graph pair queries a colour-closed submatrix
on a connected nonempty planar input. -/
def connectedSubmatrixToRootStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Matrix C C K) (hs : ∀ i j, M i j = M j i)
    (w : C → K) (X : Set C) (hX : ColorClosed M X) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        connectedValid)
      (SymPlGH.BitEncoding.restrict
        RootedCodeMachines.inputEncoding.toFinEncoding
        (fun input : ℕ × MixedCode =>
          input.2.PlanarValid 1 0 ∧ input.1 < input.2.vertices))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun graph : {graph : MixedCode // connectedValid graph} =>
        totalEvaluation
          (fun _ : Fin 1 => fun i j : X => M i.val j.val)
          (fun label : Fin 0 => label.elim0)
          (fun i : X => w i.val) graph.val)
      (fun input : {input : ℕ × MixedCode //
          input.2.PlanarValid 1 0 ∧ input.1 < input.2.vertices} =>
        rootedEvaluation M w X input.val) := by
  let pairEncoding := PlanarHom.Complexity.BitEncoding.nat.prod encoding
  let hpair : FP encoding pairEncoding
      (fun g : MixedCode => (0, g)) :=
    (fp_const encoding PlanarHom.Complexity.BitEncoding.nat 0).pair
      (fp_id encoding)
  have hqueries : FP encoding RootedCodeMachines.inputEncoding.list
      (fun g : MixedCode => [(0, g)]) := by
    exact hpair.comp
      (PlanarHom.FisherCodeMachines.fp_singleton
        RootedCodeMachines.inputEncoding)
  apply sourceCertifiedBatchFiniteQuery
    encoding RootedCodeMachines.inputEncoding
    (numberFieldEncoding basis) (numberFieldEncoding basis)
    connectedValid
    (fun input : ℕ × MixedCode =>
      input.2.PlanarValid 1 0 ∧ input.1 < input.2.vertices)
    (totalEvaluation
      (fun _ : Fin 1 => fun i j : X => M i.val j.val)
      (fun label : Fin 0 => label.elim0)
      (fun i : X => w i.val))
    (rootedEvaluation M w X)
    (fun g => [(0, g)]) (fun _ answers => answers.headD 0)
  · exact hqueries
  · exact (fp_snd encoding (numberFieldEncoding basis).list).comp
      (PlanarHom.ListDecompositionMachines.fp_headD
        (numberFieldEncoding basis) 0)
  · intro g hg query hquery
    have he : query = (0, g) := List.mem_singleton.mp hquery
    subst query
    exact ⟨hg.1, hg.2.2⟩
  · intro g hg
    simp only [List.map_singleton, List.headD_cons]
    rw [totalEvaluation_valid
      (fun _ : Fin 1 => fun i j : X => M i.val j.val)
      (fun label : Fin 0 => label.elim0)
      (fun i : X => w i.val) g hg.1.1]
    calc
      rootedEvaluation M w X (0, g) =
          (g.toMultiGraph hg.1.1).rootRestricted
            ⟨0, hg.2.2⟩ M w X := by
        simp only [rootedEvaluation, dite_eq_left hg.1.1,
          dite_eq_left hg.2.2]
      _ = (g.toMultiGraph hg.1.1).partition
          (fun i j : X => M i.val j.val)
          (fun i : X => w i.val) :=
        rootRestricted_eq_submatrix g hg.1.1 hg.2.1
          ⟨0, hg.2.2⟩ M hs w X hX
      _ = g.evaluate hg.1.1
          (fun _ : Fin 1 => fun i j : X => M i.val j.val)
          (fun label : Fin 0 => label.elim0)
          (fun i : X => w i.val) :=
        (evaluate_homogeneous g hg.1.1
          (fun i j : X => M i.val j.val)
          (fun i : X => w i.val)).symm

/-- The connected colour submatrix reduces to the original positive
weighted homogeneous problem through a source-paid rooted batch. -/
def connectedSubmatrixStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Matrix C C K) (hs : ∀ i j, M i j = M j i)
    (w : C → K) (hw : ∀ i, 0 < w i)
    (X : Set C) (hX : ColorClosed M X) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        connectedValid)
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid 1 0))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun graph : {graph : MixedCode // connectedValid graph} =>
        totalEvaluation
          (fun _ : Fin 1 => fun i j : X => M i.val j.val)
          (fun label : Fin 0 => label.elim0)
          (fun i : X => w i.val) graph.val)
      (fun graph : {graph : MixedCode // graph.PlanarValid 1 0} =>
        totalEvaluation (fun _ : Fin 1 => M)
          (fun label : Fin 0 => label.elim0) w graph.val) :=
  (rootedStructuredFiniteQuery basis M w hw X).comp
    (connectedSubmatrixToRootStructuredFiniteQuery
      basis M hs w X hX)

/-- Connected-component extraction extends the colour-closed
submatrix reduction to every planar multigraph, including the empty
graph and isolated vertices. -/
def submatrixStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Matrix C C K) (hs : ∀ i j, M i j = M j i)
    (w : C → K) (hw : ∀ i, 0 < w i)
    (X : Set C) (hX : ColorClosed M X) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid 1 0))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid 1 0))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun graph : {graph : MixedCode // graph.PlanarValid 1 0} =>
        totalEvaluation
          (fun _ : Fin 1 => fun i j : X => M i.val j.val)
          (fun label : Fin 0 => label.elim0)
          (fun i : X => w i.val) graph.val)
      (fun graph : {graph : MixedCode // graph.PlanarValid 1 0} =>
        totalEvaluation (fun _ : Fin 1 => M)
          (fun label : Fin 0 => label.elim0) w graph.val) :=
  (connectedSubmatrixStructuredFiniteQuery
    basis M hs w hw X hX).comp
      (PlanarHom.GraphComponentCode.componentStructuredFiniteQuery
        basis
        (fun _ : Fin 1 => fun i j : X => M i.val j.val)
        (fun label : Fin 0 => label.elim0)
        (fun i : X => w i.val))

end PlanarHom.RootedRestriction
