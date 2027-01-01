module

public import SymPlGH.Problem.Ising.IsingTwoWeightInterpolation
public import PlanarHom.FKTIsingTractability
public import PlanarHom.PlanarRibbonExistence

/-!
# Rational FKT samples for two labelled edge classes

Parallel-copying label zero and label one independently keeps the graph
planar. The fixed rational Fisher/FKT evaluator at weight two then gives
the two-label Ising value at the geometric sample pair `(2^i, 2^j)`.
This theorem concerns the source mixed graph; translating a public edge
mask into that graph is a separate physical compiler.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace PlanarHom.Complexity.MixedCode

open PlanarHom.Complexity
open scoped BigOperators

/-- With no unary occurrences, a constant binary matrix has the same
value as the ordinary graph partition function for any number of
admissible binary labels. -/
theorem evaluate_uniform_no_unaries
    {C R : Type} [Fintype C] [CommSemiring R]
    {binaryTypes : ℕ} (graph : MixedCode)
    (hvalid : graph.Valid binaryTypes 0)
    (matrix : Matrix C C R) :
    graph.evaluate hvalid
      (fun _ : Fin binaryTypes => matrix)
      (fun label : Fin 0 => Fin.elim0 label)
      (fun _ => 1) =
    (graph.toMultiGraph hvalid).partition matrix (fun _ => 1) := by
  classical
  have hunaries : graph.unaries = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro unary hunary
    exact Nat.not_lt_zero _ (hvalid.2 unary hunary).2
  unfold evaluate PlanarHom.MultiGraph.partition
    PlanarHom.MultiGraph.assignmentWeight
  rw [hunaries]
  simp only [List.map_nil, List.prod_nil, mul_one,
    Finset.prod_const_one, one_mul]
  apply Finset.sum_congr
  · ext assignment
    simp
  intro assignment _
  rw [← Fin.prod_univ_fun_getElem]
  apply Finset.prod_congr rfl
  intro edge _
  have hv := hvalid.1 (graph.edges.get edge) (List.get_mem _ _)
  simp only [List.get_eq_getElem] at hv
  simp only [binaryValue, toMultiGraph,
    List.get_eq_getElem, dite_eq_left hv]

end PlanarHom.Complexity.MixedCode

namespace SymPlGH.GHStatement

open PlanarHom.Complexity
open scoped BigOperators

/-- Two labels with one Ising off-diagonal weight apiece. -/
def twoLabelIsingMatrix
    (first second : ℚ) (label : Fin 2) : Matrix Bool Bool ℚ :=
  PlanarHom.FKTIsingMachines.matrix
    (if label.val = 0 then first else second)

/-- One rational FKT run on the physically thickened two-label graph is
the exact Ising sum with independent geometric edge weights. -/
theorem rationalFKT_twoLabel_sample
    (graph : MixedCode) (hplanar : graph.PlanarValid 2 0)
    (firstCopies secondCopies : ℕ) :
    PlanarHom.FKTIsingMachines.value (2 : ℚ)
        ((graph.parallelLabel 0 firstCopies).parallelLabel 1 secondCopies) =
      graph.evaluate hplanar.1
        (twoLabelIsingMatrix ((2 : ℚ) ^ firstCopies)
          ((2 : ℚ) ^ secondCopies))
        (fun label : Fin 0 => Fin.elim0 label)
        (fun _ => 1) := by
  let firstGraph := graph.parallelLabel 0 firstCopies
  let finalGraph := firstGraph.parallelLabel 1 secondCopies
  have hfirst : firstGraph.PlanarValid 2 0 :=
    hplanar.parallelLabel 0 firstCopies
  have hfinal : finalGraph.PlanarValid 2 0 :=
    hfirst.parallelLabel 1 secondCopies
  have hnonzero :
      (1 : ℝ) + (algebraMap ℚ ℝ) (2 : ℚ) ≠ 0 := by norm_num
  have hmatrix :
      (fun label : Fin 2 => fun first second : Bool =>
        if label.val = 0 then
          (if label.val = 1 then
            PlanarHom.FKTIsingMachines.matrix (2 : ℚ) first second ^
              secondCopies
          else PlanarHom.FKTIsingMachines.matrix (2 : ℚ) first second) ^
            firstCopies
        else if label.val = 1 then
          PlanarHom.FKTIsingMachines.matrix (2 : ℚ) first second ^
            secondCopies
        else PlanarHom.FKTIsingMachines.matrix (2 : ℚ) first second) =
      twoLabelIsingMatrix ((2 : ℚ) ^ firstCopies)
        ((2 : ℚ) ^ secondCopies) := by
    funext label first second
    fin_cases label <;> cases first <;> cases second <;>
      simp [twoLabelIsingMatrix, PlanarHom.FKTIsingMachines.matrix]
  calc
    PlanarHom.FKTIsingMachines.value (2 : ℚ) finalGraph =
        (finalGraph.toMultiGraph hfinal.1).partition
          (PlanarHom.FKTIsingMachines.matrix (2 : ℚ))
          (fun _ => 1) :=
      PlanarHom.FKTIsingMachines.value_eq_partition
        PlanarHom.ProperColoringPottsReduction.rationalBasis
        (algebraMap ℚ ℝ) hfinal (2 : ℚ) hnonzero
    _ = finalGraph.evaluate hfinal.1
          (fun _ : Fin 2 => PlanarHom.FKTIsingMachines.matrix (2 : ℚ))
          (fun label : Fin 0 => Fin.elim0 label)
          (fun _ => 1) :=
      (MixedCode.evaluate_uniform_no_unaries finalGraph hfinal.1
        (PlanarHom.FKTIsingMachines.matrix (2 : ℚ))).symm
    _ = firstGraph.evaluate hfirst.1
          (fun label : Fin 2 => fun first second : Bool =>
            if label.val = 1 then
              PlanarHom.FKTIsingMachines.matrix (2 : ℚ) first second ^
                secondCopies
            else PlanarHom.FKTIsingMachines.matrix (2 : ℚ) first second)
          (fun label : Fin 0 => Fin.elim0 label)
          (fun _ => 1) :=
      MixedCode.evaluate_parallelLabel firstGraph hfirst.1 1 secondCopies
        (fun _ : Fin 2 => PlanarHom.FKTIsingMachines.matrix (2 : ℚ))
        (fun label : Fin 0 => Fin.elim0 label) (fun _ => 1)
    _ = graph.evaluate hplanar.1
          (twoLabelIsingMatrix ((2 : ℚ) ^ firstCopies)
            ((2 : ℚ) ^ secondCopies))
          (fun label : Fin 0 => Fin.elim0 label)
          (fun _ => 1) := by
      rw [MixedCode.evaluate_parallelLabel graph hplanar.1 0 firstCopies]
      exact congrArg
        (fun matrix : Fin 2 → Matrix Bool Bool ℚ =>
          graph.evaluate hplanar.1 matrix
            (fun label : Fin 0 => Fin.elim0 label) (fun _ => 1))
        hmatrix

end SymPlGH.GHStatement
