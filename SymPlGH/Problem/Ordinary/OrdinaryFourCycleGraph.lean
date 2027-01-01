module

public import SymPlGH.Problem.Ordinary.OrdinaryHadamardCycle
public import SymPlGH.Problem.ClosedBoundaryPairValue
public import SymPlGH.Problem.Ordered.OrderedGraphDrawing
public import SymPlGH.Problem.BoundaryArrayWitness
public import PlanarHom.PlanarStretchDegree

/-!
# Actual four-cycle in the ordinary symmetric graph palette

All vertices are exposed in the contour order `(b,a,c,d)`. Each
conjugate edge is replaced by a positive parallel power of the same
original matrix. The drawing keeps each port and every edge
occurrence of the resulting ordinary multigraph.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarCounting.Statement
open SymPlGH.TwoSorted.AllBoundaryFourCycle (plane ports plane_ordered)
open SymPlGH.GHStatement (finiteOrderPhase_conjugate_eq_power)
open scoped Matrix Classical

variable {q : ℕ} (P : GHStatement.Presentation q) (period : ℕ)

private theorem all_cycle_ports : Function.Surjective ports := by
  rintro (i | i) <;> fin_cases i
  · exact ⟨1, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩

private abbrev cycleGraph :=
  toPlanarHomGraph (plane.val.toGraph (Classical.choose plane.property))

private def cycleCopies (e : Fin 4) : ℕ := ![1, period-1, 1, period-1] e

private def cycleSource : Fin 4 → Fin 4 := ![1, 3, 3, 1]
private def cycleTarget : Fin 4 → Fin 4 := ![0, 0, 2, 2]

/-- The ordinary tensor of the replicated four-cycle, over the
original symmetric interaction and original exact coefficient field. -/
def ordinaryFourCycleTensor (pins : Fin 4 → Fin q) : P.field.K :=
  P.interaction.table (pins 1) (pins 0) *
  P.interaction.table (pins 3) (pins 0) ^ (period-1) *
  P.interaction.table (pins 3) (pins 2) *
  P.interaction.table (pins 1) (pins 2) ^ (period-1)

/-- The original four-cycle graph, with its exact ordered boundary
and the degree of every vertex after the parallel expansions. -/
theorem ordinaryFourCycleTensor_withOrderedDegree :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : PlanarHom.MultiGraph (Fin 4 ⊕ V) E),
      Nonempty (OrderedBoundaryDrawing G) ∧
      (∀ v, G.degree v = 1 + (period - 1)) ∧
      ordinaryFourCycleTensor P period =
        boundaryGraphValue G (fun _ => Matrix.of P.interaction.table) (fun _ => 1) := by
  let count := cycleCopies period
  let H := cycleGraph.replicateOccurrences count
  let U := {v : Fin 2 ⊕ Fin 2 // v ∉ Set.range ports}
  let X : PlanarHom.MultiGraph (Fin 4 ⊕ U) (Σ e : Fin 4, Fin (count e)) := reindexOrderedPorts H ports
  let _ : IsEmpty U := ⟨fun u => u.property (all_cycle_ports u.val)⟩
  obtain ⟨drawing, points, inside, axis, ordered⟩ := plane_ordered
  obtain ⟨out, keep, curves⟩ := drawing.exists_replicateDrawing_upperHalfPlane points inside count
  let orderedDrawing := OrderedBoundaryDrawing.ofPorts out ports
    (fun v => by rw [keep]; exact points v) curves (fun i => by rw [keep]; exact axis i)
    (by rw [keep]; exact ordered)
  have src (e : Fin 4) : cycleGraph.src e = ports (cycleSource e) := by
    fin_cases e <;> rfl
  have dst (e : Fin 4) : cycleGraph.dst e = ports (cycleTarget e) := by
    fin_cases e <;> rfl
  have source (e : Σ a, Fin (count a)) : X.src e = .inl (cycleSource e.1) := by
    change (orderedPortVertexEquiv ports).symm (cycleGraph.src e.1) = _
    simp only [src, ← orderedPortVertexEquiv_port, Equiv.symm_apply_apply]
  have target (e : Σ a, Fin (count a)) : X.dst e = .inl (cycleTarget e.1) := by
    change (orderedPortVertexEquiv ports).symm (cycleGraph.dst e.1) = _
    simp only [dst, ← orderedPortVertexEquiv_port, Equiv.symm_apply_apply]
  refine ⟨U, (Σ e, Fin (count e)), inferInstance, inferInstance, X,
    ⟨orderedDrawing⟩, ?_, ?_⟩
  · rintro (i | v)
    · change X.degree (.inl i) = _
      simp only [PlanarHom.MultiGraph.degree, Finset.card_eq_sum_ones, Finset.sum_filter,
        source, target, Sum.inl.injEq, Fintype.sum_sigma]
      have lanes (slot : Fin 4 → Fin 4) :
          (∑ e : Fin 4, ∑ _ : Fin (count e), if slot e = i then 1 else 0) =
            ∑ e : Fin 4, if slot e = i then count e else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases hit : slot e = i <;> simp [hit]
      change (∑ e : Fin 4, ∑ _ : Fin (count e), if cycleSource e = i then 1 else 0) +
        (∑ e : Fin 4, ∑ _ : Fin (count e), if cycleTarget e = i then 1 else 0) = _
      rw [lanes cycleSource,lanes cycleTarget]
      fin_cases i <;> simp [Fin.sum_univ_four,count,cycleCopies,cycleSource,cycleTarget,Nat.add_comm]
    · exact isEmptyElim v
  ext pins
  simp only [boundaryGraphValue, Finset.prod_const_one, one_mul, source, target,
    Fintype.sum_unique, Matrix.of_apply, Fintype.prod_sigma, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [Fin.prod_univ_four]
  let M := P.interaction.table
  change _ = M (pins 1) (pins 0)^1 * M (pins 3) (pins 0)^(period-1) *
    M (pins 3) (pins 2)^1 * M (pins 1) (pins 2)^(period-1)
  rw [pow_one, pow_one]
  rfl

/-- The normalized four-cycle comes from the ordinary palette
containing only the original interaction. No distinct colour sort is
introduced when the same drawing is used. -/
theorem ordinaryFourCycleTensor_actual :
    ordinaryFourCycleTensor P period ∈
      orderedBoundaryGraphValues ({Matrix.of P.interaction.table} : Set (Matrix (Fin q) (Fin q) P.field.K)) 4 := by
  obtain ⟨V,E,_,_,G,drawing,_,read⟩ := ordinaryFourCycleTensor_withOrderedDegree P period
  exact ⟨V,E,inferInstance,inferInstance,G,drawing,fun _ => Matrix.of P.interaction.table,
    fun _ => Set.mem_singleton _,read⟩

end SymPlGH
