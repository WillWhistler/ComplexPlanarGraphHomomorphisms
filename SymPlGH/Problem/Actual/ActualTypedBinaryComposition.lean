module

public import SymPlGH.Problem.Actual.ActualBinaryFamilyPayment
public import SymPlGH.Problem.TypedBinaryCompositionValue
public import PlanarHom.TwoTerminalParallelStrip
public import PlanarHom.TwoTerminalSeriesStrip

/-!
# Series and parallel operations on actual typed binary gadgets

Each operation preserves the source primitive, private shore tags,
and the outer-face condition. Its signature is respectively a
restricted matrix product or an entrywise product.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement SymPlGH.TypedPendant
open PlanarHom PlanarHom.TwoTerminal PlanarHom.PrescribedDomains
open scoped Classical Matrix

namespace ActualBipartiteBinary

/-- An actual gadget from a planar two-terminal graph with typed vertices. -/
def ofFinite {V E : Type} [Fintype V] [Fintype E] {s t : Fin 2}
    (A : TwoTerminal V E) (tag : V → Fin 2) (plane : A.PlanarEdgeGadget)
    (cross : ∀ e, extend s t tag (A.src e) ≠ extend s t tag (A.dst e)) :
    ActualBipartiteBinary s t := by
  let v := Fintype.equivFin V
  let f := Fintype.equivFin E
  refine {
    privateVertices := Fintype.card V
    edges := Fintype.card E
    graph := A.reindexInternal v f
    privateTag := tag ∘ v.symm
    plane := A.reindexInternal_planar v f plane
    cross := ?_ }
  intro e
  have read (x : Bool ⊕ V) :
      extend s t (tag ∘ v.symm) (Equiv.sumCongr (Equiv.refl Bool) v x) = extend s t tag x := by
    rcases x with b | x
    · cases b <;> rfl
    · change tag (v.symm (v x)) = tag x
      rw [v.symm_apply_apply]
  change extend s t (tag ∘ v.symm) (Equiv.sumCongr (Equiv.refl Bool) v (A.src (f.symm e))) ≠
    extend s t (tag ∘ v.symm) (Equiv.sumCongr (Equiv.refl Bool) v (A.dst (f.symm e)))
  rw [read, read]
  exact cross (f.symm e)

def seriesTags {s m t : Fin 2} (A : ActualBipartiteBinary s m) (B : ActualBipartiteBinary m t) :
    PUnit ⊕ (Fin A.privateVertices ⊕ Fin B.privateVertices) → Fin 2 :=
  Sum.elim (fun _ => m) (Sum.elim A.privateTag B.privateTag)

/-- The series composition of two gadgets. -/
def series {s m t : Fin 2} (A : ActualBipartiteBinary s m) (B : ActualBipartiteBinary m t) :
    ActualBipartiteBinary s t := by
  refine ofFinite (A.graph.series B.graph) (seriesTags A B) (A.plane.series B.plane) ?_
  rintro (e | e)
  · simp only [TwoTerminal.series, Sum.elim_inl, extend_seriesLeft, seriesTags]
    exact A.cross e
  · simp only [TwoTerminal.series, Sum.elim_inr, extend_seriesRight, seriesTags]
    exact B.cross e

/-- The parallel composition of two gadgets. -/
def parallel {s t : Fin 2} (A B : ActualBipartiteBinary s t) :
    ActualBipartiteBinary s t := by
  refine ofFinite (A.graph.parallel B.graph) (Sum.elim A.privateTag B.privateTag)
    (A.plane.parallel B.plane) ?_
  rintro (e | e)
  · simpa only [TwoTerminal.parallel, Sum.elim_inl, extend_parallelLeft] using A.cross e
  · simpa only [TwoTerminal.parallel, Sum.elim_inr, extend_parallelRight] using B.cross e

end ActualBipartiteBinary

namespace TwinPhaseCompletionData

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)

private theorem actualBinaryValue_weighted {s t : Fin 2} (A : ActualBipartiteBinary s t)
    (x y : Fin (l+r)) :
    D.actualBinaryValue A x y = weightedBinaryInteraction A.graph
      (fun i => indicator (crossDomains l r (A.privateTag i))) (Matrix.of D.nativeTable) x y := by
  unfold actualBinaryValue nativeBinaryValue
  simp only [PlanarHom.TypedGadgetAppend.coloredDomainInteraction, weightedBinaryInteraction, Matrix.of_apply]
  exact Finset.sum_congr (by ext a; simp only [Finset.mem_univ]) (fun _ _ => rfl)

private theorem actualBinaryValue_ofFinite {V E : Type} [Fintype V] [Fintype E] {s t : Fin 2}
    (A : TwoTerminal V E) (tag : V → Fin 2) (plane : A.PlanarEdgeGadget)
    (cross : ∀ e, extend s t tag (A.src e) ≠ extend s t tag (A.dst e)) (x y : Fin (l+r)) :
    D.actualBinaryValue (ActualBipartiteBinary.ofFinite A tag plane cross) x y =
      weightedBinaryInteraction A (fun v => indicator (crossDomains l r (tag v))) (Matrix.of D.nativeTable) x y := by
  rw [D.actualBinaryValue_weighted]
  let W (v : V) := indicator (R:=F.K) (crossDomains l r (tag v))
  exact weightedBinaryInteraction_reindex A (Fintype.equivFin V) (Fintype.equivFin E)
    W (Matrix.of D.nativeTable) x y

/-- The actual binary value of a series composition is the restricted series table of the two
    actual binary values over the middle shore's cross domain. -/
theorem actualBinaryValue_series {s m t : Fin 2}
    (A : ActualBipartiteBinary s m) (B : ActualBipartiteBinary m t) (x y : Fin (l+r)) :
    D.actualBinaryValue (A.series B) x y =
      restrictedSeriesTable (D.actualBinaryValue A) (D.actualBinaryValue B) (crossDomains l r m) x y := by
  rw [ActualBipartiteBinary.series, D.actualBinaryValue_ofFinite]
  let u (i : Fin A.privateVertices) := indicator (R:=F.K) (crossDomains l r (A.privateTag i))
  let v (i : Fin B.privateVertices) := indicator (R:=F.K) (crossDomains l r (B.privateTag i))
  let w := indicator (R:=F.K) (crossDomains l r m)
  have weights : (fun i => indicator (R:=F.K) (crossDomains l r (ActualBipartiteBinary.seriesTags A B i))) =
      Sum.elim (fun _ => w) (Sum.elim u v) := by
    funext i
    rcases i with i | (i | i) <;> rfl
  first | rw [weights, weightedBinaryInteraction_series] | (rw [weights]; dsimp only; rw [weightedBinaryInteraction_series])
  simp only [restrictedSeriesTable, D.actualBinaryValue_weighted]
  rfl

/-- The actual binary value of a parallel composition is the entrywise product of the two actual
    binary values. -/
theorem actualBinaryValue_parallel {s t : Fin 2}
    (A B : ActualBipartiteBinary s t) (x y : Fin (l+r)) :
    D.actualBinaryValue (A.parallel B) x y = D.actualBinaryValue A x y * D.actualBinaryValue B x y := by
  rw [ActualBipartiteBinary.parallel, D.actualBinaryValue_ofFinite]
  let u (i : Fin A.privateVertices) := indicator (R:=F.K) (crossDomains l r (A.privateTag i))
  let v (i : Fin B.privateVertices) := indicator (R:=F.K) (crossDomains l r (B.privateTag i))
  have weights : (fun i => indicator (R:=F.K) (crossDomains l r ((Sum.elim A.privateTag B.privateTag) i))) =
      Sum.elim u v := by
    funext i
    rcases i with i | i <;> rfl
  first | rw [weights, weightedBinaryInteraction_parallel, D.actualBinaryValue_weighted, D.actualBinaryValue_weighted] | (rw [weights]; dsimp only; rw [weightedBinaryInteraction_parallel, D.actualBinaryValue_weighted, D.actualBinaryValue_weighted])

end TwinPhaseCompletionData
end SymPlGH.TwoSorted
