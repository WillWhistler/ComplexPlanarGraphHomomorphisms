module

public import SymPlGH.Problem.Ordered.OrderedRootedAttachment
public import SymPlGH.Problem.Ordinary.OrdinaryBoundaryPowerLabels
public import SymPlGH.Problem.SplitGraphBoundaryFrame
public import PlanarHom.RootedLoop
public import SymPlGH.FiniteType.Basic

/-!
# One loop at every vertex of an ordered port drawing

See Lemma 6.7: every such tensor is read physically by adding `k` loops at a
vertex. A graph with an ordered port drawing keeps
one after a loop is attached at every vertex (`withLoops`,
`OrderedPortDrawing.nonempty_withLoops`); replicating its occurrences gives
every family of edge and loop multiplicities. For the matrix `M`, the
pinned value with the entrywise powers `M^{∘ k_e}` is an ordinary marked
tensor (`pinnedValue_mem_ordinaryMarkedTensors`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Parity

open PlanarHom PlanarHom.MultiGraph SymPlGH SymPlGH.FiniteType unitInterval
open scoped BigOperators Classical

variable {V E : Type}

/-- The graph with one loop added at every vertex. -/
def withLoops (G : MultiGraph V E) : MultiGraph V (E ⊕ V) where
  src := Sum.elim G.src id
  dst := Sum.elim G.dst id

/-- The rooted single loop with its root as the only port, drawn above the
axis (from `RootedGraph.singleLoopDrawing`, coordinates exchanged). -/
def loopPortDrawing : OrderedBoundaryDrawing (rootedPortGraph RootedGraph.singleLoop) := by
  let D := RootedGraph.singleLoopDrawing.transport (rootedPortEquiv RootedGraph.singleLoop)
  refine ⟨{
    point := fun v => (D.point v).swap
    point_injective := fun _ _ h => D.point_injective (congrArg Prod.swap h)
    curve := fun e => ⟨fun t => (D.curve e t).swap, continuous_swap.comp (D.curve e).continuous⟩
    curve_zero := fun e => congrArg Prod.swap (D.curve_zero e)
    curve_one := fun e => congrArg Prod.swap (D.curve_one e)
    interior_injective := fun e f s t hs ht h => D.interior_injective e f s t hs ht (congrArg Prod.swap h)
    interior_avoids := fun e t ht v h => D.interior_avoids e t ht v (congrArg Prod.swap h)
  }, ?_, ?_, ?_, ?_⟩
  · intro p
    rfl
  · intro p q h
    rw [Subsingleton.elim p q] at h
    exact (lt_irrefl q h).elim
  · intro v
    exact v.elim0
  · intro e t inside
    change 0 < (t : ℝ) * (1 - (t : ℝ))
    exact mul_pos inside.1 (sub_pos.mpr inside.2)

/-- The family of loops attached at every vertex is the loop graph. -/
def loopEquiv (G : MultiGraph V E) :
    IncidenceEquiv (G.attachFamily (fun v : V => v) (fun _ => RootedGraph.singleLoop)) (withLoops G) where
  vertex := @Equiv.sumEmpty V (Σ _ : V, Fin 0) ⟨fun p => p.2.elim0⟩
  edge := Equiv.sumCongr (Equiv.refl E) ((Equiv.sigmaEquivProd V (Fin 1)).trans (Equiv.prodUnique V (Fin 1)))
  src_eq e := by
    rcases e with e | ⟨v, k⟩
    · rfl
    · rfl
  dst_eq e := by
    rcases e with e | ⟨v, k⟩
    · rfl
    · rfl

/-- **An ordered port drawing survives a loop at every vertex.** -/
theorem OrderedPortDrawing.nonempty_withLoops [Finite V] [Fintype V] [Finite E] {n : ℕ}
    {G : MultiGraph V E} {ports : Fin n ↪ V} (D : OrderedPortDrawing G ports) :
    Nonempty (OrderedPortDrawing (withLoops G) ports) := by
  obtain ⟨out⟩ := D.nonempty_attachFamily (fun v : V => v) (fun _ => RootedGraph.singleLoop)
    (fun _ => ⟨loopPortDrawing⟩)
  exact ⟨out.transport (loopEquiv G)⟩

/-- **Pinned values of ordered port graphs are ordinary marked tensors**,
with any multiplicity at every occurrence. -/
theorem pinnedValue_mem_ordinaryMarkedTensors {C K : Type} [Fintype C] [Field K] (M : Matrix C C K)
    {VV EE : Type} [Fintype VV] [Fintype EE] [DecidableEq VV] (G : MultiGraph VV EE)
    (ports : Fin 2 ↪ VV) (D : OrderedPortDrawing G ports) (copies : EE → ℕ) :
    (fun pins : Fin 2 → C =>
      pinnedPlaneGraphValue G (fun e => Matrix.of fun i j => M i j ^ copies e) ports pins) ∈
      ordinaryMarkedTensors M 2 := by
  let D2 := OrderedBoundaryDrawing.ofPorts D.drawing ports D.nonnegative D.curves D.axis D.order
  have h := orderedBoundaryGraphValues_replicate ({M} : Set (Matrix C C K)) (reindexOrderedPorts G ports) D2
    (fun _ => M) (fun _ => rfl) copies
  convert h using 1
  funext pins
  exact pinnedPlaneGraphValue_eq_orderedBoundaryValue G _ ports pins

end SymPlGH.Evaluation.Parity
