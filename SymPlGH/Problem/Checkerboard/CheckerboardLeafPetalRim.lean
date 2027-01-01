module

public import SymPlGH.Problem.Checkerboard.CheckerboardLeafPetalRoutes
public import SymPlGH.Problem.Checkerboard.CheckerboardLivePrimalTracks
public import SymPlGH.Problem.OppositePathEdges

/-!
# The literal directed rim of a selected leaf petal

Two old primal tree paths meet exactly at the live chart
midpoints. Every rim track is either one of the four original
active half-edges or a half-edge of the original primal forest.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode.CheckerboardLeafPetalRoutes

open Equiv Equiv.Perm Permutation PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn Set

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
variable {M : (current.componentPermutationSystem valid).LeafCut}
variable (routes : CheckerboardLeafPetalRoutes well valid origin state.2 M)
variable (read : source.CheckerboardForestRead well state current valid origin)
variable (mate : ∀ a, origin (current.pairing a) = source.pairing (origin a))

abbrev CheckerboardLeafPetalRim.orbit (d : Fin current.dartCount) : OrbitQuotient (current.rotationPermutation valid) := ⟦d⟧
open CheckerboardLeafPetalRim
abbrev CheckerboardLeafPetalRim.tree (d : Fin current.dartCount) :=
  checkerboardLiveVertexTree (well := well) origin state.2 (orbit (valid := valid) d)

private theorem tipBase_distinct : orbit (valid := valid) M.nextDart ≠ orbit (valid := valid) M.firstMate := by
  intro same
  have through : (current.rotationPermutation valid).SameCycle M.dart M.nextDart := ⟨1,by rw [zpow_one]; rfl⟩
  exact M.colouring.mate_at_differentVertex M.dart (through.trans (Quotient.exact same))

include read in
theorem twoTrees_disjoint :
    Disjoint (tree (well := well) (valid := valid) (origin := origin) (state := state) M.nextDart).vertices
      (tree (well := well) (valid := valid) (origin := origin) (state := state) M.firstMate).vertices := by
  apply Set.disjoint_left.mpr
  intro x onTip onBase
  have one := read.liveVertexTree_component (orbit (valid := valid) M.nextDart) x onTip
  have two := read.liveVertexTree_component (orbit (valid := valid) M.firstMate) x onBase
  exact tipBase_distinct (M := M) (read.primal.componentEmbedding.injective (Option.some.inj (one.symm.trans two)))

include read in
theorem midpoint_off_tree (chart vertex : Fin current.dartCount) :
    source.checkerboardMidpoint well (origin chart) ∉
      (tree (well := well) (valid := valid) (origin := origin) (state := state) vertex).vertices := by
  intro inside
  exact read.contours.fresh chart (Or.inl (checkerboardPrimalSteinerTree_point_shape
    (source.checkerboardPrimalEdges state.2) (checkerboardLiveVertexTerminals origin (orbit (valid := valid) vertex))
    (source.checkerboardMidpoint well (origin chart)) inside))

/-- The selected leaf's two exact primal paths form a simple
cycle in the original track graph. -/
def petalCycle : DirectedSimpleCycle (source.checkerboardTrackGraph well) := by
  let P := routes.tipPath read mate
  let Q := routes.basePath read mate
  have ends : P.vertex (Fin.last (2*routes.tip.count+2)) = Q.vertex 0 :=
    (routes.tipPath_finish read mate).trans (routes.basePath_start read mate).symm
  have returns : Q.vertex (Fin.last (2*routes.base.count+2)) = P.vertex 0 :=
    (routes.basePath_finish read mate).trans (routes.tipPath_start read mate).symm
  have apart (i : Fin (2*routes.tip.count+2)) (j : Fin (2*routes.base.count+2)) :
      P.vertex i.castSucc ≠ Q.vertex j.castSucc := by
    intro same
    rcases routes.tipPath_beforeLast read mate i with first | tip <;>
      rcases routes.basePath_beforeLast read mate j with last | base
    · apply edgeNames_distinct (M := M) read mate
      exact Sum.inl.inj (Sum.inr.inj (first.symm.trans (same.trans last)))
    · have readPoint : Q.vertex j.castSucc = source.checkerboardMidpoint well (origin M.nextDart) :=
        same.symm.trans first
      exact midpoint_off_tree read M.nextDart M.firstMate (readPoint ▸ base)
    · have readPoint : P.vertex i.castSucc = source.checkerboardMidpoint well (origin M.dart) :=
        same.trans last
      exact midpoint_off_tree read M.dart M.nextDart (readPoint ▸ tip)
    · exact Set.disjoint_left.mp (twoTrees_disjoint (M := M) read) tip (same.symm ▸ base)
  exact DirectedSimpleCycle.ofOppositePaths P Q (by omega) (by omega) ends returns apart
    (P.edgeApart_of_oppositePaths Q (by omega) returns apart)

end SymPlGH.Source.MapCode.CheckerboardLeafPetalRoutes
