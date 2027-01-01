module

public import SymPlGH.Bridge.Map.MapNumericFaceCrossingTree
public import SymPlGH.Core.Finite.FiniteGroupRootedGaugeEquiv

/-!
# Group face gauges on connected finite maps

The numeric face-crossing tree supplies the parent data for the
noncommutative rooted gauge chart. Each selected dart has residual
label one, while every original dart label is reconstructed exactly.
Paired inverse labels give paired inverse residual labels.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Core
open scoped Classical

variable {G : Type} [Group G]

noncomputable instance pairedLabelsFintype
    (code : MapCode) [Fintype G] :
    Fintype (RankedRootedTree.PairedLabels code.pairing G) := by
  classical
  unfold RankedRootedTree.PairedLabels
  infer_instance

noncomputable instance pairedGaugeChartFintype
    (code : MapCode) (tree : RankedRootedTree (NumericFace code))
    (treeDart : NumericFace code → Fin code.dartCount)
    [Fintype G] :
    Fintype (tree.PairedGaugeChart (G := G)
      treeDart code.pairing) := by
  classical
  unfold RankedRootedTree.PairedGaugeChart
    RankedRootedTree.GaugeChart
  infer_instance

end SymPlGH.Bridge
