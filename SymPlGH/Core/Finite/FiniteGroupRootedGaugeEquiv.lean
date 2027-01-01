module

public import SymPlGH.Core.Finite.FiniteGroupRootedGauge

/-!
# Rooted group-gauge change of variables

A rooted crossing tree gives an explicit equivalence between all
oriented edge labels and normalized potentials with residual labels
trivial on the selected tree darts. Paired-edge inversion and other
graph constraints can be imposed by restricting this equivalence.
-/

@[expose] public section

namespace SymPlGH.Core

variable {V D G : Type} [DecidableEq V] [Group G]

namespace RankedRootedTree

/-- Normalized gauge coordinates relative to a supplied rooted tree. -/
def GaugeChart
    (tree : RankedRootedTree V) (treeDart : V → D) : Type :=
  {chart : (V → G) × (D → G) //
    chart.1 tree.root = 1 ∧
    ∀ v, v ≠ tree.root → chart.2 (treeDart v) = 1}

/-- Oriented labels compatible with reversal of a physical edge. -/
def PairedLabels (reverse : D → D) (G : Type)
    [Group G] : Type :=
  {label : D → G //
    ∀ dart, label (reverse dart) = (label dart)⁻¹}

/-- Gauge charts whose residual labels retain the same reversal law. -/
def PairedGaugeChart
    (tree : RankedRootedTree V) (treeDart : V → D)
    (reverse : D → D) : Type :=
  {chart : tree.GaugeChart (G := G) treeDart //
    ∀ dart,
      chart.1.2 (reverse dart) =
        (chart.1.2 dart)⁻¹}

end RankedRootedTree

end SymPlGH.Core
