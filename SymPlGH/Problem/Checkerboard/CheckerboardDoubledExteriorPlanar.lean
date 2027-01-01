module

public import SymPlGH.Problem.Checkerboard.CheckerboardDoubledExterior
public import SymPlGH.Bridge.RotationWheelPlanarity
public import SymPlGH.Bridge.RotationContourGlobalEuler
public import PlanarHom.ParallelSourceEuler

/-!
# Place the doubled checkerboard directly from a planar rotation

The parallel copies use the checked face and Euler formulas.
The rotation wheel then supplies one actual drawing whose white
outer-dart addresses approach every black curve through its retained
skeleton and black spokes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationWheel

open Classical Set PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.FinitePermutationCycles
open SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Bridge.RotationContour

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq (Dart E)] {G : MultiGraph V E}
variable (R : RotationRows G)

abbrev CheckerboardDoubledExteriorPlanar.incident (v : V) := ∃ a : Dart E, (G.dartPair a).1 = v
open CheckerboardDoubledExteriorPlanar

variable (nonisolated : ∀ v, incident (G := G) v)

variable (black : Dart E → Bool)
variable (contrasts : ∀ a : Dart E, black (a.1,!a.2) = !black a)
variable (faces : ∀ a : Dart E, black ((R.rotation * reversePerm E) a) = black a)

end SymPlGH.Bridge.RotationWheel
