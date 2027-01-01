module

public import SymPlGH.Problem.Initial.InitialRightSiteMeasuredOrder

/-!
# Measured grouped ports of an original rotation row

A numbered group word reads the actual geometric cap when its
successor is the original measured rotation and its letters name
each retained half occurrence once.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Bridge.RotationWheel

open SymPlGH.TwoSorted PlanarHom MultiGraph PlaneDrawing Kasteleyn PlanarityLRRealization
open PlanarHom.PlaneOrientation PlanarHom.MultiGraph.RibbonDrawing
open SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.TwoSorted.NativeSourceOneRoster
open scoped Classical

variable {V E : Type} {G : MultiGraph V E} [Finite E] [DecidableEq (Dart E)]
  {R : RotationRows G} (M : MeasuredPlaneDrawing R) (A : ExactRibbonAtlas M.drawing.subdivide) (v : V)
  {m b : ℕ} (caps : Fin m × Fin b ≃ {a : Dart (E × Bool) // (G.subdivide.dartPair a).1 = Sum.inl v})

local notation "old" => G.subdivideOriginalDartEquiv v
local notation "ports" => (finProdFinEquiv.symm.trans (caps)).trans (old)
local notation "word" => fun i : Fin (m*b) => (ports i).val

end SymPlGH.Bridge.RotationWheel
