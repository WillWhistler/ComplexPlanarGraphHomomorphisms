module

public import SymPlGH.Even.Direct.White.WhitePetalState
public import SymPlGH.Even.Direct.Core.CoreTag2

/-!
# The scalar of the move of tag 4 at a state and a row

Lemmas 14.11, 14.20 and 14.23. The move of a white
leaf petal whose hub has degree at least four fuses the interior of the petal on the bundled drawing when the petal is
not bare, and the fusion takes its disk (`ReplayTable.Tag4Fuses`). At a hub of degree two the corner of the leaf is a
black leaf petal and the move is the move of that petal. The scalar of the move at a state and a row
(`CoreProg.tag4CoreScale`) is read off the map and the table of the row: `q` to the exponent of the black leaf petal at
the corner of the leaf at a hub of degree two, and the scale of the move of the white petal otherwise.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The fusion of the interior of a white petal takes its disk** (for Lemma 14.13): when the petal is
not bare, the fusion of the interior of the bundled drawing through the outer ribbon of the loop takes its disk. -/
def Tag4Fuses (X : T.FoldedExtraction) (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d base : ℕ) (m : Macro) : Prop :=
  ¬Tag4Bare M stem fringe d →
    X.FuseTakes (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
      (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
      [(sweepName base 4 1, false)]

end ReplayTable

namespace CoreProg

open SymPlGH.Record SymPlGH.Record.Direct

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {G : Type} [CommGroup G] {k : ℕ}

/-- **The scalar of the move of tag 4 at a state and a row** (for Lemma 14.13): on the map and the
table read off the drawing and the row, at the dart `d` of the row, `q` to the exponent of the black leaf petal at the
corner `rot d` of the leaf when the hub has degree two, and the scale of the move of the white petal otherwise. -/
def tag4CoreScale (X : T.FoldedExtraction) (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) : K :=
  if (readMap (ofTable T) s.1.1.2.2 step).rot ((readMap (ofTable T) s.1.1.2.2 step).rot
      ((readMap (ofTable T) s.1.1.2.2 step).pair (stepDart step))) =
      (readMap (ofTable T) s.1.1.2.2 step).pair (stepDart step) then
    (T.q : K) ^ tag2Exp (readMap (ofTable T) s.1.1.2.2 step) (tabHostIn (readDataTab (ofTable T) s.1.1.2.2 step))
      (tabFringe (readDataTab (ofTable T) s.1.1.2.2 step)) ((readMap (ofTable T) s.1.1.2.2 step).rot (stepDart step))
      s.1.freshBase
  else
    T.tag4Scale X (readMap (ofTable T) s.1.1.2.2 step) (tabHostIn (readDataTab (ofTable T) s.1.1.2.2 step))
      (tabLegs (readDataTab (ofTable T) s.1.1.2.2 step)) (tabRoot (readDataTab (ofTable T) s.1.1.2.2 step))
      (tabStem (readDataTab (ofTable T) s.1.1.2.2 step)) (tabFringe (readDataTab (ofTable T) s.1.1.2.2 step))
      (stepDart step) s.1.freshBase s.1.1

end CoreProg

end SymPlGH.Record.Direct
