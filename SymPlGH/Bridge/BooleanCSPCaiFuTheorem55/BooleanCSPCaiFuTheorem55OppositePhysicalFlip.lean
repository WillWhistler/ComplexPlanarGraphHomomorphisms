module

public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55OuterPivot
public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55SecondPairNormalized

/-!
# Physical opposite-case pivot flips in the original cyclic order

The unit double-one block, obtained by a paid right mark in the
source presentation, flips the middle adjacent pair or the
nonadjacent second pair. Each operation is an actual all-right
four-port planar boundary; no numerical mate is assumed as a label.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (binaryXor)

noncomputable section

variable {K : Type} [Field K] {palette : Palette K 2}

/-- The exact physical middle-adjacent pair flip. -/
def caiFuTheorem55ActualMiddlePairFlip
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (block : PaletteFormalBoundary palette (fun _ : Fin 4 => true)) :
    PaletteFormalBoundary palette (fun _ : Fin 4 => false) :=
  caiFuActualAdjacentFlipPath 2 (by decide) [1] caps source block

/-- The exact physical nonadjacent `x₂,x₄` flip, with the
intervening `x₃` toggled twice. -/
def caiFuTheorem55ActualSecondPairFlip
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (block : PaletteFormalBoundary palette (fun _ : Fin 4 => true)) :
    PaletteFormalBoundary palette (fun _ : Fin 4 => false) :=
  caiFuActualAdjacentFlipPath 2 (by decide) [2,1] caps source block

/-- Literal middle mate table and exact unit scalar. -/
theorem caiFuTheorem55ActualMiddlePairFlip_value
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (block : PaletteFormalBoundary palette (fun _ : Fin 4 => true))
    (turn : ∀ v u x y : Fin 2,
      block.rotate.sourceValue ![v,u,x,y] =
        (1 : K) * (if u ≠ x then 1 else 0) *
          (if y ≠ v then 1 else 0)) :
    (caiFuTheorem55ActualMiddlePairFlip caps source block).sourceValue =
      caiFuFourMiddlePairFlippedTable 1 source.sourceValue := by
  funext word
  rw [caiFuTheorem55ActualMiddlePairFlip,
    caiFuActualAdjacentFlipPath_value 2 (by decide) [1]
      caps source block 1 turn]
  have flip : ∀ w : Fin 4 → Fin 2,
      binaryXor w (caiFuAdjacentPathMask 2 [1]) =
        ![w 0, caiFuPairFlipBit (w 1),
          caiFuPairFlipBit (w 2), w 3] := by decide
  simp only [one_pow, one_mul, flip, caiFuFourMiddlePairFlippedTable]

/-- Literal second mate table and exact unit scalar. -/
theorem caiFuTheorem55ActualSecondPairFlip_value
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (block : PaletteFormalBoundary palette (fun _ : Fin 4 => true))
    (turn : ∀ v u x y : Fin 2,
      block.rotate.sourceValue ![v,u,x,y] =
        (1 : K) * (if u ≠ x then 1 else 0) *
          (if y ≠ v then 1 else 0)) :
    (caiFuTheorem55ActualSecondPairFlip caps source block).sourceValue =
      caiFuFourSecondPairFlippedTable 1 source.sourceValue := by
  funext word
  rw [caiFuTheorem55ActualSecondPairFlip,
    caiFuActualAdjacentFlipPath_value 2 (by decide) [2,1]
      caps source block 1 turn]
  have flip : ∀ w : Fin 4 → Fin 2,
      binaryXor w (caiFuAdjacentPathMask 2 [2,1]) =
        ![w 0, caiFuPairFlipBit (w 1),
          w 2, caiFuPairFlipBit (w 3)] := by decide
  simp only [one_pow, one_mul, flip, caiFuFourSecondPairFlippedTable]

end

end SymPlGH.Bridge
