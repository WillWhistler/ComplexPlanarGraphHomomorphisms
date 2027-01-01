module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57ThreePointTernary
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma47AdjacentMergeBoundary
public import SymPlGH.Problem.Binary.BinaryIndicatorXorMerge

/-!
# The unit-pair case with top value minus one

With every even pair coefficient equal to one, an adjacent parity
merge cancels exactly the ternary word `011`. The three surviving
coefficients are all two. The two-copy diagonal has ratio two.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.GHStatement

variable {K : Type} [Field K] {palette : Palette K 2}

/-- The symmetric `[1,0,1,0,−1]` row gives a scaled actual
`[1,0,2]` using the left parity and the two unit equality wires. -/
theorem caiFuTheorem57AllPairsOne_topNegOne_exists_diagonal
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (leftWire : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (rightWire : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (gate : PaletteFormalBoundary palette (fun _ : Fin 3 => true))
    (leftWireValue : ∀ x y : Fin 2, leftWire.sourceValue ![x,y] = if x = y then 1 else 0)
    (rightWireValue : ∀ x y : Fin 2, rightWire.sourceValue ![x,y] = if x = y then 1 else 0)
    (gateValue : ∀ output x y : Fin 2, gate.sourceValue ![output,x,y] =
      if (x.val + y.val + output.val) % 2 = 0 then 1 else 0)
    (even : ∀ word, booleanHammingWeight word % 2 = 1 → source.sourceValue word = 0)
    (vacuum : source.sourceValue ![0,0,0,0] = 1)
    (pairs : ∀ word : Fin 4 → Fin 2, booleanHammingWeight word = 2 → source.sourceValue word = 1)
    (top : source.sourceValue ![1,1,1,1] = -1) :
    ∃ cap : PaletteFormalBoundary palette (fun _ : Fin 2 => false),
      ∀ x y : Fin 2, cap.sourceValue ![x,y] = if x = y then if x = 0 then 4 else 8 else 0 := by
  let row := caiFuActualAdjacentParityMergeRightBoundary 2 (by decide) 0 source gate rightWire
  have rowTable (word : Fin 3 → Fin 2) : row.sourceValue word = caiFuXorMergeValue source.sourceValue word := by
    have value := caiFuActualAdjacentParityMergeRightBoundary_xor 2 (by decide) 0 source gate
      gateValue rightWire rightWireValue (Fin.tail word) (word 0)
    simpa only [Fin.cons_self_tail, rotateAssignmentN_zero, caiFuXorMergeValue, caiFuXorMergeLift,
      zero_add] using value
  have rowEven (word : Fin 3 → Fin 2) (odd : booleanHammingWeight word % 2 = 1) : row.sourceValue word = 0 := by
    rw [rowTable]
    exact caiFuXorMergeValue_parity source.sourceValue 0 (fun x hn => even x (by omega)) word (by omega)
  have read (a b c : Fin 2) :
      row.sourceValue ![a,b,c] = source.sourceValue ![0,a,b,c] + source.sourceValue ![1,1+a,b,c] := by
    rw [rowTable]
    change source.sourceValue ![0,0+a,b,c] + source.sourceValue ![1,1+a,b,c] = _
    rw [zero_add]
  have v000 : row.sourceValue ![0,0,0] = 2 := by
    rw [read, add_zero, vacuum, pairs ![1,1,0,0] (by decide)]
    norm_num
  have v011 : row.sourceValue ![0,1,1] = 0 := by
    rw [read, add_zero, pairs ![0,0,1,1] (by decide), top]
    ring
  have v101 : row.sourceValue ![1,0,1] = 2 := by
    rw [read, show (1 : Fin 2) + 1 = 0 by decide, pairs ![0,1,0,1] (by decide), pairs ![1,0,0,1] (by decide)]
    norm_num
  have v110 : row.sourceValue ![1,1,0] = 2 := by
    rw [read, show (1 : Fin 2) + 1 = 0 by decide, pairs ![0,1,1,0] (by decide), pairs ![1,0,1,0] (by decide)]
    norm_num
  refine ⟨caiFuTwoCopyPhysical palette row row leftWire leftWire, fun x y => ?_⟩
  have value := caiFuAlignedThreePointEvenTernary_diagonal row leftWire leftWireValue
    2 v000 v011 v101 v110 rowEven x y
  norm_num at value
  exact value

end SymPlGH.Bridge
