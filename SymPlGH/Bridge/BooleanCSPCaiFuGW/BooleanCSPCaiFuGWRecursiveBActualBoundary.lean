module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGWM2PaidPower
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGWF2DegreeFourActualBoundary

/-!
# Planar same-shore binary factors for the specified-degree recursion

Starting from the checked four-port F₂ network, attach one more named
right binary generator between adjacent exposed ports of opposite EQ
vertices. The two surviving left-shore ports have the exact matrix
`G(x,y)^(k-1)` at equality degree k = 3 or 4. The boundary operations
carry literal physical port order and outer-plane planarity.
-/

@[expose] public section

namespace SymPlGH.Bridge
open SymPlGH.Statement SymPlGH.Diagram.HalfEdge
variable {K : Type} [Field K]

/-- The degree-three same-shore factor before relabelling. -/
def guoWilliamsRecursiveBThreeRaw (a b : K) :=
  ((guoWilliamsF2ActualBoundary a b).attachTwoPortAtFirst
    (guoWilliamsF2GeneratorBoundary a b) (by decide)).closeAdjacentCanonical
    (3 : Fin 4) (0 : Fin 4) (2 : Fin 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The degree-four same-shore factor before relabelling. -/
def guoWilliamsRecursiveBFourRaw (a b : K) :=
  ((guoWilliamsF2DegreeFourActualBoundary a b).attachTwoPortAtFirst
    (guoWilliamsF2GeneratorBoundary a b) (by decide)).closeAdjacentCanonical
    (3 : Fin 4) (0 : Fin 4) (2 : Fin 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The degree-three same-shore binary factor. -/
def guoWilliamsRecursiveBThree (a b : K) :
    PaletteFormalBoundary (guoWilliamsF2Palette a b)
      (fun _ : Fin 2 => true) :=
  (guoWilliamsRecursiveBThreeRaw a b).relabelColour (by
    funext i
    fin_cases i <;> decide)

/-- The degree-four same-shore binary factor. -/
def guoWilliamsRecursiveBFour (a b : K) :
    PaletteFormalBoundary (guoWilliamsF2Palette a b)
      (fun _ : Fin 2 => true) :=
  (guoWilliamsRecursiveBFourRaw a b).relabelColour (by
    funext i
    fin_cases i <;> decide)

/-- The extra parallel path contracts the host with a box on two ports. -/
theorem guoWilliamsExtraParallelPathRaw_value
    (palette : Palette K 2)
    (host : PaletteFormalBoundary palette (fun _ : Fin 4 => true))
    (box : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (x y : Fin 2) :
    ((host.attachTwoPortAtFirst box (by decide)).closeAdjacentCanonical
      (3 : Fin 4) (0 : Fin 4) (2 : Fin 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).sourceValue
        ![x,y] =
      ∑ z : Fin 2, ∑ w : Fin 2,
        host.sourceValue ![w,x,y,z] * box.sourceValue ![w,z] := by
  rw [PaletteFormalBoundary.sourceValue_closeAdjacentCanonical]
  change contractBoundaryPair (host.attachTwoPortAtFirst box (by decide)).sourceValue
    (wrapPairFirst 2) (wrapPairSecond 2)
    (![x,y] ∘ Encoding.FinRemoval.removeTwoEquivOfDistinct
      (wrapPairFirst 2) (wrapPairSecond 2) (wrapPair_distinct 2)) = _
  rw [wrapPair_contract_value]
  have houter (z : Fin 2) :
      Fin.cons z (Fin.snoc ![x,y] z) = ![z,x,y,z] := by
    funext i
    fin_cases i <;> rfl
  simp_rw [houter]
  simp only [PaletteFormalBoundary.sourceValue_attachTwoPortAtFirst]
  have htail (z w : Fin 2) :
      Fin.cons w (Fin.tail ![z,x,y,z]) = ![w,x,y,z] := by
    funext i
    fin_cases i <;> rfl
  simp_rw [htail]
  have hbox (z w : Fin 2) :
      Fin.cons w (fun _ : Fin 1 => (![z,x,y,z] : Fin 4 → Fin 2) 0) =
        ![w,z] := by
    funext i
    fin_cases i <;> rfl
  simp_rw [hbox]

/-- The degree-four recursive `B` boundary is the entrywise cube of the Guo–Williams generator. -/
theorem guoWilliamsRecursiveBFour_value (a b : K) (x y : Fin 2) :
    (guoWilliamsRecursiveBFour a b).sourceValue ![x,y] =
      guoWilliamsGenerator a b x y ^ 3 := by
  rw [guoWilliamsRecursiveBFour, PaletteFormalBoundary.sourceValue_relabelColour,
    guoWilliamsRecursiveBFourRaw]
  rw [guoWilliamsExtraParallelPathRaw_value]
  simp only [guoWilliamsF2DegreeFourActualBoundary_value,
    guoWilliamsF2GeneratorBoundary_sourceValue]
  fin_cases x <;> fin_cases y <;>
    simp [guoWilliamsF2PortTensor, guoWilliamsGenerator] <;> ring

end SymPlGH.Bridge
