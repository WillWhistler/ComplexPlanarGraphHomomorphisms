module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualDSquaredAdjacentPath
public import SymPlGH.Problem.Binary.BinaryMatchgateIdentityParity

/-!
# An actual ordered path of adjacent D-squared flips

Every edge of the path is an actual planar D-squared attachment and
shore return. The exact coefficient table records one scalar per edge
and the resulting Boolean XOR mask. Repeated edges are allowed.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram.OrderedGadget
open SymPlGH.GHStatement

variable {K : Type} [Field K] {palette : Palette K 2}

/-- Boolean mask of the adjacent edge `i,i+1`. -/
def caiFuAdjacentPairMask (n : ℕ) (i : Fin (n + 1)) :
    Fin (n + 2) → Fin 2 :=
  fun port => if port.val = i.val ∨ port.val = i.val + 1 then 1 else 0

/-- Flipping the adjacent pair at `i` is the exclusive or with the adjacent pair mask. -/
theorem caiFuAdjacentPairFlipAssignment_xor (n : ℕ)
    (i : Fin (n + 1)) (bits : Fin (n + 2) → Fin 2) :
    caiFuAdjacentPairFlipAssignment n i bits =
      binaryXor bits (caiFuAdjacentPairMask n i) := by
  funext port
  by_cases h : port.val = i.val ∨ port.val = i.val + 1
  · simp only [caiFuAdjacentPairFlipAssignment,
      caiFuAdjacentPairMask, binaryXor, h, ↓reduceIte]
    have hflip : ∀ bit : Fin 2, caiFuPairFlipBit bit = bit + 1 := by
      decide
    exact hflip (bits port)
  · simp [caiFuAdjacentPairFlipAssignment, caiFuAdjacentPairMask,
      binaryXor, h]

/-- XOR mask of a finite list of adjacent pair operations. -/
def caiFuAdjacentPathMask (n : ℕ) :
    List (Fin (n + 1)) → Fin (n + 2) → Fin 2
  | [] => fun _ => 0
  | edge :: rest =>
      binaryXor (caiFuAdjacentPairMask n edge)
        (caiFuAdjacentPathMask n rest)

/-- The literal physical fold, with the leftmost listed edge applied
last. This orientation matches the recursive XOR mask. -/
noncomputable def caiFuActualAdjacentFlipPath
    (n : ℕ) (hn : 0 < n)
    (edges : List (Fin (n + 1)))
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (block : PaletteFormalBoundary palette
      (fun _ : Fin 4 => true)) :
    PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false) :=
  edges.foldr
    (fun edge current =>
      caiFuActualAdjacentPairFlipAt n hn edge caps current block)
    source

/-- Exact tensor value of any finite physical adjacent-flip path,
including repeated edges and vanishing source coefficients. -/
theorem caiFuActualAdjacentFlipPath_value
    (n : ℕ) (hn : 0 < n)
    (edges : List (Fin (n + 1)))
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (block : PaletteFormalBoundary palette
      (fun _ : Fin 4 => true))
    (scalar : K)
    (hblock : ∀ v u x y : Fin 2,
      (block.rotate).sourceValue ![v,u,x,y] =
        scalar * (if u ≠ x then 1 else 0) *
          (if y ≠ v then 1 else 0))
    (bits : Fin (n + 2) → Fin 2) :
    (caiFuActualAdjacentFlipPath n hn edges caps source block).sourceValue
        bits =
      scalar ^ edges.length * source.sourceValue
        (binaryXor bits (caiFuAdjacentPathMask n edges)) := by
  induction edges generalizing bits with
  | nil =>
      simp [caiFuActualAdjacentFlipPath,
        caiFuAdjacentPathMask, binaryXor_zero_right]
  | cons edge rest ih =>
      change (caiFuActualAdjacentPairFlipAt n hn edge caps
          (caiFuActualAdjacentFlipPath n hn rest caps source block)
          block).sourceValue bits = _
      rw [caiFuActualAdjacentPairFlipAt_value n hn edge caps _ block
        scalar hblock bits]
      rw [ih]
      rw [caiFuAdjacentPairFlipAssignment_xor]
      simp only [List.length_cons, caiFuAdjacentPathMask]
      rw [← binaryXor_assoc]
      simp [pow_succ, mul_assoc, mul_comm]

end SymPlGH.Bridge
