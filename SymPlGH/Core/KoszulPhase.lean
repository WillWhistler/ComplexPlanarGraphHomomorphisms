module

public import SymPlGH.Core.EvenFlow
public import SymPlGH.Core.PortOrder

/-!
# Binary Koszul phase of an ordered bipartite code

The odd inversion parity depends only on the binary parity bit of each
edge assignment. Its restriction to even edge flows is the precise
phase whose additivity rests on the planar embedding. An
additive phase is represented by one binary mask coefficient per edge.
-/

@[expose] public section

namespace SymPlGH.Core

open SymPlGH.Statement

/-- Odd inversion count with parity bits supplied directly on edges. -/
def oddInversionCountBits (code : RawCode)
    (bits : Fin code.edgeCount → Bool) : ℕ :=
  (Finset.univ.filter (fun ij : Fin (orderedDarts code).length ×
      Fin (orderedDarts code).length =>
    ij.1 < ij.2 ∧
    bits ((orderedDarts code).get ij.1).1 ∧
    bits ((orderedDarts code).get ij.2).1 ∧
    pairedRank ((orderedDarts code).get ij.1) >
      pairedRank ((orderedDarts code).get ij.2))).card

/-- Read a binary-field element as a Boolean oddness bit. -/
def binaryOdd (value : ZMod 2) : Bool :=
  decide (value = 1)

/-- The parity of the literal odd inversion count, as a function on
all binary edge assignments. -/
def koszulBinaryPhase (code : RawCode)
    (bits : Fin code.edgeCount → ZMod 2) : ZMod 2 :=
  (oddInversionCountBits code (binaryOdd ∘ bits) : ℕ)

/-- The exact linearity obligation for the planar Koszul phase. This
predicate does not follow from the graph code alone: the plane
embedding is used to establish it. -/
def KoszulAdditiveOnEvenFlows (code : RawCode) : Prop :=
  ∀ first second : evenEdgeFlows code,
    koszulBinaryPhase code (first + second).val =
      koszulBinaryPhase code first.val +
        koszulBinaryPhase code second.val

/-- Once additivity on even flows is available, finite-dimensional
binary linear algebra produces one phase coefficient per edge. -/
theorem exists_koszulEdgeMask_of_additive
    (code : RawCode)
    (hadd : KoszulAdditiveOnEvenFlows code) :
    ∃ mask : Fin code.edgeCount → ZMod 2,
      ∀ bits ∈ evenEdgeFlows code,
        koszulBinaryPhase code bits =
          ∑ edge : Fin code.edgeCount,
            mask edge * bits edge := by
  obtain ⟨mask, hmask⟩ := exists_binary_edgeMask
    (evenEdgeFlows code)
    (fun bits => koszulBinaryPhase code bits.val)
    hadd
  refine ⟨mask, ?_⟩
  intro bits hbits
  exact hmask ⟨bits, hbits⟩

end SymPlGH.Core
