module

public import SymPlGH.Problem.Binary.BinaryLowDegreePhysicalMateProgram
public import SymPlGH.Problem.Binary.BinaryMixedHolantCaseOneFactors

/-!
# Physical half-edge IDs and typed graph ports

The numeric scanner reserves the first `|E|` IDs for source ends and
the next `|E|` for target ends. This module identifies that convention
with the typed `E ⊕ E` physical-port carrier. It keeps both ends of a
loop separate and proves exact endpoint and edge-pairing readout.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open scoped Classical

/-- Number a physical source or target edge end. -/
def binaryLowDegreePhysicalPortID {edgeCount : ℕ} :
    Fin edgeCount ⊕ Fin edgeCount → ℕ
  | .inl edge => edge.val
  | .inr edge => edgeCount + edge.val

/-- Every physical port identifier is below twice the number of edges. -/
theorem binaryLowDegreePhysicalPortID_lt {edgeCount : ℕ}
    (port : Fin edgeCount ⊕ Fin edgeCount) :
    binaryLowDegreePhysicalPortID port < 2 * edgeCount := by
  cases port with
  | inl edge =>
      simp [binaryLowDegreePhysicalPortID]
      omega
  | inr edge =>
      simp [binaryLowDegreePhysicalPortID]
      omega

/-- The exact typed/numeric half-edge carrier equivalence. -/
def binaryLowDegreePhysicalPortEquiv (edgeCount : ℕ) :
    (Fin edgeCount ⊕ Fin edgeCount) ≃ Fin (2 * edgeCount) where
  toFun port := ⟨binaryLowDegreePhysicalPortID port,
    binaryLowDegreePhysicalPortID_lt port⟩
  invFun index :=
    if h : index.val < edgeCount then
      .inl ⟨index.val, h⟩
    else
      .inr ⟨index.val - edgeCount, by omega⟩
  left_inv := by
    intro port
    cases port with
    | inl edge =>
        simp [binaryLowDegreePhysicalPortID]
    | inr edge =>
        simp [binaryLowDegreePhysicalPortID]
  right_inv := by
    intro index
    by_cases h : index.val < edgeCount
    · apply Fin.ext
      simp [h, binaryLowDegreePhysicalPortID]
    · apply Fin.ext
      simp [h, binaryLowDegreePhysicalPortID]
      omega

end SymPlGH.GHStatement
