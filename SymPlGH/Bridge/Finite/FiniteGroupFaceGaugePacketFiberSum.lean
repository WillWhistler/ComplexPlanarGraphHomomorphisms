module

public import SymPlGH.Problem.Finite.FiniteGroupFaceGaugeChainWeight
public import SymPlGH.Source.Numeric.NumericSignedChargeGatePacketProgram
public import SymPlGH.Problem.Finite.FiniteGroupSignedGateRowSemantics
public import SymPlGH.Bridge.Finite.FiniteGroupSignedGatePacketFiniteCount
public import SymPlGH.Core.Finite.FinitePrefixAssignment
public import Mathlib.Tactic

/-!
# Packet weights over one base-assignment fiber

The fresh-variable sum is expressed using agreement with one full
reference assignment. This file reindexes that statement by the
actual base assignment, independently of any chosen fresh reference
values.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Problem.CSP
open SymPlGH.Core
open SymPlGH.Core.RankedRootedTree
open scoped Classical
open scoped BigOperators

variable {G R : Type} {d faceCount vertexCount : ℕ}
  [Group G] [CommSemiring R] [Nontrivial R]

/-- A canonical full assignment extending a given base assignment;
fresh variables receive the group identity colour. -/
noncomputable def faceGaugePacketBaseReference
    (states : Fin d ≃ G)
    (base : ℕ)
    (requests : List ((ℕ × ℕ) × List (ℕ × Bool)))
    (baseAssignment : Fin base → Fin d) :
    Fin (signedChargePacketVariableCount base requests) → Fin d :=
  finitePrefixExtend (states.symm 1) baseAssignment

/-- Restricting the packet reference to the base variables gives the base reference. -/
@[simp] theorem faceGaugePacketBaseReference_restrict
    (states : Fin d ≃ G)
    (base : ℕ)
    (requests : List ((ℕ × ℕ) × List (ℕ × Bool)))
    (baseAssignment : Fin base → Fin d) :
    finitePrefixRestrict
        (signedChargePacketVariableCount_base_le base requests)
        (faceGaugePacketBaseReference states base requests
          baseAssignment) =
      baseAssignment := by
  exact finitePrefixRestrict_extend
    (signedChargePacketVariableCount_base_le base requests)
    (states.symm 1) baseAssignment

end SymPlGH.Bridge
