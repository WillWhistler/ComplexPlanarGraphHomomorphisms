module

public import SymPlGH.Statement.LagrangeRecoveryVectorProgram
public import SymPlGH.Statement.FieldInverseProgram
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Core.Finite.FiniteCandidateMomentRecovery
public import SymPlGH.Core.Finite.FiniteLagrangePowerRecovery

/-!
# Costed recovery from positive moments

The Lagrange machine takes moments with exponents `0,...,r-1`.
Feeding it the positive row with exponents `1,...,r` recovers each
fiber coefficient multiplied by its nonzero node. This source-paid
program divides those outputs by the candidate nodes in exactly the
same physical list order. Its total fallback on a short moment row
uses zero for missing entries.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Complexity.Structured
open SymPlGH.Core
open Polynomial
open scoped Classical BigOperators Matrix

variable {d : ℕ} (P : Presentation d)

/-- Convert the shifted Lagrange vector into nonzero-node fiber
coefficients by exact division over the fixed presented field. -/
noncomputable def Presentation.positiveMomentCountRecoveryProgram :
    Program (List P.K × List P.K) (List P.K)
      (prodBitEncoding
        (listBitEncoding P.bitEncoding)
        (listBitEncoding P.bitEncoding))
      (listBitEncoding P.bitEncoding) := by
  let R := listBitEncoding P.bitEncoding
  let nodes := projectFirst R R
  let recovered := P.lagrangeRecoveryVectorProgram
  let paired := (zipFramedListsWithDefault
    P.bitEncoding P.bitEncoding 0).comp
      (nodes.fanout recovered)
  exact (mapFramedList
    (P.divisionProgram.comp
      (swapProduct P.bitEncoding P.bitEncoding))).comp paired

/-- The count recovery divides each recovered coefficient by its node. -/
@[simp] theorem Presentation.positiveMomentCountRecoveryProgram_run
    (nodes moments : List P.K) :
    P.positiveMomentCountRecoveryProgram.run (nodes, moments) =
      nodes.mapIdx fun index node =>
        (P.lagrangeRecoveryVectorProgram.run
          (nodes, moments))[index]?.getD 0 / node := by
  simp [Presentation.positiveMomentCountRecoveryProgram,
    List.mapIdx_eq_ofFn]
  funext i
  simp

/-- A valid moment row has the same length as the candidate row,
so the total fallback is never used. -/
theorem Presentation.positiveMomentCountRecoveryProgram_run_ofFn
    (nodes : List P.K) (moments : Fin nodes.length → P.K) :
    P.positiveMomentCountRecoveryProgram.run
        (nodes, List.ofFn moments) =
      List.ofFn fun i : Fin nodes.length =>
        (∑ k : Fin nodes.length,
          (Lagrange.basis Finset.univ nodes.get i).coeff k.val *
            moments k) / nodes.get i := by
  rw [P.positiveMomentCountRecoveryProgram_run,
    P.lagrangeRecoveryVectorProgram_run_ofFn,
    List.mapIdx_eq_ofFn]
  apply List.ofFn_inj.mpr
  funext i
  simp

/-- A duplicate-free nonzero candidate list covering all nonzero
configuration products recovers the exact coefficient of every
candidate fiber, including zero for candidates never realized. -/
theorem Presentation.positiveMomentCountRecoveryProgram_correct
    {Ω : Type*} [Fintype Ω]
    (node weight : Ω → P.K) (nodes : List P.K)
    (hnodup : nodes.Nodup)
    (hcover : ∀ configuration, node configuration ≠ 0 →
      node configuration ∈ nodes)
    (hnonzero : ∀ value ∈ nodes, value ≠ 0) :
    P.positiveMomentCountRecoveryProgram.run
        (nodes, List.ofFn fun k : Fin nodes.length =>
          ∑ configuration : Ω,
            weight configuration *
              node configuration ^ (k.val + 1)) =
      List.ofFn fun i : Fin nodes.length =>
        momentFiberWeight node weight (nodes.get i) := by
  rw [P.positiveMomentCountRecoveryProgram_run_ofFn]
  apply List.ofFn_inj.mpr
  funext i
  let moments : Fin nodes.length → P.K := fun k =>
    ∑ configuration : Ω,
      weight configuration * node configuration ^ (k.val + 1)
  have hlag := lagrangePowerRecovery_eq_vandermondeInverse
    nodes.get (List.nodup_iff_injective_get.mp hnodup) moments
  have hrecover := recover_grouped_candidatePositiveMoments
    node weight nodes hnodup hcover hnonzero
  have hcoeff :
      (∑ k : Fin nodes.length,
        (Lagrange.basis Finset.univ nodes.get i).coeff k.val *
          moments k) =
        momentFiberWeight node weight (nodes.get i) *
          nodes.get i := by
    exact congrFun (hlag.trans hrecover) i
  change (∑ k : Fin nodes.length,
      (Lagrange.basis Finset.univ nodes.get i).coeff k.val *
        moments k) / nodes.get i = _
  rw [hcoeff]
  exact mul_div_cancel_right₀ _
    (hnonzero (nodes.get i) (List.get_mem nodes i))

end SymPlGH.Statement
