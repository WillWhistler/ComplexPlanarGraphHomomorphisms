module

public import SymPlGH.Problem.Paid.PaidBilateralCapChart
public import SymPlGH.Problem.Source.SourceDomainWordExpansionBatch

/-!
# The physical square-cross cap

A fixed two-occurrence word pays the square of the original cross
label. The old balanced cap uses this new cross label without
changing its template or its centre support. In the original exact
field one common scale removes all the physical phases and leaves
the sum of squared component correlations.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData.PaidNativeSchurBinary

open PlanarCounting.Statement (ExactFieldPresentation)
open Matrix SymPlGH.TypedPendant
open PlanarHom.Complexity.MixedCode PlanarHom.PrescribedDomains PlanarHom.FiniteLanguageAliases
open PlanarHom.HomogeneousSourceOrientation
open scoped BigOperators Classical Matrix

variable {F : ExactFieldPresentation} {l r c d : ℕ}
variable {D : TwinPhaseCompletionData F l r c d}
variable {tag : Fin 2} {A : Matrix (Fin (l+r)) (Fin (l+r)) F.K}

local notation "Dom" => crossDomains l r

set_option backward.proofsInPublic true in
/-- Append the square of the original cross label while keeping
the same selected centre and the same original cross label. -/
abbrev withSquaredCross (Q : D.PaidNativeSchurBinary tag tag A) : D.PaidNativeSchurBinary tag tag A := by
  let square : Matrix (Fin (l+r)) (Fin (l+r)) F.K := fun i j => D.nativeTable i j ^ 2
  let word := appendOne (fun i : Fin Q.count => [i]) (List.replicate 2 Q.original)
  let policy := appendOne Q.policy (Q.policy Q.original)
  have legal (i : Fin (Q.count+1)) (s t : Fin 2) (allow : policy i s t) :
      ∀ j ∈ word i, Q.policy j s t := by
    revert allow
    refine Fin.lastCases ?_ ?_ i
    · intro allow j hj
      have same := List.eq_of_mem_replicate (by simpa only [word,appendOne_aux] using hj)
      simpa only [same,policy,appendOne_aux] using allow
    · intro i
      rw [show i.castSucc = Fin.castAdd 1 i from Fin.ext rfl]
      intro allow j hj
      have same : j = i := List.mem_singleton.mp (by simpa only [word,appendOne_old] using hj)
      simpa only [same,policy,appendOne_old] using allow
  have exactTables : wordMatrices word Q.tables = appendOne Q.tables square := by
    funext i x y
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [appendOne_aux]
      simp only [wordMatrices,word,appendOne_aux,List.map_replicate,List.prod_replicate,Q.originalTable,square]
    · rw [show j.castSucc = Fin.castAdd 1 j from Fin.ext rfl]
      simp only [wordMatrices,word,appendOne_old,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  let paid := domainBinaryWordExpansionStructuredFiniteQuery F.planarHomBasis word Q.tables
    (Fin.elim0 : Fin 0 → Fin (l+r) → F.K) (fun _ => 1) Dom policy Q.policy emptyPolicies legal
  rw [exactTables] at paid
  exact {
    count := Q.count+1
    tables := appendOne Q.tables square
    policy := policy
    original := Fin.castAdd 1 Q.original
    selected := Fin.castAdd 1 Q.selected
    originalTable := (appendOne_old _ _ _).trans Q.originalTable
    originalPolicy := (appendOne_old _ _ _).trans Q.originalPolicy
    selectedTable := (appendOne_old _ _ _).trans Q.selectedTable
    placed := by
      change appendOne Q.policy (Q.policy Q.original) (Fin.castAdd 1 Q.selected) tag tag
      rw [appendOne_old]
      exact Q.placed
    access := Q.access.comp paid }

/-- The original cap template, with its cross arm pointing to the
paid squared cross label. -/
def squareCrossCapPayment (Q : D.PaidNativeSchurBinary tag tag A) (period : ℕ)
    (outer : Fin 2) (opposite : tag ≠ outer) :
    D.PaidNativeSchurBinary outer outer
      (placedCapCycleTableFrom (tag := tag) (A := A) (Q.withSquaredCross.tables (Fin.last Q.count)) period outer) :=
  Q.withSquaredCross.withCapCycleAt period outer (Fin.last Q.count)
    (by change appendOne Q.policy (Q.policy Q.original) (Fin.last Q.count) tag outer
        rw [appendOne_aux,Q.originalPolicy]
        exact opposite)

attribute [local irreducible] squareCrossCapPayment

end SymPlGH.TwoSorted.TwinPhaseCompletionData.PaidNativeSchurBinary
