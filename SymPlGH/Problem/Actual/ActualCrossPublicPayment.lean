module

public import SymPlGH.Problem.Actual.ActualCrossTorus
public import SymPlGH.Problem.Native.NativePhaseCycleUniform
public import SymPlGH.Problem.Paid.PaidOrderedCrossProduct

/-!
# Public symmetric graph evaluation for a saturated cross table

The fixed-field torus compiler pays the cross table in its
ordered placement. Read one copy at every oriented edge of the
public symmetric block and use the two exact answer codecs.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TypedPendant
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.HomogeneousSourceOrientation
open SymPlGH.Bridge SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped Classical Matrix

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

abbrev FieldBits_actualCrossPublicPayment (F : ExactFieldPresentation) :=
  (numberFieldEncoding F.planarHomBasis).toFinEncoding

set_option backward.isDefEq.respectTransparency false in
/-- A target table respecting the relations is reachable by a public query. -/
theorem exists_actualCrossPublicQuery
    (target : Dom 0 × Dom 1 → Qbarˣ) (relations : D.RespectsActualCrossRelations target) :
    ∃ (E : ExactFieldPresentation) (block : Fin l → Fin r → E.K),
      (∀ i j, E.intoQbar (block i j) = (target (leftDomainEquiv l r i, rightDomainEquiv l r j) : Qbar)) ∧
      Nonempty (StructuredFiniteQuery SymPlGH.GHStatement.publicInputBits.toFinEncoding
        SymPlGH.GHStatement.publicInputBits.toFinEncoding (FieldBits_actualCrossPublicPayment E) (FieldBits_actualCrossPublicPayment F)
        (value (unmarkedPresentation E block).symmetricBlockPresentation)
        (value D.originalPresentation.symmetricBlockPresentation)) := by
  obtain ⟨a, roster, E, embed, result, _, values, ⟨access⟩⟩ :=
    D.exists_actualCrossTorusPointQuery target relations
  let all := appendOne (appendFamily (fun _ : Fin 1 => Matrix.of (fun x y => embed (D.nativeTable x y)))
    (fun i => Matrix.of (fun x y => embed (D.actualBinaryValue (roster i).val x y)))) result
  let policy (x y : Fin 2) := x = 0 ∧ y = 1
  let allowed := appendOne (appendFamily sidePolicies (fun (_ : Fin a) => policy)) policy
  let selected := Fin.last (1+a)
  let block (i : Fin l) (j : Fin r) := result (Fin.castAdd r i) (Fin.natAdd l j)
  have placed (label : Fin (1+a+1)) (h : label ∈ [selected]) : allowed label 0 1 := by
    rw [List.mem_singleton.mp h]
    change appendOne _ policy (Fin.last (1+a)) 0 1
    rw [appendOne_aux]
    exact ⟨rfl,rfl⟩
  have table (i : Fin l) (j : Fin r) :
      wordMatrices (fun _ : Fin 1 => [selected]) all 0 (Fin.castAdd r i) (Fin.natAdd l j) = block i j := by
    simp only [wordMatrices, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [show all selected = result from appendOne_aux _ _]
  let query := orderedCrossWordToPublicFiniteQuery E block all allowed [selected] placed table access
  refine ⟨E,block,fun i j => ?_,⟨query.recodeValues (ghPublicAnswerReader E)
    (Program.identity (FieldBits_actualCrossPublicPayment F)) (ghPublicAnswerReader_run E) (fun _ => rfl)⟩⟩
  simpa only [leftDomainEquiv_val, rightDomainEquiv_val] using
    values (leftDomainEquiv l r i) (rightDomainEquiv l r j)

end SymPlGH.TwoSorted.TwinPhaseCompletionData
