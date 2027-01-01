module

public import SymPlGH.Problem.Paid.PaidDressedCrossGram
public import SymPlGH.Problem.Paid.PaidCoefficientLabel
public import SymPlGH.Problem.TypedCrossCapValue

/-!
# Exact coefficient reads of a dressed Gram

The Gram on either shore is paid by the original oracle. A
multiplicative coefficient transformation appends one more
placed label while retaining the original table and the Gram.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TypedPendant
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.HomogeneousSourceOrientation
open scoped Classical Matrix

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

/-- The physical Gram on the selected shore at the exact embedding. -/
def dressedGramOn (N : Dom 0 × Dom 1 → Qbarˣ) :
    (onRight : Bool) → Matrix (Dom (crossCapRoot onRight)) (Dom (crossCapRoot onRight)) Qbar
  | false => D.dressedCrossTable N * exactCrossAdjoint (D.dressedCrossTable N)
  | true => exactCrossAdjoint (D.dressedCrossTable N) * D.dressedCrossTable N

set_option backward.isDefEq.respectTransparency false in
/-- For a dressed cross table respecting the actual cross relations and a multiplicative map
    `coeff` fixing zero, there is a field extension and a matrix family containing the native
    table, the dressed Gram on the chosen side and its image under `coeff`, with the corresponding
    shore policies, that still has a domain product query for the symmetric block presentation. -/
theorem exists_paidDressedGramCoefficient
    (N : Dom 0 × Dom 1 → Qbarˣ) (relations : D.RespectsActualCrossRelations N)
    (side : Bool) (coeff : Qbar →*₀ Qbar) :
    let tag := crossCapRoot side
    ∃ (E : ExactFieldPresentation) (lift : F.K →ₐ[ℚ] E.K) (b : ℕ)
      (M : Fin b → Matrix (Fin (l+r)) (Fin (l+r)) E.K)
      (B : Fin b → Fin 2 → Fin 2 → Prop) (base gram mapped : Fin b),
      (∀ x, E.intoQbar (lift x) = F.intoQbar x) ∧
      M base = Matrix.of (fun x y => lift (D.nativeTable x y)) ∧ B base 0 1 ∧
      B gram tag tag ∧ B mapped tag tag ∧
      (∀ (x y : Dom tag), E.intoQbar (M gram x.val y.val) = D.dressedGramOn N side x y) ∧
      (∀ (x y : Dom tag), E.intoQbar (M mapped x.val y.val) = coeff (D.dressedGramOn N side x y)) ∧
      Nonempty (DomainProductQuery E.planarHomBasis M (fun i : Fin 0 => i.elim0) (fun _ => 1) Dom
        B emptyPolicies SymPlGH.GHStatement.publicInputBits.toFinEncoding
        (numberFieldEncoding F.planarHomBasis).toFinEncoding (value D.originalPresentation.symmetricBlockPresentation)) := by
  dsimp only
  obtain ⟨E,into,b,M,B,base,_,left,right,intoRead,baseRead,baseTag,_,leftTag,rightTag,_,leftRead,rightRead,
    ⟨access⟩⟩ := D.exists_paidDressedCrossGram N relations
  let tag := crossCapRoot side
  let selected := cond side right left
  let U : Fin 0 → Fin (l+r) → E.K := Fin.elim0
  have selectedTag : B selected tag tag := by
    cases side
    · exact leftTag
    · exact rightTag
  have selectedRead (x y : Dom tag) :
      E.intoQbar (M selected x.val y.val) = D.dressedGramOn N side x y := by
    cases side
    · exact leftRead x y
    · exact rightRead x y
  obtain ⟨G,lift,C,liftRead,coeffRead,⟨query⟩⟩ :=
    exists_fixedFieldCoefficientLabelQuery E M U Dom B emptyPolicies selected coeff access
  let φ := lift.comp into
  let M₁ := appendOne (fun i x y => lift (M i x y)) C
  let B₁ := appendOne B (B selected)
  let base₁ := base.castAdd 1
  let gram := selected.castAdd 1
  let mapped := Fin.last b
  have basePos : B₁ base₁ 0 1 := by
    rw [show B₁ base₁ = B base from appendOne_old _ _ _]
    exact baseTag
  have gramPos : B₁ gram tag tag := by
    rw [show B₁ gram = B selected from appendOne_old _ _ _]
    exact selectedTag
  have mappedPos : B₁ mapped tag tag := by
    rw [show B₁ mapped = B selected from appendOne_aux _ _]
    exact selectedTag
  refine ⟨G,φ,_,M₁,B₁,base₁,gram,mapped,fun x => (liftRead _).trans (intoRead x),
    ?_,basePos,gramPos,mappedPos,?_,?_,?_⟩
  · change appendOne _ C (base.castAdd 1) = _
    rw [appendOne_old,baseRead]
    rfl
  · intro x y
    rw [show M₁ gram = (fun x y => lift (M selected x y)) from appendOne_old _ _ _,
      liftRead, selectedRead]
  · intro x y
    rw [show M₁ mapped = C from appendOne_aux _ _,coeffRead,selectedRead]
  · have unaries : (fun (i : Fin 0) x => lift (U i x)) = fun i : Fin 0 => i.elim0 := by
      funext i
      exact i.elim0
    rw [unaries] at query
    exact ⟨query⟩

end SymPlGH.TwoSorted.TwinPhaseCompletionData
