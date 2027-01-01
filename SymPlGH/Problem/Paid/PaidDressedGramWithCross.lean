module

public import SymPlGH.Problem.Actual.ActualCrossTorusPair
public import SymPlGH.Problem.Paid.PaidDressedGramCoefficient
public import SymPlGH.Problem.Source.SourceTypedEntryProducts

@[expose] public section

attribute [local simp] Function.swap

/-!
# A paid dressed Gram with a second cross label

The dressing and the cross label use a common actual roster.
The Schur pair with the original table, its exact adjoint, and
the same-shore series product retain the additional cross label.
-/

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation Qbar)
open SymPlGH.GHStatement SymPlGH.TypedPendant
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.HomogeneousSourceOrientation
open scoped Classical BigOperators Matrix

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

set_option backward.isDefEq.respectTransparency false in
/-- For two normalizations respecting the cross relations, a domain product query over a larger
    field realizes the native table, the second cross table, the dressed Gram matrix on the chosen
    shore and its image under a multiplicative coefficient map. -/
theorem exists_paidDressedGramWithCross
    (N C : Dom 0 × Dom 1 → Qbarˣ) (relations : D.RespectsActualCrossRelations N)
    (crossRelations : D.RespectsActualCrossRelations C)
    (side : Bool) (coeff : Qbar →*₀ Qbar) :
    let tag := crossCapRoot side
    ∃ (E : ExactFieldPresentation) (lift : F.K →ₐ[ℚ] E.K) (b : ℕ)
      (M : Fin b → Matrix (Fin (l+r)) (Fin (l+r)) E.K)
      (B : Fin b → Fin 2 → Fin 2 → Prop) (base cross gram mapped : Fin b),
      (∀ x, E.intoQbar (lift x) = F.intoQbar x) ∧
      M base = Matrix.of (fun x y => lift (D.nativeTable x y)) ∧ B base 0 1 ∧
      B cross 0 1 ∧ B gram tag tag ∧ B mapped tag tag ∧
      (∀ (x : Dom 0) (y : Dom 1), E.intoQbar (M cross x.val y.val) = (C (x,y) : Qbar)) ∧
      (∀ (x y : Dom tag), E.intoQbar (M gram x.val y.val) = D.dressedGramOn N side x y) ∧
      (∀ (x y : Dom tag), E.intoQbar (M mapped x.val y.val) = coeff (D.dressedGramOn N side x y)) ∧
      Nonempty (DomainProductQuery E.planarHomBasis M (fun i : Fin 0 => i.elim0) (fun _ => 1) Dom
        B emptyPolicies SymPlGH.GHStatement.publicInputBits.toFinEncoding
        (numberFieldEncoding F.planarHomBasis).toFinEncoding (value D.originalPresentation.symmetricBlockPresentation)) := by
  let tag := crossCapRoot side
  let mid := crossCapRoot (!side)
  obtain ⟨E,lift,b,M,B,base,dressing,cross,fieldRead,baseRead,baseTag,dressingTag,crossTag,
    dressingRead,crossRead,⟨paid⟩⟩ := D.exists_paidActualCrossTorusPair N C relations crossRelations
  let U : Fin 0 → Fin (l+r) → E.K := Fin.elim0
  let P (x y : Fin 2) := x = 0 ∧ y = 1
  let table : Matrix (Fin (l+r)) (Fin (l+r)) E.K := fun x y => M base x y * M dressing x y
  let M₁ := appendOne M table
  let B₁ := appendOne B P
  let newLabel := Fin.last b
  let payNew := paid.comp (SymPlGH.TypedIncidence.appendParallelProductStructuredFiniteQuery
    E.planarHomBasis M U Dom B emptyPolicies P base dressing (by
      rintro x y ⟨rfl,rfl⟩
      exact ⟨baseTag,dressingTag⟩))
  have dressRead (x : Dom 0) (y : Dom 1) : E.intoQbar (M₁ newLabel x.val y.val) = D.dressedCrossTable N x y := by
    rw [show M₁ newLabel = table from appendOne_aux _ _]
    change E.intoQbar (M base x.val y.val * M dressing x.val y.val) =
      F.intoQbar (D.nativeTable x.val y.val) * (N (x,y) : Qbar)
    rw [map_mul,baseRead,Matrix.of_apply,fieldRead,dressingRead]
  obtain ⟨G,φ,conjugate,φRead,conjRead,⟨payAdj⟩⟩ := exists_fixedFieldAdjointLabelQuery E M₁ U
    Dom B₁ emptyPolicies newLabel 0 payNew
  let V : Fin 0 → Fin (l+r) → G.K := Fin.elim0
  have empty : (fun (i : Fin 0) x => φ (U i x)) = V := funext (fun i => i.elim0)
  rw [empty] at payAdj
  let M₂ := appendOne (appendOne (fun i x y => φ (M₁ i x y)) conjugate) conjugateᵀ
  let B₂ := appendOne (appendOne B₁ (B₁ newLabel)) (fun x y => B₁ newLabel y x)
  let keep (i : Fin b) : Fin (b+3) := ((i.castAdd 1).castAdd 1).castAdd 1
  let forward : Fin (b+3) := (newLabel.castAdd 1).castAdd 1
  let backward := Fin.last (b+2)
  have forwardTag : B₂ forward 0 1 := by simp [B₂,B₁,forward,newLabel,P,appendOne_old,appendOne_aux]
  have backwardTag : B₂ backward 1 0 := by simp [B₂,B₁,backward,newLabel,P,appendOne_aux]
  have forwardRead (x : Dom 0) (y : Dom 1) : G.intoQbar (M₂ forward x.val y.val) = D.dressedCrossTable N x y := by
    change G.intoQbar (M₂ ((newLabel.castAdd 1).castAdd 1) x.val y.val) = _
    rw [show M₂ forward = (fun x y => φ (M₁ newLabel x y)) from (appendOne_old _ _ _).trans
      (appendOne_old _ _ _),φRead,dressRead]
  have backwardRead (y : Dom 1) (x : Dom 0) :
      G.intoQbar (M₂ backward y.val x.val) = exactCrossAdjoint (D.dressedCrossTable N) y x := by
    rw [show M₂ backward = conjugateᵀ from appendOne_aux _ _,Matrix.transpose_apply,conjRead,dressRead]
    rfl
  let first := cond side backward forward
  let second := cond side forward backward
  have step₁ : B₂ first tag mid := by cases side <;> assumption
  have step₂ : B₂ second mid tag := by cases side <;> assumption
  let same (x y : Fin 2) := x = tag ∧ y = tag
  let H := restrictedSeriesTable (M₂ first) (M₂ second) (Dom mid)
  let M₃ := appendOne M₂ H
  let B₃ := appendOne B₂ same
  let g := Fin.last (b+3)
  let payGram := payAdj.comp (restrictedSeriesAppendStructuredFiniteQuery G.planarHomBasis
    M₂ V Dom B₂ emptyPolicies first second tag mid tag step₁ step₂)
  have gramRead (x y : Dom tag) : G.intoQbar (M₃ g x.val y.val) = D.dressedGramOn N side x y := by
    rw [show M₃ g = H from appendOne_aux _ _]
    dsimp only [H]
    rw [restrictedSeriesTable_apply,map_sum]
    cases side
    · change (∑ z : Dom 1, G.intoQbar (M₂ forward x.val z.val * M₂ backward z.val y.val)) =
        (D.dressedCrossTable N * exactCrossAdjoint (D.dressedCrossTable N)) x y
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl (fun z _ => by rw [map_mul,forwardRead,backwardRead])
    · change (∑ z : Dom 0, G.intoQbar (M₂ backward x.val z.val * M₂ forward z.val y.val)) =
        (exactCrossAdjoint (D.dressedCrossTable N) * D.dressedCrossTable N) x y
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl (fun z _ => by rw [map_mul,forwardRead,backwardRead])
  obtain ⟨J,ψ,C',ψRead,mappedRead,⟨paidMap⟩⟩ := exists_fixedFieldCoefficientLabelQuery
    G M₃ V Dom B₃ emptyPolicies g coeff payGram
  let V' : Fin 0 → Fin (l+r) → J.K := Fin.elim0
  have empty' : (fun (i : Fin 0) x => ψ (V i x)) = V' := funext (fun i => i.elim0)
  rw [empty'] at paidMap
  let M₄ := appendOne (fun i x y => ψ (M₃ i x y)) C'
  let B₄ := appendOne B₃ (B₃ g)
  let mapped := Fin.last (b+4)
  let copy (i : Fin b) := ((keep i).castAdd 1).castAdd 1
  have copyTable (i : Fin b) : M₄ (copy i) = fun x y => ψ (φ (M i x y)) := by
    simp only [M₄,M₃,M₂,M₁,copy,keep,appendOne_old]
  have copyTag (i : Fin b) : B₄ (copy i) = B i := by
    simp only [B₄,B₃,B₂,B₁,copy,keep,appendOne_old]
  have gTag : B₃ g tag tag := by simp [B₃,g,same,appendOne_aux]
  refine ⟨J,ψ.comp (φ.comp lift),_,M₄,B₄,copy base,copy cross,g.castAdd 1,mapped,
    fun z => (ψRead _).trans ((φRead _).trans (fieldRead z)),?_,?_,?_,?_,?_,?_,?_,?_,⟨paidMap⟩⟩
  · rw [copyTable,baseRead]
    rfl
  · rwa [copyTag]
  · rwa [copyTag]
  · simpa only [B₄,appendOne_old] using gTag
  · simpa only [B₄,mapped,appendOne_aux,tag] using gTag
  · intro x y
    rw [copyTable,ψRead,φRead,crossRead]
  · intro x y
    rw [show M₄ (g.castAdd 1) = (fun x y => ψ (M₃ g x y)) from appendOne_old _ _ _,ψRead,gramRead]
  · intro x y
    rw [show M₄ mapped = C' from appendOne_aux _ _,mappedRead,gramRead]

end SymPlGH.TwoSorted.TwinPhaseCompletionData
