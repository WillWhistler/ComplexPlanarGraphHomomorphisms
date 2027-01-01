module

public import SymPlGH.Problem.Paid.PaidDressedCrossAdjoint
public import SymPlGH.Problem.Paid.PaidReturnSeries

/-!
# Both paid Gram matrices of a dressed interaction

Use the ordered interaction and its adjoint as the two edges of
a path. The selected domain of the private vertex determines
which Gram matrix the path reads.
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

private theorem map_restrictedSeriesTable
    (E : ExactFieldPresentation) {s m t : Fin 2}
    (A B : Matrix (Fin (l+r)) (Fin (l+r)) E.K)
    (C : Matrix (Dom s) (Dom m) Qbar) (V : Matrix (Dom m) (Dom t) Qbar)
    (left : ∀ x y, E.intoQbar (A x.val y.val) = C x y)
    (right : ∀ y z, E.intoQbar (B y.val z.val) = V y z)
    (x : Dom s) (z : Dom t) :
    E.intoQbar (restrictedSeriesTable A B (Dom m) x.val z.val) = (C * V) x z := by
  rw [restrictedSeriesTable_apply, map_sum, Matrix.mul_apply]
  exact Finset.sum_congr rfl (fun y _ => by rw [map_mul, left, right])

set_option backward.isDefEq.respectTransparency false in
/-- For a normalization respecting the cross relations, a domain product query over a larger field
    realizes the native table, the dressed cross table and its two Gram products on the appropriate
    shores. -/
theorem exists_paidDressedCrossGram
    (N : Dom 0 × Dom 1 → Qbarˣ) (relations : D.RespectsActualCrossRelations N) :
    let A := D.dressedCrossTable N
    ∃ (E : ExactFieldPresentation) (lift : F.K →ₐ[ℚ] E.K) (b : ℕ)
      (M : Fin b → Matrix (Fin (l+r)) (Fin (l+r)) E.K)
      (B : Fin b → Fin 2 → Fin 2 → Prop) (base forward L R : Fin b),
      (∀ x, E.intoQbar (lift x) = F.intoQbar x) ∧
      M base = Matrix.of (fun x y => lift (D.nativeTable x y)) ∧ B base 0 1 ∧
      B forward 0 1 ∧ B L 0 0 ∧ B R 1 1 ∧
      (∀ (x : Dom 0) (y : Dom 1), E.intoQbar (M forward x.val y.val) = A x y) ∧
      (∀ (x x' : Dom 0), E.intoQbar (M L x.val x'.val) = (A * exactCrossAdjoint A) x x') ∧
      (∀ (y y' : Dom 1), E.intoQbar (M R y.val y'.val) = (exactCrossAdjoint A * A) y y') ∧
      Nonempty (DomainProductQuery E.planarHomBasis M (fun i : Fin 0 => i.elim0) (fun _ => 1) Dom
        B emptyPolicies SymPlGH.GHStatement.publicInputBits.toFinEncoding
        (numberFieldEncoding F.planarHomBasis).toFinEncoding (value D.originalPresentation.symmetricBlockPresentation)) := by
  dsimp only
  obtain ⟨E,lift,b,M,B,base,forward,_,reverse,liftRead,baseRead,baseTag,forwardTag,_,reverseTag,
    forwardRead,_,reverseRead,⟨access⟩⟩ := D.exists_paidDressedCrossAdjoint N relations
  let A := D.dressedCrossTable N
  let U : Fin 0 → Fin (l+r) → E.K := Fin.elim0
  let left := restrictedSeriesTable (M forward) (M reverse) (Dom 1)
  let leftPolicy (u v : Fin 2) := u = 0 ∧ v = 0
  let M₁ := appendOne M left
  let B₁ := appendOne B leftPolicy
  let payLeft := access.comp
    (restrictedSeriesAppendStructuredFiniteQuery E.planarHomBasis M U Dom B emptyPolicies
      forward reverse 0 1 0 forwardTag reverseTag)
  have placed₁ (i : Fin b) (s t : Fin 2) (h : B i s t) : B₁ (i.castAdd 1) s t := by
    simpa only [B₁,appendOne_old] using h
  let fwd := forward.castAdd 1
  let rev := reverse.castAdd 1
  let right := restrictedSeriesTable (M₁ rev) (M₁ fwd) (Dom 0)
  let rightPolicy (u v : Fin 2) := u = 1 ∧ v = 1
  let M₂ := appendOne M₁ right
  let B₂ := appendOne B₁ rightPolicy
  let keep (i : Fin b) := (i.castAdd 1).castAdd 1
  let L := (Fin.last b).castAdd 1
  let R := Fin.last (b+1)
  have oldTable (i : Fin b) : M₂ (keep i) = M i := by
    simp only [M₂,keep,M₁,appendOne_old]
  have oldTag (i : Fin b) : B₂ (keep i) = B i := by
    simp only [B₂,keep,B₁,appendOne_old]
  have leftTable : M₂ L = left := (appendOne_old _ _ _).trans (appendOne_aux _ _)
  have rightTable : M₂ R = right := appendOne_aux _ _
  have leftTag : B₂ L = leftPolicy := (appendOne_old _ _ _).trans (appendOne_aux _ _)
  have rightTag : B₂ R = rightPolicy := appendOne_aux _ _
  let payRight := payLeft.comp
    (restrictedSeriesAppendStructuredFiniteQuery E.planarHomBasis M₁ U Dom B₁ emptyPolicies
      rev fwd 1 0 1 (placed₁ reverse _ _ reverseTag) (placed₁ forward _ _ forwardTag))
  refine ⟨E,lift,_,M₂,B₂,keep base,keep forward,L,R,liftRead,(oldTable base).trans baseRead,?_,?_,?_,?_,?_,?_,?_,⟨payRight⟩⟩
  · rwa [oldTag]
  · rwa [oldTag]
  · rw [leftTag]
    exact ⟨rfl,rfl⟩
  · rw [rightTag]
    exact ⟨rfl,rfl⟩
  · intro x y
    rw [oldTable]
    exact forwardRead x y
  · intro x x'
    rw [leftTable]
    exact map_restrictedSeriesTable E (M forward) (M reverse) A (exactCrossAdjoint A)
      forwardRead (fun y x => reverseRead x y) x x'
  · intro y y'
    rw [rightTable]
    change E.intoQbar (restrictedSeriesTable (M₁ rev) (M₁ fwd) (Dom 0) y.val y'.val) = _
    rw [show M₁ rev = M reverse from appendOne_old _ _ _, show M₁ fwd = M forward from appendOne_old _ _ _]
    exact map_restrictedSeriesTable E (M reverse) (M forward) (exactCrossAdjoint A) A
      (fun y x => reverseRead x y) forwardRead y y'

end SymPlGH.TwoSorted.TwinPhaseCompletionData
