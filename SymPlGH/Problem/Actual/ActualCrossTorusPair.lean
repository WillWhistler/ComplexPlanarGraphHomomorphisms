module

public import SymPlGH.Problem.Actual.ActualCrossTorus

/-!
# Joint payment of two saturated cross points

One finite native roster tests the saturated relations. Append
both prescribed points by interpolation against this roster,
keeping each earlier label under the same exact field embedding.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation Qbar)
open SymPlGH.GHStatement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.HomogeneousSourceOrientation
open SymPlGH
open scoped Classical Matrix

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

set_option backward.isDefEq.respectTransparency false in
/-- A torus pair of actual cross tables is reachable. -/
theorem exists_paidActualCrossTorusPair {s t : Fin 2}
    (first second : Dom s × Dom t → Qbarˣ)
    (firstRelations : D.RespectsActualCrossRelations first)
    (secondRelations : D.RespectsActualCrossRelations second) :
    ∃ (E : ExactFieldPresentation) (lift : F.K →ₐ[ℚ] E.K) (b : ℕ)
      (M : Fin b → Matrix (Fin (l+r)) (Fin (l+r)) E.K)
      (B : Fin b → Fin 2 → Fin 2 → Prop) (base i j : Fin b),
      (∀ z, E.intoQbar (lift z) = F.intoQbar z) ∧
      M base = Matrix.of (fun x y => lift (D.nativeTable x y)) ∧ B base 0 1 ∧
      B i s t ∧ B j s t ∧
      (∀ (x : Dom s) (y : Dom t), E.intoQbar (M i x.val y.val) = (first (x,y) : Qbar)) ∧
      (∀ (x : Dom s) (y : Dom t), E.intoQbar (M j x.val y.val) = (second (x,y) : Qbar)) ∧
      Nonempty (DomainProductQuery E.planarHomBasis M (fun i : Fin 0 => i.elim0) (fun _ => 1) Dom
        B emptyPolicies SymPlGH.GHStatement.publicInputBits.toFinEncoding
        (numberFieldEncoding F.planarHomBasis).toFinEncoding (value D.originalPresentation.symmetricBlockPresentation)) := by
  obtain ⟨a,roster,tests⟩ := D.exists_finiteActualCrossRoster s t
  let allowed (x y : Fin 2) := x = s ∧ y = t
  let M := appendFamily (fun _ : Fin 1 => Matrix.of D.nativeTable)
    (fun i => D.actualBinaryValue (roster i).val)
  let B := appendFamily sidePolicies (fun _ : Fin a => allowed)
  let U : Fin 0 → Fin (l+r) → F.K := Fin.elim0
  let old (i : Fin a) : Fin (1+a) := i.natAdd 1
  have place (i : Fin a) (x y : Fin 2) (h : allowed x y) : B (old i) x y := by
    simpa only [B,old,appendFamily_new] using h
  have reads (i : Fin a) (p : Dom s × Dom t) :
      (D.actualCrossUnitTable (roster i) p : Qbar) =
        F.intoQbar (M (old i) p.1.val p.2.val) := by
    rw [show M (old i) = D.actualBinaryValue (roster i).val from appendFamily_new _ _ _]
    rfl
  have exactRelations (target : Dom s × Dom t → Qbarˣ) (relations : D.RespectsActualCrossRelations target)
      (e : Dom s × Dom t → ℤ)
      (equal : ∀ i, torusCharacter e (D.actualCrossUnitTable (roster i)) = 1) :
      torusCharacter e target = 1 := by
    apply relations e
    apply (tests e).mp
    intro i
    rw [equal]
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1,Nat.one_pos,one_pow _⟩
  let left (p : Dom s × Dom t) := p.1.val
  let right (p : Dom s × Dom t) := p.2.val
  let unitTable (i : Fin a) := D.actualCrossUnitTable (roster i)
  obtain ⟨G,φ,J,φRead,JRead,⟨payFirst⟩⟩ := exists_fixedFieldTorusPointQuery
    F M U (fun _ => 1) Dom B emptyPolicies old allowed place left right unitTable first reads
    (exactRelations first firstRelations) (D.actualBinaryFamilyPublicQuery (fun i => (roster i).val))
  let M₁ := appendOne (fun i x y => φ (M i x y)) J
  let B₁ := appendOne B allowed
  let U₁ : Fin 0 → Fin (l+r) → G.K := Fin.elim0
  let past (i : Fin a) := (old i).castAdd 1
  have one : (fun _ : Fin (l+r) => φ (1 : F.K)) = fun _ => (1 : G.K) :=
    funext fun _ => map_one φ
  have empty : (fun (i : Fin 0) x => φ (U i x)) = U₁ := funext (fun i => i.elim0)
  rw [one,empty] at payFirst
  have place' (i : Fin a) (x y : Fin 2) (h : allowed x y) : B₁ (past i) x y := by
    simpa only [B₁,past,appendOne_old] using place i x y h
  have reads' (i : Fin a) (p : Dom s × Dom t) :
      (unitTable i p : Qbar) = G.intoQbar (M₁ (past i) (left p) (right p)) := by
    rw [show M₁ (past i) = (fun x y => φ (M (old i) x y)) from appendOne_old _ _ _,φRead]
    exact reads i p
  obtain ⟨E,ψ,K,ψRead,KRead,⟨paySecond⟩⟩ := exists_fixedFieldTorusPointQuery
    G M₁ U₁ (fun _ => 1) Dom B₁ emptyPolicies past allowed place' left right unitTable second reads'
    (exactRelations second secondRelations) payFirst
  have one' : (fun _ : Fin (l+r) => ψ (1 : G.K)) = fun _ => (1 : E.K) :=
    funext fun _ => map_one ψ
  have empty' : (fun (i : Fin 0) x => ψ (U₁ i x)) =
      (fun (i : Fin 0) => (i.elim0 : Fin (l+r) → E.K)) := funext (fun i => i.elim0)
  rw [one',empty'] at paySecond
  let M₂ := appendOne (fun i x y => ψ (M₁ i x y)) K
  let B₂ := appendOne B₁ allowed
  let base := (((0 : Fin 1).castAdd a).castAdd 1).castAdd 1
  let i := (Fin.last (1+a)).castAdd 1
  let j := Fin.last (1+a+1)
  refine ⟨E,ψ.comp φ,_,M₂,B₂,base,i,j,fun z => (ψRead _).trans (φRead z),
    ?_,?_,?_,?_,?_,?_,⟨paySecond⟩⟩
  · simp only [M₂,M₁,M,base,appendOne_old,appendFamily_old]
    rfl
  · simp [B₂,B₁,B,base,appendOne_old,appendFamily_old,sidePolicies,PlanarHom.TypedBipartiteContext.crossPolicy]
  · simp [B₂,B₁,i,allowed,appendOne_old,appendOne_aux]
  · simp [B₂,j,allowed,appendOne_aux]
  · intro x y
    simp only [M₂,M₁,i,appendOne_old,appendOne_aux,ψRead]
    exact JRead (x,y)
  · intro x y
    simp only [M₂,j,appendOne_aux]
    exact KRead (x,y)

end SymPlGH.TwoSorted.TwinPhaseCompletionData
