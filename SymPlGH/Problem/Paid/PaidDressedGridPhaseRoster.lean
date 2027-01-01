module

public import SymPlGH.Problem.Paid.PaidDressedGramWithCross
public import SymPlGH.Problem.Paid.PaidDressedTwinPhasePowers
public import SymPlGH.Problem.Paid.PaidGridClassEquality

@[expose] public section

attribute [local simp] Function.swap

/-!
# The joint grid equality and physical Gram phases

The grid chart and the dressed Gram are paid from one common
native roster. The appropriate ordered placement of the grid
chart gives the grid equality. All phase powers, the physical
twin mask, and the literal Gram remain available on the shore.
-/

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation Qbar)
open SymPlGH.GHStatement SymPlGH.TypedPendant
open PlanarHom.Boolean (Cube)
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.HomogeneousSourceOrientation
open SymPlGH.Bridge (qbarComplexEmbedding)
open SymPlGH.Statement (qbarComplexPhase)
open scoped Classical BigOperators Matrix

variable {F : ExactFieldPresentation} {l r c d e : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

/-- The grid-site map on whichever physical shore is selected. -/
def gridShoreSite (left : Dom 0 → Cube e) (right : Dom 1 → Cube e) :
    (side : Bool) → Dom (crossCapRoot side) → Cube e
  | false => left
  | true => right

set_option backward.isDefEq.respectTransparency false in
/-- For a grid cross table with regular coordinates, a domain product query over a larger field
    realizes the native table, the dressed Gram matrix, its `n`-th phase power, that phase power on
    native twins, and the equality indicator of grid shore sites. -/
theorem exists_paidDressedGridPhaseRoster
    [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (N C : Dom 0 × Dom 1 → Qbarˣ) (relations : D.RespectsActualCrossRelations N)
    (gridRelations : D.RespectsActualCrossRelations C)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (left : Dom 0 → Cube e) (right : Dom 1 → Cube e)
    (leftOnto : Function.Surjective left) (rightOnto : Function.Surjective right)
    (κ : Fin e → ℂ) (regular : ∀ j, κ j ^ 2 ≠ 1)
    (scale : ℂ) (live : scale ≠ 0)
    (gridRead : ∀ x y, qbarComplexEmbedding (C (x,y) : Qbar) =
      scale * cubeCoordinateProduct κ (left x) (right y))
    (side : Bool) (n : ℕ) (positive : 0 < n) :
    let tag := crossCapRoot side
    ∃ (E : ExactFieldPresentation) (lift : F.K →ₐ[ℚ] E.K) (b : ℕ)
      (M : Fin b → Matrix (Fin (l+r)) (Fin (l+r)) E.K)
      (B : Fin b → Fin 2 → Fin 2 → Prop) (base gram phase twin equal : Fin b),
      (∀ x, E.intoQbar (lift x) = F.intoQbar x) ∧
      M base = Matrix.of (fun x y => lift (D.nativeTable x y)) ∧ B base 0 1 ∧
      B gram tag tag ∧ B phase tag tag ∧ B twin tag tag ∧ B equal tag tag ∧
      (∀ (x y : Dom tag), E.intoQbar (M gram x.val y.val) = D.dressedGramOn N side x y) ∧
      (∀ (x y : Dom tag), E.intoQbar (M phase x.val y.val) = qbarComplexPhase (D.dressedGramOn N side x y) ^ n) ∧
      (∀ (x y : Dom tag), E.intoQbar (M twin x.val y.val) =
        if D.NativeTwins tag x y then qbarComplexPhase (D.dressedGramOn N side x y) ^ n else 0) ∧
      (∀ (x y : Dom tag), M equal x.val y.val =
        if gridShoreSite left right side x = gridShoreSite left right side y then 1 else 0) ∧
      Nonempty (DomainProductQuery E.planarHomBasis M (fun i : Fin 0 => i.elim0) (fun _ => 1) Dom
        B emptyPolicies SymPlGH.GHStatement.publicInputBits.toFinEncoding
        (numberFieldEncoding F.planarHomBasis).toFinEncoding (value D.originalPresentation.symmetricBlockPresentation)) := by
  let tag := crossCapRoot side
  let far := crossCapRoot (!side)
  let coeff : Qbar →*₀ Qbar := (powMonoidWithZeroHom positive.ne').comp qbarComplexPhase
  obtain ⟨E,lift,b,M,B,base,cross,gram,phase,liftRead,orig,baseTag,crossTag,gramTag,phaseTag,
    crossRead,gramRead,phaseRead,⟨paid⟩⟩ := D.exists_paidDressedGramWithCross N C relations gridRelations side coeff
  obtain ⟨G,φ,M₁,B₁,φRead,keep,twPlaced,twRead,⟨payTwins⟩⟩ :=
    D.exists_appendNativeTwinMask reduced zeroFree side E lift M B base phase liftRead
      orig baseTag phaseTag paid
  let twin := Fin.last (b+4)
  let cross₁ := cross.castAdd 5
  let reverse := Fin.last (b+5)
  let M₂ := appendOne M₁ (M₁ cross₁)ᵀ
  let B₂ := appendOne B₁ (fun x y => B₁ cross₁ y x)
  let U : Fin 0 → Fin (l+r) → G.K := Fin.elim0
  let qgrid := cond side reverse (cross₁.castAdd 1)
  have gridTag : B₂ qgrid tag far := by
    cases side
    · simpa only [B₂,qgrid,Bool.cond_false,appendOne_old,cross₁,tag,far,Bool.not_false,crossCapRoot,
        (keep cross).2] using crossTag
    · simpa only [B₂,qgrid,Bool.cond_true,reverse,appendOne_aux,cross₁,tag,far,Bool.not_true,crossCapRoot,
        (keep cross).2] using crossTag
  have source_read (x : Dom 0) (y : Dom 1) : G.complexEmbedding (M₁ cross₁ x.val y.val) =
      scale * cubeCoordinateProduct κ (left x) (right y) := by
    change qbarComplexEmbedding (G.intoQbar (M₁ (cross.castAdd 5) x.val y.val)) = _
    rw [(keep cross).1,φRead,crossRead,gridRead]
  have exactGrid (x : Dom tag) (y : Dom far) : G.complexEmbedding (M₂ qgrid x.val y.val) =
      scale * cubeCoordinateProduct κ (gridShoreSite left right side x) (gridShoreSite left right (!side) y) := by
    cases side
    · change G.complexEmbedding (M₂ (cross₁.castAdd 1) x.val y.val) =
        scale * cubeCoordinateProduct κ (left x) (right y)
      rw [show M₂ (cross₁.castAdd 1) = M₁ cross₁ from appendOne_old _ _ _]
      exact source_read x y
    · change G.complexEmbedding (M₂ (Fin.last (b+5)) x.val y.val) =
        scale * cubeCoordinateProduct κ (right x) (left y)
      rw [show M₂ (Fin.last (b+5)) = (M₁ cross₁)ᵀ from appendOne_aux _ _,Matrix.transpose_apply,source_read]
      congr 1
      unfold cubeCoordinateProduct
      apply Finset.prod_congr rfl
      intro j _
      exact if_congr eq_comm rfl rfl
  have onto : Function.Surjective (gridShoreSite left right (!side)) := by cases side <;> assumption
  let payTranspose := payTwins.comp (transposeAppendStructuredFiniteQuery G.planarHomBasis
    M₁ U Dom B₁ emptyPolicies cross₁ tag)
  obtain ⟨J,ψ,H,ψRead,eqRead,⟨payGrid⟩⟩ := exists_paidGridClassEquality G
    M₂ U Dom B₂ emptyPolicies qgrid tag far gridTag (gridShoreSite left right side)
    (gridShoreSite left right (!side)) onto κ regular scale live exactGrid payTranspose
  let same (x y : Fin 2) := x = tag ∧ y = tag
  let Hsq := gramModulusSquare H
  let Ind := gramUnitIndicator Hsq
  let M₃ := appendOne (appendOne (appendOne (fun i x y => ψ (M₂ i x y)) H) Hsq) Ind
  let B₃ := appendOne (appendOne (appendOne B₂ same) same) same
  let preserve (i : Fin (b+5)) : Fin (b+9) :=
    ((((i.castAdd 1).castAdd 1).castAdd 1).castAdd 1)
  let keepOld (i : Fin b) := preserve (i.castAdd 5)
  have keepValue (i : Fin (b+5)) : M₃ (preserve i) = fun x y => ψ (M₁ i x y) := by
    simp only [M₃,M₂,preserve,appendOne_old]
  have keepTag (i : Fin (b+5)) : B₃ (preserve i) = B₁ i := by
    simp only [B₃,B₂,preserve,appendOne_old]
  have project (i : Fin b) : M₃ (keepOld i) = fun x y => ψ (φ (M i x y)) := by
    rw [show keepOld i = preserve (i.castAdd 5) from rfl,keepValue,(keep i).1]
  have originalTag (i : Fin b) : B₃ (keepOld i) = B i := by rw [show keepOld i = preserve (i.castAdd 5) from rfl,
    keepTag,(keep i).2]
  have noUnary : (fun (i : Fin 0) x => ψ (U i x)) =
      (fun (i : Fin 0) => (i.elim0 : Fin (l+r) → J.K)) := funext (fun i => i.elim0)
  rw [noUnary] at payGrid
  let equal := Fin.last (b+8)
  refine ⟨J,ψ.comp (φ.comp lift),_,M₃,B₃,keepOld base,keepOld gram,keepOld phase,preserve twin,equal,
    fun z => (ψRead _).trans ((φRead _).trans (liftRead z)),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,⟨payGrid⟩⟩
  · rw [project,orig]; rfl
  · rwa [originalTag]
  · rwa [originalTag]
  · rwa [originalTag]
  · rw [keepTag]; exact twPlaced
  · simp [B₃,equal,same,tag,appendOne_aux]
  · intro x y
    rw [project,ψRead,φRead,gramRead]
  · intro x y
    rw [project,ψRead,φRead,phaseRead]
    rfl
  · intro x y
    rw [keepValue,ψRead,twRead,phaseRead]
    rfl
  · intro x y
    rw [show M₃ equal = Ind from appendOne_aux _ _]
    exact eqRead x y

end SymPlGH.TwoSorted.TwinPhaseCompletionData
