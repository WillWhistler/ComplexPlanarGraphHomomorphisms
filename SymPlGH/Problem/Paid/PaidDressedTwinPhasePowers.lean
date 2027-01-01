module

public import SymPlGH.Problem.Paid.PaidDressedGramCoefficient
public import SymPlGH.Problem.Paid.PaidNormalizedOriginalGram
public import SymPlGH.Problem.Paid.PaidGramSupportResources
public import SymPlGH.Problem.Source.SourceTypedEntryProducts
public import SymPlGH.Statement.QbarNormPhase

@[expose] public section

attribute [local simp] Function.swap

/-!
# The powered component and twin phases in one paid roster

Positive coefficient powers retain the support of the dressed Gram.
The original normalized Gram supplies the actual twin indicator at
the selected shore. Masking the powered component phase by this
indicator gives the powered twin phase in the same exact field.
-/

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation Qbar)
open SymPlGH.GHStatement SymPlGH.TypedPendant
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.HomogeneousSourceOrientation
open SymPlGH.Bridge (qbarComplexEmbedding)
open SymPlGH.Statement (qbarComplexPhase)
open scoped Classical BigOperators Matrix

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

set_option backward.isDefEq.respectTransparency false in
/-- Append the original physical twin mask to a placed same-shore
label while retaining the whole paid palette over one extension. -/
theorem exists_appendNativeTwinMask
    [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0) (side : Bool)
    (E : ExactFieldPresentation) (lift : F.K →ₐ[ℚ] E.K) {b : ℕ}
    (M : Fin b → Matrix (Fin (l+r)) (Fin (l+r)) E.K)
    (B : Fin b → Fin 2 → Fin 2 → Prop) (base phase : Fin b)
    (fieldRead : ∀ x, E.intoQbar (lift x) = F.intoQbar x)
    (baseRead : M base = Matrix.of (fun x y => lift (D.nativeTable x y)))
    (baseTag : B base 0 1) (phaseTag : B phase (crossCapRoot side) (crossCapRoot side))
    (access : DomainProductQuery E.planarHomBasis M (fun i : Fin 0 => i.elim0) (fun _ => 1) Dom
      B emptyPolicies SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding F.planarHomBasis).toFinEncoding (value D.originalPresentation.symmetricBlockPresentation)) :
    let tag := crossCapRoot side
    ∃ (G : ExactFieldPresentation) (φ : E.K →ₐ[ℚ] G.K)
      (M' : Fin (b+5) → Matrix (Fin (l+r)) (Fin (l+r)) G.K)
      (B' : Fin (b+5) → Fin 2 → Fin 2 → Prop),
      (∀ z, G.intoQbar (φ z) = E.intoQbar z) ∧
      (∀ i : Fin b, M' (i.castAdd 5) = (fun x y => φ (M i x y)) ∧ B' (i.castAdd 5) = B i) ∧
      B' (Fin.last (b+4)) tag tag ∧
      (∀ (x y : Dom tag), G.intoQbar (M' (Fin.last (b+4)) x.val y.val) =
        if D.NativeTwins tag x y then E.intoQbar (M phase x.val y.val) else 0) ∧
      Nonempty (DomainProductQuery G.planarHomBasis M' (fun i : Fin 0 => i.elim0) (fun _ => 1) Dom
        B' emptyPolicies SymPlGH.GHStatement.publicInputBits.toFinEncoding
        (numberFieldEncoding F.planarHomBasis).toFinEncoding (value D.originalPresentation.symmetricBlockPresentation)) := by
  let tag := crossCapRoot side
  let leaf := crossCapRoot (!side)
  let U : Fin 0 → Fin (l+r) → E.K := Fin.elim0
  let rev := Fin.last b
  let M₁ := appendOne M (M base)ᵀ
  let B₁ := appendOne B (fun x y => B base y x)
  let input := cond side rev (base.castAdd 1)
  have nativeSym (x y : Fin (l+r)) : D.nativeTable x y = D.nativeTable y x :=
    D.originalPresentation.symmetricBlockPresentation.interaction.symmetric x y
  have inputPlaced : B₁ input tag leaf := by
    cases side
    · simpa only [input,tag,leaf,B₁,Bool.cond_false,Bool.not_false,appendOne_old,crossCapRoot] using baseTag
    · simpa only [input,rev,tag,leaf,B₁,Bool.cond_true,Bool.not_true,appendOne_aux,crossCapRoot] using baseTag
  have originalRead (x y : Fin (l+r)) :
      E.complexEmbedding (M₁ input x y) = F.complexEmbedding (D.nativeTable x y) := by
    have read (i j : Fin (l+r)) : E.complexEmbedding (M base i j) =
        F.complexEmbedding (D.nativeTable i j) := by
      rw [baseRead]
      exact congrArg qbarComplexEmbedding (fieldRead (D.nativeTable i j))
    cases side
    · simpa only [M₁,input,Bool.cond_false,appendOne_old] using read x y
    · simpa only [M₁,input,rev,Bool.cond_true,appendOne_aux,Matrix.transpose_apply,nativeSym y x] using read y x
  let A : Matrix (Fin (l+r)) (Dom leaf) ℂ := fun i j => E.complexEmbedding (M₁ input i j.val)
  have live (x : Dom tag) : ∃ y, A x.val y ≠ 0 := by
    have inhabited : Nonempty (Dom leaf) := by cases side <;> assumption
    let y := Classical.choice inhabited
    refine ⟨y,?_⟩
    change E.complexEmbedding (M₁ input x.val y.val) ≠ 0
    rw [originalRead]
    cases side
    · exact (map_ne_zero _).mpr (D.nativeTable_zeroFree zeroFree x y)
    · rw [nativeSym]
      exact (map_ne_zero _).mpr (D.nativeTable_zeroFree zeroFree y x)
  have classes (x y : Dom tag) : FlatRowsProportional A x.val y.val ↔ D.NativeTwins tag x y := by
    constructor
    · rintro ⟨a,ha,read⟩
      have proportional (j : Dom leaf) :
          F.complexEmbedding (D.nativeTable x.val j.val) = a * F.complexEmbedding (D.nativeTable y.val j.val) := by
        have h := read j
        change E.complexEmbedding (M₁ input x.val j.val) = a * E.complexEmbedding (M₁ input y.val j.val) at h
        simpa only [originalRead] using h
      cases side
      · exact D.nativeTwins_of_proportionalRows reduced zeroFree x y ⟨a,ha,proportional⟩
      · apply D.nativeTwins_of_proportionalColumns reduced zeroFree x y
        refine ⟨a,ha,fun j => ?_⟩
        simpa only [nativeSym x.val j.val,nativeSym y.val j.val] using proportional j
    · intro same
      obtain ⟨a,torsion,row,_⟩ := D.nativeTable_twinResponse tag x y same
      refine ⟨F.complexEmbedding a,(map_ne_zero _).mpr torsion.isUnit.ne_zero,fun j => ?_⟩
      change E.complexEmbedding (M₁ input x.val j.val) =
        F.complexEmbedding a * E.complexEmbedding (M₁ input y.val j.val)
      first | rw [originalRead,originalRead,row,map_mul] | (rw [originalRead, originalRead, row]; dsimp only; rw [map_mul])
  let payRev := access.comp (transposeAppendStructuredFiniteQuery E.planarHomBasis M U Dom B emptyPolicies base tag)
  obtain ⟨G,φ,H,embed,gramRead,⟨paidGram⟩⟩ :=
    exists_paidNormalizedHermitianRowGram E M₁ U Dom B₁ emptyPolicies input tag leaf inputPlaced payRev
  let P (x y : Fin 2) := x = tag ∧ y = tag
  let M₂ := appendOne (fun i x y => φ (M₁ i x y)) H
  let V : Fin 0 → Fin (l+r) → G.K := Fin.elim0
  let B₂ := appendOne B₁ P
  let gram := Fin.last (b+1)
  have gramTag : B₂ gram tag tag := by simp [B₂,gram,P,appendOne_aux]
  have gramTable : M₂ gram = H := appendOne_aux _ _
  have addMask := gramModulusAndIndicatorAppendStructuredFiniteQuery G.planarHomBasis
    M₂ V Dom B₂ emptyPolicies gram tag gramTag A G.complexEmbedding (by rw [gramTable]; exact gramRead)
  rw [gramTable] at addMask
  let V₀ := gramModulusSquare H
  let E₀ := gramUnitIndicator V₀
  let M₃ := appendOne (appendOne M₂ V₀) E₀
  let B₃ := appendOne (appendOne B₂ P) P
  let e := Fin.last (b+3)
  let keep (i : Fin b) : Fin (b+4) := (((i.castAdd 1).castAdd 1).castAdd 1).castAdd 1
  let f := keep phase
  have keepTable (i : Fin b) : M₃ (keep i) = fun x y => φ (M i x y) := by
    simp only [M₃,M₂,M₁,keep,appendOne_old]
  have keepPolicy (i : Fin b) : B₃ (keep i) = B i := by
    simp only [B₃,B₂,B₁,keep,appendOne_old]
  have eTag : B₃ e tag tag := by simp [B₃,e,P,appendOne_aux]
  have fTag : B₃ f tag tag := by rw [show f = keep phase from rfl,keepPolicy]; exact phaseTag
  have noUnary : (fun (i : Fin 0) x => φ (U i x)) = V := funext (fun i => i.elim0)
  rw [noUnary] at paidGram
  let payMask := paidGram.comp addMask
  let payTwin := payMask.comp (SymPlGH.TypedIncidence.appendParallelProductStructuredFiniteQuery
    G.planarHomBasis M₃ V Dom B₃ emptyPolicies P e f
    (by rintro x y ⟨rfl,rfl⟩; exact ⟨eTag,fTag⟩))
  let M₄ := appendOne M₃ (fun x y => M₃ e x y * M₃ f x y)
  let B₄ := appendOne B₃ P
  have phaseOut (x y : Dom tag) : G.intoQbar (M₃ f x.val y.val) = E.intoQbar (M phase x.val y.val) := by
    rw [show f = keep phase from rfl,keepTable,embed]
  refine ⟨G,φ,M₄,B₄,embed,?_,?_,?_,⟨payTwin⟩⟩
  · intro i
    have cast : i.castAdd 5 = (keep i).castAdd 1 := rfl
    rw [cast]
    exact ⟨(appendOne_old _ _ _).trans (keepTable i),(appendOne_old _ _ _).trans (keepPolicy i)⟩
  · simp [B₄,P,tag,appendOne_aux]
  · intro x y
    have maskRead : E₀ x.val y.val = if D.NativeTwins tag x y then 1 else 0 := by
      dsimp [E₀,V₀]
      rw [gramUnitIndicator_eq_of_live A H G.complexEmbedding gramRead _ _ (live x) (live y)]
      exact if_congr (classes x y) rfl rfl
    change G.intoQbar (M₄ (Fin.last (b+4)) x.val y.val) = _
    rw [show M₄ (Fin.last (b+4)) = (fun i j => M₃ e i j * M₃ f i j) from appendOne_aux _ _,
      map_mul,phaseOut,show M₃ e = E₀ from appendOne_aux _ _,maskRead]
    split_ifs <;> simp

end SymPlGH.TwoSorted.TwinPhaseCompletionData
