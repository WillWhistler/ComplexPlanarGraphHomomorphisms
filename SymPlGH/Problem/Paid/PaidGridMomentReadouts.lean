module

public import SymPlGH.Problem.Paid.PaidSameShorePhaseSandwich
public import SymPlGH.Problem.Paid.PaidGridMomentAmplitude
public import SymPlGH.Problem.Paid.PaidGridSeriesSandwich

/-!
# Paid character probes from the physical phase moments

The two twin phase caps cancel the powered component gauge.
A diagonal read detects the common positive amplitude under
public nonhardness. Series composition by grid equality yields
the exact sum of the active character kernels.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation Qbar)
open SymPlGH.GHStatement SymPlGH.TypedPendant
open PlanarHom.Boolean (Cube character)
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.HomogeneousSourceOrientation
open scoped Classical BigOperators Matrix

variable {F : ExactFieldPresentation} {l r c d b u : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

set_option backward.isDefEq.respectTransparency false in
/-- The S8 moment interaction and its grid collapse are jointly
paid after attaching the two directed twin caps. -/
theorem exists_paidGridMomentReadouts
    [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (E : ExactFieldPresentation) (lift : F.K →+* E.K)
    (fieldRead : ∀ z, E.intoQbar (lift z) = F.intoQbar z)
    (M : Fin b → Matrix (Fin (l+r)) (Fin (l+r)) E.K) (U : Fin u → Fin (l+r) → E.K)
    (B : Fin b → Fin 2 → Fin 2 → Prop) (P : Fin u → Fin 2 → Prop)
    (base twin phase equal : Fin b) (tag : Fin 2)
    (originalRead : M base = Matrix.of (fun x y => lift (D.nativeTable x y))) (baseTag : B base 0 1)
    (twinTag : B twin tag tag) (phaseTag : B phase tag tag) (equalTag : B equal tag tag)
    (paid : DomainProductQuery E.planarHomBasis M U (fun _ => 1) Dom B P
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding F.planarHomBasis).toFinEncoding (value D.originalPresentation.symmetricBlockPresentation))
    {A : Type} [Fintype A] {width e : ℕ} (coord : Dom tag ≃ A × (Fin width × Cube e))
    (widthPositive : 0 < width) (ω : Dom tag → ℂ) (n : ℕ)
    (unitPhase : ∀ x, ω x * star (ω x) = 1)
    (twinPreserves : ∀ x y : Dom tag, D.NativeTwins tag x y → (coord x).1 = (coord y).1)
    (twinRead : ∀ x y : Dom tag, E.complexEmbedding (M twin x.val y.val) =
      if (coord x).1 = (coord y).1 ∧ (coord x).2.2 = (coord y).2.2 then (ω x * star (ω y)) ^ n else 0)
    (phaseRead : ∀ x y : Dom tag, E.complexEmbedding (M phase x.val y.val) =
      if (coord x).1 = (coord y).1 then (ω x * star (ω y)) ^ n else 0)
    (equalRead : ∀ x y : Dom tag, M equal x.val y.val = if (coord x).2.2 = (coord y).2.2 then 1 else 0)
    (coef : A → ℂ) (h : A → Cube e) (law : ∀ a s,
      gridComponentMoment coord ω n a s = coef a * (character (h a) s : ℂ)) :
    ∃ (M' : Fin (b+7) → Matrix (Fin (l+r)) (Fin (l+r)) E.K)
      (U' : Fin (u+2) → Fin (l+r) → E.K) (B' : Fin (b+7) → Fin 2 → Fin 2 → Prop)
      (P' : Fin (u+2) → Fin 2 → Prop) (L : ℝ),
      0 < L ∧ (∀ a, coef a ≠ 0 → ‖coef a‖ ^ 2 = L) ∧
      (∀ i : Fin b, M' (i.castAdd 7) = M i ∧ B' (i.castAdd 7) = B i) ∧
      (∀ i : Fin u, U' (i.castAdd 2) = U i ∧ P' (i.castAdd 2) = P i) ∧
      B' ((Fin.last (b+4)).castAdd 2) tag tag ∧ B' (Fin.last (b+6)) tag tag ∧
      (∀ x y : Dom tag, E.complexEmbedding (M' ((Fin.last (b+4)).castAdd 2) x.val y.val) =
        if (coord x).1 = (coord y).1 then ((‖coef (coord x).1‖ ^ 2 : ℝ) : ℂ) *
          (character (h (coord x).1) (coord x).2.2 : ℂ) * (character (h (coord x).1) (coord y).2.2 : ℂ) else 0) ∧
      (∀ x y : Dom tag, E.complexEmbedding (M' (Fin.last (b+6)) x.val y.val) =
        (width : ℂ)^2 * (L : ℂ) * ∑ a ∈ Finset.univ.filter (fun a => coef a ≠ 0),
          (character (h a) (coord x).2.2 : ℂ) * (character (h a) (coord y).2.2 : ℂ)) ∧
      Nonempty (DomainProductQuery E.planarHomBasis M' U' (fun _ => 1) Dom B' P'
        SymPlGH.GHStatement.publicInputBits.toFinEncoding (numberFieldEncoding F.planarHomBasis).toFinEncoding
        (value D.originalPresentation.symmetricBlockPresentation)) := by
  let : Nonempty (Dom tag) := by fin_cases tag <;> assumption
  obtain ⟨M₁,U₁,B₁,P₁,keep,keepU,_,_,kTag,_,_,payRead,⟨paidK⟩⟩ :=
    exists_paidSameShorePhaseSandwich E.planarHomBasis M U Dom B P twin phase tag twinTag phaseTag paid
  let k := Fin.last (b+4)
  let Sw : Matrix (Dom tag) (Dom tag) ℂ := fun x y => E.complexEmbedding (M₁ k x.val y.val)
  let Q : Matrix (Dom tag) (Dom tag) ℂ := fun x y => E.complexEmbedding (M phase x.val y.val)
  let T : Matrix (Dom tag) (Dom tag) ℂ := fun x y => E.complexEmbedding (M twin x.val y.val)
  have momentRead (x y : Dom tag) : Sw x y = if (coord x).1 = (coord y).1 then
      gridComponentMoment coord ω n (coord x).1 (coord x).2.2 *
        star (gridComponentMoment coord ω n (coord y).1 (coord y).2.2) else 0 := by
    change E.complexEmbedding (M₁ k x.val y.val) = _
    rw [payRead,map_mul,map_mul,map_sum,map_sum]
    apply gridMomentSandwich_eq_moments coord ω n T Q unitPhase
    · intro a b
      dsimp only [T]
      rw [twinRead]
      split_ifs <;> rfl
    · exact phaseRead
  have characterRead := gridMomentForm_eq_characters coord ω n Sw momentRead coef h law
  have base₁ : M₁ (base.castAdd 5) = Matrix.of (fun x y => lift (D.nativeTable x y)) :=
    (keep base).1.trans originalRead
  have baseTag₁ : B₁ (base.castAdd 5) 0 1 := by rw [(keep base).2]; exact baseTag
  obtain ⟨L,positive,amplitude⟩ := D.exists_commonGridMomentAmplitude reduced zeroFree notHard E lift fieldRead
    M₁ U₁ B₁ P₁ (base.castAdd 5) k tag base₁ baseTag₁ kTag paidK coord widthPositive twinPreserves coef
    (gridMomentForm_diagonal_eq_characterNorm coord ω n Sw momentRead coef h law)
  let g := equal.castAdd 5
  have gTag : B₁ g tag tag := by rw [show g = equal.castAdd 5 from rfl,(keep equal).2]; exact equalTag
  let same (x y : Fin 2) := x = tag ∧ y = tag
  let first := restrictedSeriesTable (M₁ g) (M₁ k) (Dom tag)
  let final := restrictedSeriesTable first (M₁ g) (Dom tag)
  let M₂ := appendOne (appendOne M₁ first) final
  let B₂ := appendOne (appendOne B₁ same) same
  let Eq : Matrix (Dom tag) (Dom tag) ℂ := fun x y => if (coord x).2.2 = (coord y).2.2 then 1 else 0
  have readE (x y : Dom tag) : E.complexEmbedding (M₁ g x.val y.val) = Eq x y := by
    change E.complexEmbedding (M₁ (equal.castAdd 5) x.val y.val) = _
    rw [(keep equal).1,equalRead]
    split_ifs with sameSite <;> simp [Eq,sameSite]
  have firstRead (x y : Dom tag) : E.complexEmbedding (first x.val y.val) = (Eq * Sw) x y :=
    mapRestrictedSeriesTable_eq_mul E.complexEmbedding (Dom tag) (M₁ g) (M₁ k) Eq Sw
      readE (fun _ _ => rfl) x y
  let S (a : A) : Matrix (Cube e) (Cube e) ℂ := fun s t => ((‖coef a‖ ^ 2 : ℝ) : ℂ) *
    (character (h a) s : ℂ) * (character (h a) t : ℂ)
  have finalRead (x y : Dom tag) :
      E.complexEmbedding (final x.val y.val) = (width : ℂ)^2 * (L : ℂ) *
        ∑ a ∈ Finset.univ.filter (fun a => coef a ≠ 0),
          (character (h a) (coord x).2.2 : ℂ) * (character (h a) (coord y).2.2 : ℂ) := by
    have exactSeries := mapRestrictedSeriesTable_eq_mul E.complexEmbedding (Dom tag) first (M₁ g)
      (Eq * Sw) Eq firstRead readE x y
    rw [exactSeries,gridEqualitySandwich_eq_sum coord Eq Sw S (by intro a b; unfold Eq; split_ifs <;> rfl)
      characterRead]
    unfold S
    rw [gridCharacterSum_eq_active coef h L amplitude,← mul_assoc]
  let payGrid := paidK.comp (appendGridSeriesSandwichStructuredFiniteQuery E.planarHomBasis M₁ U₁ Dom B₁ P₁ g k tag gTag kTag)
  refine ⟨M₂,U₁,B₂,P₁,L,positive,amplitude,?_,keepU,?_,?_,?_,?_,⟨payGrid⟩⟩
  · intro i
    have cast : i.castAdd 7 = ((i.castAdd 5).castAdd 1).castAdd 1 := rfl
    rw [cast]
    simpa only [M₂,B₂,appendOne_old] using keep i
  · have cast : ((Fin.last (b+4)).castAdd 2) = (k.castAdd 1).castAdd 1 := rfl
    simpa only [cast,B₂,appendOne_old] using kTag
  · simp [B₂,same,appendOne_aux]
  · intro x y
    have cast : ((Fin.last (b+4)).castAdd 2) = (k.castAdd 1).castAdd 1 := rfl
    rw [cast]
    simpa only [M₂,appendOne_old] using characterRead x y
  · intro x y
    rw [show M₂ (Fin.last (b+6)) = final from appendOne_aux _ _]
    exact finalRead x y

end SymPlGH.TwoSorted.TwinPhaseCompletionData
