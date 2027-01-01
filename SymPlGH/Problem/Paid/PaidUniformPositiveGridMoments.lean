module

public import SymPlGH.Problem.Paid.PaidUniformGridMoments
public import SymPlGH.Problem.Rational.RationalGridProbeTarget

/-!
# Reading the uniform moment from the tied grid frame

One positive baseline and one positive probe per tie suffice.
Their physical lifts coexist with the character sandwich and the
original block in one paid language over an exact field extension.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation Qbar)
open SymPlGH.GHStatement
open PlanarHom.Boolean (Cube character tensor eigenvalue)
open SymPlGH (polynomialClosure)
open SymPlGH.Bridge (qbarComplexEmbedding)
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.HomogeneousSourceOrientation
open scoped Classical BigOperators Matrix

variable {F : ExactFieldPresentation} {l r c d b u : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

set_option backward.isDefEq.respectTransparency false in
/-- The shared tied frame supplies the forms of the modulus probe
and the moment mixture. Its positive rational tensors are lifted
through a paid grid palette before comparing all tie weights. -/
theorem exists_uniformGridMoments_of_tiedGridFrame
    [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (E : ExactFieldPresentation) (lift : F.K →+* E.K)
    (fieldRead : ∀ z, E.intoQbar (lift z) = F.intoQbar z)
    (M : Fin b → Matrix (Fin (l+r)) (Fin (l+r)) E.K) (U : Fin u → Fin (l+r) → E.K)
    (B : Fin b → Fin 2 → Fin 2 → Prop) (T : Fin u → Fin 2 → Prop)
    (base moment : Fin b) (tag : Fin 2)
    (originalRead : M base = Matrix.of (fun x y => lift (D.nativeTable x y)))
    (baseTag : B base 0 1) (placed : B moment tag tag)
    (paid : DomainProductQuery E.planarHomBasis M U (fun _ => 1) Dom B T
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding F.planarHomBasis).toFinEncoding (value D.originalPresentation.symmetricBlockPresentation))
    {A : Type} [Fintype A] [Nonempty A] {width e a gridCount : ℕ} (coord : Dom tag ≃ A × (Fin width × Cube e))
    (positive : 0 < width)
    (twins : ∀ x y : Dom tag, D.NativeTwins tag x y → (coord x).1 = (coord y).1)
    (ω : Dom tag → ℂ) (n : ℕ) (coef : A → ℂ) (h : A → Cube e) (L : ℝ) (LPositive : 0 < L)
    (amplitude : ∀ a, coef a ≠ 0 → ‖coef a‖ ^ 2 = L)
    (momentRead : ∀ x y : Dom tag, E.complexEmbedding (M moment x.val y.val) =
      if (coord x).1 = (coord y).1 then ((‖coef (coord x).1‖ ^ 2 : ℝ) : ℂ) *
        (character (h (coord x).1) (coord x).2.2 : ℂ) * (character (h (coord x).1) (coord y).2.2 : ℂ) else 0)
    (law : ∀ a s, gridComponentMoment coord ω n a s = coef a * (character (h a) s : ℂ))
    (Pr : Matrix (Cube e) (Cube e) ℂ) (ρ : Fin e → ℝ) (strict : ∀ j, 0 < ρ j ∧ ρ j < 1)
    (prScale : ℝ) (prScalePositive : 0 < prScale)
    (prRead : ∀ s t, Pr s t = (prScale * tensor ρ s t : ℝ))
    (σ : Cube e ≃ Cube e) (group : Fin e → Fin a) (pa pb sa sb : Fin a → ℂ)
    (tiedProbe : ∀ s t, Pr s t = ∏ j, if σ s j = σ t j then pa (group j) else pb (group j))
    (tiedSandwich : ∀ s t,
      (width : ℂ)^2 * (L : ℂ) * (∑ a ∈ Finset.univ.filter (fun a => coef a ≠ 0),
        (character (h a) s : ℂ) * (character (h a) t : ℂ)) =
        ∏ j, if σ s j = σ t j then sa (group j) else sb (group j))
    (Y : Fin gridCount → Matrix (Cube e) (Cube e) E.K) (labels : Fin gridCount → Fin b)
    (gridPlaced : ∀ i, B (labels i) tag tag)
    (gridRead : ∀ i (x y : Dom tag), M (labels i) x.val y.val =
      Y i (coord x).2.2 (coord y).2.2)
    (probeClosure : ∀ i : Fin (a+1),
      (fun p : Cube e × Cube e =>
        (tensor (gridProbeParameters group i) (σ p.1) (σ p.2) : ℂ)) ∈
        polynomialClosure ((fun x : Cube e × Cube e → E.K => fun p => E.complexEmbedding (x p)) ''
          gridActualBinaryCoordinates Y)) :
    ∃ bits : Cube e, ∀ j s, gridComponentMoment coord ω n j s = coef j * (character bits s : ℂ) := by
  obtain ⟨p,readCoordinates⟩ := exists_signedCoordinates_of_tiedGridProbe Pr σ prScale prScalePositive ρ strict
    prRead group pa pb tiedProbe
  let tie := group ∘ p
  let target := rationalGridProbeTarget group σ
  have targetReal (i : Fin (a+1)) (xy : Cube e × Cube e) :
      ((qbarComplexEmbedding (target i xy : Qbar)).re : ℂ) = qbarComplexEmbedding (target i xy : Qbar) := by
    rw [rationalGridProbeTarget_read,Complex.ofReal_re]
  have targetClosure (i : Fin (a+1)) :
      (fun p => qbarComplexEmbedding (target i p : Qbar)) ∈
        polynomialClosure ((fun x : Cube e × Cube e → E.K => fun p => E.complexEmbedding (x p)) ''
          gridActualBinaryCoordinates Y) := by
    simpa only [target,rationalGridProbeTarget_read] using probeClosure i
  obtain ⟨H,φ,count,M',B',keep,probe,embed,readOld,probePlaced,readNew,⟨available⟩⟩ :=
    exists_paidPositiveGridClosureFamily E M U Dom B T labels tag gridPlaced
      (fun x => (coord x).2.2) (Fintype.card A * width) (Nat.mul_pos Fintype.card_pos positive)
      (gridSiteFibre_card coord) Y gridRead paid target (rationalGridProbeTarget_re_positive group σ)
      targetReal targetClosure
  let lifted := φ.toRingHom.comp lift
  have fieldLift (x : F.K) : H.intoQbar (lifted x) = F.intoQbar x :=
    (embed (lift x)).trans (fieldRead x)
  have origin : M' (keep base) = Matrix.of (fun x y => lifted (D.nativeTable x y)) := by
    rw [(readOld base).1,originalRead]
    rfl
  have basePlaced : B' (keep base) 0 1 := by simpa only [(readOld base).2] using baseTag
  have momentPlaced : B' (keep moment) tag tag := by simpa only [(readOld moment).2] using placed
  have momentLifted (x y : Dom tag) :
      H.complexEmbedding (M' (keep moment) x.val y.val) =
        if (coord x).1 = (coord y).1 then ((‖coef (coord x).1‖ ^ 2 : ℝ) : ℂ) *
          (character (h (coord x).1) (coord x).2.2 : ℂ) *
          (character (h (coord x).1) (coord y).2.2 : ℂ) else 0 := by
    rw [(readOld moment).1, Matrix.map_apply]
    change qbarComplexEmbedding (H.intoQbar (φ (M moment x.val y.val))) = _
    rw [embed]
    exact momentRead x y
  have probeRead (i : Fin (a+1)) (x y : Dom tag) :
      H.complexEmbedding (M' (probe i) x.val y.val) =
        (tensor (gridProbeParameters tie i) (coord x).2.2 (coord y).2.2 : ℂ) := by
    change qbarComplexEmbedding (H.intoQbar (M' (probe i) x.val y.val)) = _
    rw [readNew,rationalGridProbeTarget_read]
    apply congrArg Complex.ofReal
    exact tiedIsingTensor_of_signedCoordinates σ p _ readCoordinates group
      (Fin.lastCases (fun _ => 1 / 2) (fun g h => if h = g then 1 / 3 else 1 / 2) i) _ _
  have positiveEigen (i : Fin (a+1)) (h : Cube e) : 0 < eigenvalue (gridProbeParameters tie i) h := by
    refine Fin.lastCases ?_ (fun g => ?_) i
    · rw [gridProbeParameters_last]
      exact eigenvalue_positive_of_strictParameters _ (by intro; norm_num) (by intro; norm_num) h
    · rw [gridProbeParameters_castSucc]
      exact eigenvalue_positiveTieProbe_positive tie g h
  have test (i : Fin (a+1)) := D.equalEigenvalues_of_paidGridProbe reduced zeroFree notHard H lifted fieldLift
    M' (fun l x => φ (U l x)) B' T (keep base) (keep moment) tag origin basePlaced momentPlaced
    available coord positive twins coef h L LPositive amplitude momentLifted (gridProbeParameters tie i)
    (positiveEigen i) (probe i) (probePlaced i) (probeRead i)
  let active : Finset A := Finset.univ.filter (fun j => coef j ≠ 0)
  have weights (i : A) (hi : i ∈ active) (j : A) (hj : j ∈ active) (g : Fin a) :
      tieWeight tie g (h i) = tieWeight tie g (h j) := by
    have known (k) := test k i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    apply tieWeight_eq_of_positiveTieProbe_pair tie g
    · simpa only [gridProbeParameters_last] using known (Fin.last a)
    · simpa only [gridProbeParameters_castSucc] using known g.castSucc
  let scale : ℂ := (width : ℂ)^2 * (L : ℂ)
  have scaleLive : scale ≠ 0 := mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr positive.ne'))
    (Complex.ofReal_ne_zero.mpr LPositive.ne')
  let S : Matrix (Cube e) (Cube e) ℂ := fun s t => scale * ∑ j ∈ active,
    (character (h j) s : ℂ) * (character (h j) t : ℂ)
  have pull (s t : Cube e) : S s t = ∏ j, if s j = t j then sa (tie j) else sb (tie j) :=
    (tiedSandwich s t).trans (read_tiedGridTable_of_signedCoordinates σ p _ readCoordinates group sa sb s t)
  obtain ⟨bits,uniform⟩ := exists_uniformCharacter_of_tiedGridMixture tie active h scale scaleLive S
    (fun _ _ => rfl) sa sb pull weights
  refine ⟨bits,fun j s => ?_⟩
  by_cases zero : coef j = 0
  · rw [law,zero,zero_mul,zero_mul]
  · rw [law,uniform j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,zero⟩)]

end SymPlGH.TwoSorted.TwinPhaseCompletionData
