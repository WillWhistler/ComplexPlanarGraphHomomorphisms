module

public import SymPlGH.Problem.Actual.ActualGridTiedForms
public import SymPlGH.Problem.Paid.PaidUniformPositiveGridMoments

/-!
# Uniform characters for the actual paid grid mixture

Nonhardness forces a common positive tensor chart. The tied
parameter space pays all rational tests from the actual grid
palette. The active Walsh support then has one character.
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
/-- The strict actual probe and the active moment mixture give the
uniform moment law in the original chart. The exact paid graph
language supplies the tied parameters and the rational tests. -/
theorem exists_uniformGridMoments_of_actualGridMixture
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
    {A : Type} [Fintype A] [Nonempty A] {width e gridCount : ℕ} (coord : Dom tag ≃ A × (Fin width × Cube e))
    (positive : 0 < width)
    (twins : ∀ x y : Dom tag, D.NativeTwins tag x y → (coord x).1 = (coord y).1)
    (ω : Dom tag → ℂ) (n : ℕ) (coef : A → ℂ) (h : A → Cube e) (L : ℝ) (LPositive : 0 < L)
    (amplitude : ∀ a, coef a ≠ 0 → ‖coef a‖ ^ 2 = L)
    (momentRead : ∀ x y : Dom tag, E.complexEmbedding (M moment x.val y.val) =
      if (coord x).1 = (coord y).1 then ((‖coef (coord x).1‖ ^ 2 : ℝ) : ℂ) *
        (character (h (coord x).1) (coord x).2.2 : ℂ) * (character (h (coord x).1) (coord y).2.2 : ℂ) else 0)
    (law : ∀ a s, gridComponentMoment coord ω n a s = coef a * (character (h a) s : ℂ))
    (Y : Fin gridCount → Matrix (Cube e) (Cube e) E.K) (labels : Fin gridCount → Fin b)
    (gridPlaced : ∀ i, B (labels i) tag tag)
    (gridRead : ∀ i (x y : Dom tag), M (labels i) x.val y.val =
      Y i (coord x).2.2 (coord y).2.2)
    (Pr S : Matrix (Cube e) (Cube e) E.K)
    (actualPr : PlanarBinaryGraphValue (Set.range Y) Pr) (actualS : PlanarBinaryGraphValue (Set.range Y) S)
    (ρ : Fin e → ℝ) (strict : ∀ j, 0 < ρ j ∧ ρ j < 1)
    (prScale : ℝ) (prScalePositive : 0 < prScale)
    (probeRead : ∀ s t, E.complexEmbedding (Pr s t) = (prScale * tensor ρ s t : ℝ))
    (gridMomentRead : ∀ s t, E.complexEmbedding (S s t) =
      (realGridCharacterMixture (Finset.univ.filter (fun a => coef a ≠ 0))
        (fun _ => (width : ℝ)^2 * L) h s t : ℂ)) :
    ∃ bits : Cube e, ∀ a s, gridComponentMoment coord ω n a s = coef a * (character bits s : ℂ) := by
  by_cases dimension : e = 0
  · subst e
    exact ⟨fun _ => false,fun a s => by rw [law,Subsingleton.elim (h a) (fun _ => false)]⟩
  let active : Finset A := Finset.univ.filter (fun a => coef a ≠ 0)
  by_cases live : active.Nonempty
  swap
  · refine ⟨fun _ => false,fun a s => ?_⟩
    have zero : coef a = 0 := by
      by_contra nonzero
      exact live ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,nonzero⟩⟩
    rw [law,zero,zero_mul,zero_mul]
  let mass (_ : A) : ℝ := (width : ℝ)^2 * L
  have massPositive (a : A) (_ : a ∈ active) : 0 < mass a := by
    have hc : 0 < (width : ℝ) := Nat.cast_pos.mpr positive
    exact mul_pos (pow_pos hc _) LPositive
  obtain ⟨count,group,r,sa,sb,shape,readS,probes⟩ := exists_actualGridTiedForms_of_notHard
    D.originalPresentation.symmetricBlockPresentation notHard E M U Dom B T labels tag gridPlaced
    (fun x => (coord x).2.2) (Fintype.card A * width) (Nat.mul_pos Fintype.card_pos positive)
    (gridSiteFibre_card coord) Y gridRead paid Pr S actualPr actualS ρ strict prScale prScalePositive
    probeRead active live mass massPositive h gridMomentRead ⟨0,Nat.pos_of_ne_zero dimension⟩
  let PrC : Matrix (Cube e) (Cube e) ℂ := fun x y => (tensor ρ x y : ℂ)
  have tiedPr (s t : Cube e) : PrC s t =
      ∏ j, if s j = t j then (1 : ℂ) else (r (group j) : ℂ) := by
    simp only [PrC,shape,tensor,Complex.ofReal_prod,PlanarHom.Boolean.W]
    apply Finset.prod_congr rfl
    intro j _
    by_cases equal : s j = t j <;> simp [equal]
  have mixture (s t : Cube e) : (width : ℂ)^2 * (L : ℂ) * (∑ a ∈ active,
      (character (h a) s : ℂ) * (character (h a) t : ℂ)) =
        ∏ j, if s j = t j then sa (group j) else sb (group j) := by
    calc
      _ = (realGridCharacterMixture active mass h s t : ℂ) := by
        simp only [realGridCharacterMixture, mass,Complex.ofReal_sum,Complex.ofReal_mul,
          Complex.ofReal_pow,Complex.ofReal_natCast,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = E.complexEmbedding (S s t) := (gridMomentRead s t).symm
      _ = _ := readS s t
  have probeClosure (i : Fin (count+1)) :
      (fun p : Cube e × Cube e => (tensor (gridProbeParameters group i) p.1 p.2 : ℂ)) ∈
        polynomialClosure (embeddedGridActualCoordinates E Y) := by
    have parameterPos (j : Fin e) : 0 < gridProbeParameters group i j := by
      refine Fin.lastCases ?_ (fun g => ?_) i
      · norm_num [gridProbeParameters_last]
      · by_cases equal : group j = g <;> norm_num [gridProbeParameters_castSucc,positiveTieProbe,equal]
    exact probes _ parameterPos (fun j k equal => by simp only [gridProbeParameters,Function.comp_apply,equal])
  exact D.exists_uniformGridMoments_of_tiedGridFrame reduced zeroFree notHard E lift fieldRead
    M U B T base moment tag originalRead baseTag placed paid coord positive twins ω n coef h L LPositive
    amplitude momentRead law PrC ρ strict 1 zero_lt_one (fun s t => by simp [PrC])
    (Equiv.refl _) group (fun _ => 1) (fun g => (r g : ℂ)) sa sb tiedPr mixture
    Y labels gridPlaced gridRead probeClosure

end SymPlGH.TwoSorted.TwinPhaseCompletionData
