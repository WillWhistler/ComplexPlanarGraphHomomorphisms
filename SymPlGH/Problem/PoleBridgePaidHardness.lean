module

public import SymPlGH.Problem.PoleBridgePaid
public import SymPlGH.Problem.PoleBridgePublicHardness
public import SymPlGH.Problem.NormalizedGramWeightedClasses

/-!
# Hardness from a nonconstant paid unary on a flat block

The pole bridge is inserted on the row shore. Both weighted
classification queries use the same positive support, with the
original unary recovered in the fixed field. A regular positive
power is chosen once for the fixed language.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.GHStatement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains PlanarHom.FiniteLanguageAliases
open scoped Matrix ComplexConjugate

variable {K : Type} [Field K] [Algebra ℚ K]
variable {q count dimension b u dt hostColours : ℕ}

omit [Algebra ℚ K] in
private theorem positive_on_support
    (embed : K →+* ℂ) (v : Fin q → K)
    (row : Set (Fin q)) (e : Fin count ≃ {i : Fin q // i ∈ row ∧ v i ≠ 0})
    (w : Fin count → ℝ) (weight : ∀ i, embed (v (e i).val) = (w i : ℂ))
    (nonnegative : ∀ i, 0 ≤ w i) (i : Fin count) : 0 < w i := by
  apply lt_of_le_of_ne (nonnegative i)
  intro zero
  apply (e i).property.2
  apply embed.injective
  change embed (v (e i).val) = embed 0
  rw [weight, ← zero, Complex.ofReal_zero, map_zero]

/-- Two distinct positive values of a paid unary force public
hardness when the unary level projectors preserve the column range
of the flat interaction on its support. -/
theorem publicHard_of_flatPoleBridge_levels
    (P : SymPlGH.GHStatement.Presentation hostColours)
    (basis : Module.Basis (Fin dimension) ℚ K) (embed : K →ₐ[ℚ] ℂ)
    (M : Fin b → Matrix (Fin q) (Fin q) K) (U : Fin u → Fin q → K)
    (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (original : Fin b) (mark : Fin u) (rowTag colTag : Fin dt)
    (placed : B original rowTag colTag) (markPlaced : T mark rowTag)
    [DecidablePred (· ∈ D rowTag)] [DecidablePred (· ∈ D colTag)] [Nonempty (D colTag)]
    (flat : ∀ (i : D rowTag) (j : D colTag), ‖embed (M original i.val j.val)‖ = 1)
    (e : Fin count ≃ {i : Fin q // i ∈ D rowTag ∧ U mark i ≠ 0})
    (w : Fin count → ℝ) (weight : ∀ i, embed (U mark (e i).val) = (w i : ℂ))
    (nonnegative : ∀ i, 0 ≤ w i)
    (available : DomainProductQuery basis M U (fun _ => 1) D B T
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding (SymPlGH.GHStatement.value P))
    (preserves :
      let A : Matrix (Fin count) (D colTag) ℂ := fun i j =>
        embed (M original (e i).val j.val)
      ∀ level (z : Fin count → ℂ), z ∈ LinearMap.range A.mulVecLin →
        levelProjector w level *ᵥ z ∈ LinearMap.range A.mulVecLin)
    (distinct : ∃ i j, w i ≠ w j) : IsTuringHard P := by
  let A : Matrix (Fin count) (D colTag) ℂ := fun i j =>
    embed (M original (e i).val j.val)
  have positive := positive_on_support embed.toRingHom (U mark) (D rowTag)
    e w weight nonnegative
  obtain ⟨k, kpos, regular⟩ := exists_isRegularPolePower A w positive
  let V : Matrix (Fin q) (Fin q) K := fun i j => (M original i j)⁻¹
  let H := poleBridgeFieldValue (M original) V (U mark) (D rowTag) (D colTag) k
  let added := appendOne M H
  let policies := appendOne B (fun x y => x = rowTag ∧ y = rowTag)
  let fresh := Fin.last b
  let Hsupport : Matrix (Fin count) (Fin count) K := fun i j => H (e i).val (e j).val
  have placedBridge : policies fresh rowTag rowTag := by
    simp only [policies, fresh, appendOne_aux, and_self]
  have sameTable : added fresh = H := appendOne_aux M H
  have bridgeQuery := poleBridgeAppendStructuredFiniteQuery basis M U D B T
    original mark rowTag colTag placed markPlaced k available
  have unitQuery := domainSupportedUnitWeightStructuredFiniteQuery basis added U D policies T
    fresh mark rowTag placedBridge markPlaced e
  have weightedQuery := domainSupportedWeightStructuredFiniteQuery basis added U D policies T
    fresh mark rowTag placedBridge markPlaced e
  rw [sameTable] at unitQuery weightedQuery
  have entries (i j : Fin count) :
      embed (Hsupport i j) = (poleBridgeKernel A w k i j : ℂ) := by
    apply embed_poleBridgeFieldValue_eq (M original) V (U mark) (D rowTag) (D colTag)
      embed.toRingHom kpos e w weight _ i j
    intro a c
    change embed ((M original a.val c.val)⁻¹) = conj (embed (M original a.val c.val))
    rw [map_inv₀]
    simpa only [Complex.star_def] using Complex.inv_eq_conj (flat a c)
  exact publicHard_of_paid_poleBridge_at_regular_power P basis embed A w k Hsupport
    (fun i => U mark (e i).val) entries weight (bridgeQuery.comp unitQuery)
    (bridgeQuery.comp weightedQuery)
    (fun i j => flat ⟨(e i).val, (e i).property.1⟩ j) positive regular preserves distinct

/-- A paid nonnegative unary constant on proportional rows is uniform
on its positive support under public nonhardness. -/
theorem positiveSupportWeight_eq_of_flatProportionalRows
    (P : SymPlGH.GHStatement.Presentation hostColours)
    (basis : Module.Basis (Fin dimension) ℚ K) (embed : K →ₐ[ℚ] ℂ)
    (M : Fin b → Matrix (Fin q) (Fin q) K) (U : Fin u → Fin q → K)
    (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (original : Fin b) (mark : Fin u) (rowTag colTag : Fin dt)
    (placed : B original rowTag colTag) (markPlaced : T mark rowTag)
    [DecidablePred (· ∈ D rowTag)] [DecidablePred (· ∈ D colTag)] [Nonempty (D colTag)]
    (flat : ∀ (i : D rowTag) (j : D colTag), ‖embed (M original i.val j.val)‖ = 1)
    (e : Fin count ≃ {i : Fin q // i ∈ D rowTag ∧ U mark i ≠ 0})
    (w : Fin count → ℝ) (weight : ∀ i, embed (U mark (e i).val) = (w i : ℂ))
    (nonnegative : ∀ i, 0 ≤ w i)
    (neutral : ∀ i j : Fin count, (∃ c : ℂ, c ≠ 0 ∧ ∀ a : D colTag,
      embed (M original (e i).val a.val) = c * embed (M original (e j).val a.val)) → w i = w j)
    (available : DomainProductQuery basis M U (fun _ => 1) D B T
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding (SymPlGH.GHStatement.value P))
    (notHard : ¬ IsTuringHard P) : ∀ i j, w i = w j := by
  let A : Matrix (Fin count) (D colTag) ℂ := fun i j =>
    embed (M original (e i).val j.val)
  have flatSupport (i : Fin count) (j : D colTag) : ‖A i j‖ = 1 :=
    flat ⟨(e i).val, (e i).property.1⟩ j
  obtain ⟨unitClass, weightClass⟩ :=
    normalizedSquaredGram_weightClasses_of_public_notHard P basis embed M U D B T
      original mark rowTag colTag placed markPlaced flat e w weight nonnegative available notHard
  intro i j
  by_contra neq
  apply notHard
  apply publicHard_of_flatPoleBridge_levels P basis embed M U D B T original mark
    rowTag colTag placed markPlaced flat e w weight nonnegative available
  · change ∀ level (z : Fin count → ℂ), z ∈ LinearMap.range A.mulVecLin →
      levelProjector w level *ᵥ z ∈ LinearMap.range A.mulVecLin
    intro level z hz
    exact flatGram_levelProjector_mulVec_mem_range A flatSupport w neutral unitClass weightClass level hz
  · exact ⟨i, j, neq⟩

end SymPlGH.TwoSorted
