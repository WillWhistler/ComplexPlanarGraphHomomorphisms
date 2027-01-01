module

public import SymPlGH.Problem.Source.SourceTypedNormalizedGram
public import SymPlGH.Problem.RealizedWeightedPublicClass

/-!
# The two weighted classifications of the flat support Gram

The unit and unary-weight languages have the same rectangular row
support. The paid normalized Gram supplies their interaction, and
the fixed unary and its support indicator supply their vertex
weights. Both languages therefore reach the same public oracle.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.GHStatement
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLanguageAliases
open PlanarHom.Structures

variable {K : Type} [Field K] [Algebra ℚ K]
variable {q count dimension b u dt hostColours : ℕ}

/-- For a paid flat interaction and a paid nonnegative unary on
its row domain, both normalized Gram classifications hold under
public nonhardness. The source indices enumerate exactly the
support of that unary within the allowed row colours. -/
theorem normalizedSquaredGram_weightClasses_of_public_notHard
    (P : SymPlGH.GHStatement.Presentation hostColours)
    (basis : Module.Basis (Fin dimension) ℚ K) (embed : K →ₐ[ℚ] ℂ)
    (M : Fin b → Matrix (Fin q) (Fin q) K) (U : Fin u → Fin q → K)
    (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (original : Fin b) (mark : Fin u) (rowTag colTag : Fin dt)
    (placed : B original rowTag colTag) (markPlaced : T mark rowTag)
    [DecidablePred (· ∈ D colTag)]
    (flat : ∀ (i : D rowTag) (j : D colTag),
      ‖embed (M original i.val j.val)‖ = 1)
    (e : Fin count ≃ {i : Fin q // i ∈ D rowTag ∧ U mark i ≠ 0})
    (w : Fin count → ℝ) (weight : ∀ i, embed (U mark (e i).val) = (w i : ℂ))
    (nonnegative : ∀ i, 0 ≤ w i)
    (available : DomainProductQuery basis M U (fun _ => 1) D B T
      publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding (value P))
    (notHard : ¬ IsTuringHard P) :
    let A : Matrix (Fin count) (D colTag) ℂ := fun i j =>
      embed (M original (e i).val j.val)
    PositiveVertexWeightClass (normalizedSquaredRowGram A) (fun _ => 1)
      (normalizedSquaredRowGram_symmetric A) ∧
      PositiveVertexWeightClass (normalizedSquaredRowGram A) w
        (normalizedSquaredRowGram_symmetric A) := by
  let A : Matrix (Fin count) (D colTag) ℂ := fun i j =>
    embed (M original (e i).val j.val)
  let H := normalizedSquaredRowGram A
  let G := normalizedSquaredRowGramK (M original) (D colTag)
  let added := appendOne M G
  let policies := appendOne B (fun x y => x = rowTag ∧ y = rowTag)
  let fresh := Fin.last b
  let Gsupport : Matrix (Fin count) (Fin count) K := fun i j => G (e i).val (e j).val
  have hplaced : policies fresh rowTag rowTag := by simp [policies, fresh, appendOne_aux]
  have sameMatrix : added fresh = G := appendOne_aux M G
  have gramPayment := normalizedSquaredGramStructuredFiniteQuery basis M U D B T
    original rowTag colTag placed available
  have unitQuery := domainSupportedUnitWeightStructuredFiniteQuery basis added U D policies T
    fresh mark rowTag hplaced markPlaced e
  have weightedQuery := domainSupportedWeightStructuredFiniteQuery basis added U D policies T
    fresh mark rowTag hplaced markPlaced e
  rw [sameMatrix] at unitQuery weightedQuery
  have entry (i j : Fin count) : embed (Gsupport i j) = (H i j : ℂ) :=
    embed_normalizedSquaredRowGramK_eq (M original) (D colTag) embed.toRingHom
      (fun i : Fin count => (e i).val)
      (fun i j => flat ⟨(e i).val, (e i).property.1⟩ j) i j
  have positive (i : Fin count) : 0 < w i := by
    apply lt_of_le_of_ne (nonnegative i)
    intro zero
    apply (e i).property.2
    apply embed.injective
    change embed (U mark (e i).val) = embed 0
    rw [weight, ← zero, Complex.ofReal_zero, map_zero]
  refine ⟨?_, ?_⟩
  · exact positiveVertexWeightClass_of_realizedPublicFiniteQuery
      P basis embed Gsupport (fun _ => 1) H (fun _ => 1) entry (fun _ => by simp)
      (normalizedSquaredRowGram_symmetric A) (normalizedSquaredRowGram_nonnegative A)
      (fun _ => zero_lt_one) (gramPayment.comp unitQuery) notHard
  · exact positiveVertexWeightClass_of_realizedPublicFiniteQuery
      P basis embed Gsupport (fun i => U mark (e i).val) H w entry weight
      (normalizedSquaredRowGram_symmetric A) (normalizedSquaredRowGram_nonnegative A)
      positive (gramPayment.comp weightedQuery) notHard

end SymPlGH.TwoSorted
