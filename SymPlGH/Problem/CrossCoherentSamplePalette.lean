module

public import SymPlGH.Problem.NormalizedCrossFiniteLanguage
public import SymPlGH.Problem.CrossGridCopyFiniteQuery
public import SymPlGH.Problem.Source.SourceDomainMixedProductBatch
public import SymPlGH.Problem.Source.SourceDomainWordExpansionBatch

/-!
# Paid cross and copy labels at a coherent sample

The normalized roster pays for both the torsion phase and the
substituted Ising kernel. Their parallel product pays the sampled
cross interaction. Its unit-magnitude support gives the copy label
with the same torsion phase on a matching pair.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.GHStatement
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLanguageAliases
open PlanarHom.TypedBipartiteContext
open PlanarHom.HomogeneousSourceOrientation
open scoped Classical

variable {l r k₁ k₂ d : ℕ} {J : Type} [Fintype J]
variable (P : Presentation l r) (hzero : ∀ x y, P.block x y ≠ 0)
variable (data : CrossGeneratorData P J)
variable (eL : Fin l ≃ Fin k₁ × PlanarHom.Boolean.Cube d)
variable (eR : Fin r ≃ Fin k₂ × PlanarHom.Boolean.Cube d)
variable (β : Fin d → J → Multiplicative ℤ) (z : J → P.field.Kˣ)

def CrossCoherentSamplePalette.withCross : Fin 3 → Matrix (Fin (l + r)) (Fin (l + r)) P.field.K :=
  appendOne (normalizedCrossTables P hzero data eL eR β 1 (fun _ => z))
    (phaseIsingCrossInteraction eL eR β z (crossGeneratorPhase P hzero data))
open CrossCoherentSamplePalette

/-- The two normalized labels followed by their product and its copy mask. -/
def normalizedCrossAndCopyTables : Fin 4 → Matrix (Fin (l + r)) (Fin (l + r)) P.field.K :=
  appendOne (withCross P hzero data eL eR β z)
    (crossGridCopyInteraction eL eR (crossGeneratorPhase P hzero data))

/-- Entry `2` of the normalized tables is the phase Ising cross interaction with parameters `β`,
    `z` and the cross generator phase. -/
theorem normalizedCrossAndCopyTables_cross :
    normalizedCrossAndCopyTables P hzero data eL eR β z 2 =
      phaseIsingCrossInteraction eL eR β z (crossGeneratorPhase P hzero data) := by
  unfold normalizedCrossAndCopyTables withCross
  change appendOne _ _ (Fin.castAdd 1 (Fin.last 2)) = _
  rw [appendOne_old, appendOne_aux]

/-- Entry `3` of the normalized tables is the cross-grid copy interaction with the cross generator
    phase. -/
theorem normalizedCrossAndCopyTables_copy :
    normalizedCrossAndCopyTables P hzero data eL eR β z 3 =
      crossGridCopyInteraction eL eR (crossGeneratorPhase P hzero data) :=
  appendOne_aux _ _

theorem symmetricBlock_pointwise_product {K : Type} [Semiring K]
    (Φ V : Fin l → Fin r → K) :
    (fun i j => symmetricBlock Φ i j * symmetricBlock V i j) =
      symmetricBlock (fun x y => Φ x y * V x y) := by
  funext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;> simp [symmetricBlock]

/-- Both cross directions and both copy directions are paid, over
the same exact field as the normalized generator language. -/
def normalizedCrossAndCopyToPublicFiniteQuery [Nonempty (Fin l)] [Nonempty (Fin r)]
    (α : Fin k₁ → J → Multiplicative ℤ) (δ : Fin k₂ → J → Multiplicative ℤ)
    (chart : ∀ x y, data.exponent (crossEntryGroup P hzero x y) =
      α (eL x).1 * δ (eR y).1 * ∏ i, if (eL x).2 i = (eR y).2 i then 1 else β i)
    (embed : P.field.K →+* ℂ) (phase : ∀ x y, ‖embed (crossGeneratorPhase P hzero data x y)‖ = 1)
    (strict : ∀ i, ‖embed (laurentValue z (β i))‖ < 1) :
    DomainProductQuery P.field.planarHomBasis (normalizedCrossAndCopyTables P hzero data eL eR β z)
      (normalizedCrossUnaries P eL eR α δ 1 (fun _ => z)) (fun _ => 1) (crossDomains l r)
      (CrossBinaryPolicies 4) (ChartAmplitudePolicies emptyPolicies 2)
      SymPlGH.GHStatement.publicInputBits.toFinEncoding (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (value P.symmetricBlockPresentation) := by
  let M := normalizedCrossTables P hzero data eL eR β 1 (fun _ => z)
  let U := normalizedCrossUnaries P eL eR α δ 1 (fun _ => z)
  let D := crossDomains l r
  let T := ChartAmplitudePolicies emptyPolicies 2
  let Φ := crossGeneratorPhase P hzero data
  let θ := withCross P hzero data eL eR β z
  let words : Fin 3 → List (Fin 2) := appendOne (fun i => [i]) [0, 1]
  have paid := normalizedCrossToPublicFiniteQuery P hzero data eL eR α δ β chart 1 (fun _ => z)
  have substitute := domainBinaryWordExpansionStructuredFiniteQuery P.field.planarHomBasis
    words M U (fun _ => 1) D (CrossBinaryPolicies 3) (CrossBinaryPolicies 2) T (fun _ _ _ h _ _ => h)
  have phaseName : M 0 = symmetricBlock Φ :=
    crossKernelFamily_old (fun _ : Fin 1 => symmetricBlock Φ) eL eR β 1 (fun _ => z) 0
  have kernelName : M 1 = symmetricBlock (crossIsingKernel eL eR β z) :=
    crossKernelFamily_aux (fun _ : Fin 1 => symmetricBlock Φ) eL eR β 1 (fun _ => z) 0
  have allWords : wordMatrices words M = θ := by
    funext i
    refine Fin.addCases (m := 2) (n := 1) (fun j => ?_) (fun j => ?_) i
    · unfold wordMatrices θ withCross
      rw [show words (Fin.castAdd 1 j) = [j] from appendOne_old _ _ _, appendOne_old]
      funext x y
      simp [M]
    · have jlast : Fin.natAdd 2 j = Fin.last 2 := Fin.ext (by simp [Fin.eq_zero j])
      rw [jlast]
      unfold wordMatrices
      rw [show words (Fin.last 2) = [0, 1] from appendOne_aux _ _]
      change (fun i j => ([M 0 i j, M 1 i j]).prod) =
        appendOne M (phaseIsingCrossInteraction eL eR β z Φ) (Fin.last 2)
      rw [appendOne_aux, phaseName, kernelName]
      simp only [List.prod_cons, List.prod_nil, mul_one]
      exact symmetricBlock_pointwise_product Φ _
  rw [allWords] at substitute
  have chooseCross : θ 2 = phaseIsingCrossInteraction eL eR β z Φ := appendOne_aux _ _
  have copy := crossGridCopyAppendStructuredFiniteQuery eL eR β z Φ embed phase strict
    P.field.planarHomBasis θ U D (CrossBinaryPolicies 3) T 2 chooseCross
  have policies : appendOne (CrossBinaryPolicies 3) (CrossBinaryPolicies 3 2) = CrossBinaryPolicies 4 := by
    funext label
    fin_cases label <;> rfl
  rw [policies] at copy
  exact paid.comp (substitute.comp copy)

end SymPlGH.TwoSorted
