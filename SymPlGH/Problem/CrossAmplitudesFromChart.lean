module

public import SymPlGH.Problem.CrossCharacterFiniteQuery
public import SymPlGH.Problem.PrimeAmplitudePublicFiniteQuery

/-!
# Paying for chart amplitudes over the original block

The exact rational-prime character of the supplied free coordinates
gives a positive binary seed on the original support. The two typed
pendant queries then read any Laurent amplitudes in the fixed field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.GHStatement
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.HomogeneousSourceOrientation
open PlanarHom.FiniteLanguageAliases
open SymPlGH.Core
open SymPlGH.Reduction.Exact

variable {l r k₁ k₂ d : ℕ} {J : Type} [Fintype J]

/-- Append an exposed left/right pair in the order of its shore policies. -/
abbrev appendChartAmplitudes {K : Type} [Field K] {u : ℕ}
    (U : Fin u → Fin (l + r) → K)
    (eL : Fin l ≃ Fin k₁ × PlanarHom.Boolean.Cube d)
    (eR : Fin r ≃ Fin k₂ × PlanarHom.Boolean.Cube d)
    (α : Fin k₁ → J → Multiplicative ℤ) (δ : Fin k₂ → J → Multiplicative ℤ)
    (zL zR : J → Kˣ) : Fin (u + 1 + 1) → Fin (l + r) → K :=
  appendShoreTables U
    (leftShoreTable (fun x => laurentValue zL (α (eL x).1)))
    (rightShoreTable (fun y => laurentValue zR (δ (eR y).1)))

/-- The amplitude pair is effectively adjoined to the ordinary typed
block and any named unary companions. -/
def chartAmplitudesAppendStructuredFiniteQuery
    (P : Presentation l r) [Nonempty (Fin l)] [Nonempty (Fin r)]
    (hzero : ∀ x y, P.block x y ≠ 0) (data : CrossGeneratorData P J)
    (eL : Fin l ≃ Fin k₁ × PlanarHom.Boolean.Cube d)
    (eR : Fin r ≃ Fin k₂ × PlanarHom.Boolean.Cube d)
    (α : Fin k₁ → J → Multiplicative ℤ) (δ : Fin k₂ → J → Multiplicative ℤ)
    (β : Fin d → J → Multiplicative ℤ)
    (chart : ∀ x y, data.exponent (crossEntryGroup P hzero x y) =
      α (eL x).1 * δ (eR y).1 *
      ∏ i : Fin d, if (eL x).2 i = (eR y).2 i then 1 else β i)
    {u : ℕ} (U : Fin u → Fin (l + r) → P.field.K) (T : Fin u → Fin 2 → Prop)
    (zL zR : J → P.field.Kˣ) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph sidePolicies (AppendShorePolicies T)))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph sidePolicies T))
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph sidePolicies (AppendShorePolicies T) g} =>
        totalEvaluation (fun _ : Fin 1 => P.symmetricBlockPresentation.interaction.table)
          (extendedUnaries (appendChartAmplitudes U eL eR α δ zL zR) (crossDomains l r))
          (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph sidePolicies T g} =>
        totalEvaluation (fun _ : Fin 1 => P.symmetricBlockPresentation.interaction.table)
          (extendedUnaries U (crossDomains l r)) (fun _ => 1) g.val) := by
  letI : CharZero P.field.K := P.field.charZero
  let Q := P.symmetricBlockPresentation
  let prime := finitePrimeCharacterInField (F := P.field.K) J
  let χ : ghBinaryValueGroup Q →* P.field.Kˣ := prime.comp data.exponent
  let S : Matrix (Fin (l + r)) (Fin (l + r)) P.field.K :=
    (groupMappedInteraction Q χ).table
  let M := appendOne
    (fun _ : Fin 1 => (P.symmetricBlockPresentation.interaction.table :
      Matrix (Fin (l + r)) (Fin (l + r)) P.field.K)) S
  let N (x : Fin l) (y : Fin r) := (χ (crossEntryGroup P hzero x y)).val
  have hM : M (Fin.last 1) = symmetricBlock N :=
    (appendOne_aux _ S).trans (groupMappedInteraction_crossTable P hzero χ)
  let p := (Units.coeHom P.field.K).comp prime
  have hN (x : Fin l) (y : Fin r) : N x y = p (α (eL x).1) * p (δ (eR y).1) *
      ∏ i : Fin d, if (eL x).2 i = (eR y).2 i then 1 else p (β i) := by
    change p (data.exponent (crossEntryGroup P hzero x y)) = _
    simp only [chart, map_mul, map_prod, apply_ite, map_one]
  let paid z := typedPrimeIsingPendants_productMaps P.field.complexEmbedding M (Fin.last 1)
    N hM eL eR α δ β hN z
  exact crossShorePairStructuredFiniteQuery P U T S
    (fun x y => (groupMappedInteraction_zero_iff Q χ x y).mpr)
    (groupMappedInteraction_hasProductMaps Q χ) _ _
    (paid zL).1 (paid zL).2.1 (paid zR).2.2.1 (paid zR).2.2.2

end SymPlGH.TwoSorted
