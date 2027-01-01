module

public import SymPlGH.Problem.PrimeIsingTypedSideTables
public import SymPlGH.Problem.PrimePurifiedPhase
public import SymPlGH.Problem.CaiChen.CaiChenGeneratorDecomposition
public import SymPlGH.Problem.CrossGeneratorPhase
public import SymPlGH.Problem.Source.SourceDomainBinaryProductBatch
public import SymPlGH.Problem.TwoSorted.TwoSortedTypedPublicFiniteQuery

/-!
# Laurent side amplitudes from the original block oracle

The appended binary label carries the positive prime shadow of the
original block. Positive parallel edges eliminate that label after
two typed pendant reductions eliminate the side amplitudes. The
endpoint policies distinguish the shores even when the two shores
have the same size. The queries allow arbitrary degrees.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.GHStatement
open SymPlGH.TypedPendant
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.HomogeneousSourceOrientation
open PlanarHom.TypedBipartiteContext
open PlanarHom.FiniteLanguageAliases
open PlanarHom.ProductCompatibility
open SymPlGH.Problem SymPlGH.Core
open SymPlGH.Reduction.Exact

/-- Keep the old unary policies, then allow the two new labels
only on their corresponding shores. -/
abbrev AppendShorePolicies {u : ℕ} (T : Fin u → Fin 2 → Prop) :
    Fin (u + 1 + 1) → Fin 2 → Prop :=
  appendOne (appendOne T (· = 0)) (· = 1)

/-- Keep the full roster and append the two shore tables in policy order. -/
abbrev appendShoreTables {C K : Type} {u : ℕ} (U : Fin u → C → K) (A B : C → K) :
    Fin (u + 1 + 1) → C → K :=
  appendOne (appendOne U A) B

abbrev binaryTables {l r : ℕ} (P : Presentation l r) :
    Fin 1 → Matrix (Fin (l + r)) (Fin (l + r)) P.field.K :=
  fun _ => P.symmetricBlockPresentation.interaction.table

abbrev ShadowPolicies : Fin (1 + 1) → Fin 2 → Fin 2 → Prop :=
  appendOne sidePolicies crossPolicy

abbrev shadowTables {l r : ℕ} (P : Presentation l r)
    (S : Matrix (Fin (l + r)) (Fin (l + r)) P.field.K) :
    Fin (1 + 1) → Matrix (Fin (l + r)) (Fin (l + r)) P.field.K :=
  appendOne (binaryTables P) S

/-- Append both shore tables while retaining their existing companions.
The selected binary auxiliary is only used in the intermediate
typed queries. -/
def crossShorePairStructuredFiniteQuery {l r u : ℕ} (P : Presentation l r)
    (U : Fin u → Fin (l + r) → P.field.K) (T : Fin u → Fin 2 → Prop)
    (S : Matrix (Fin (l + r)) (Fin (l + r)) P.field.K)
    (hSz : ∀ x y, binaryTables P 0 x y = 0 → S x y = 0)
    (hSp : HasProductMaps (fun p : Fin (l + r) × Fin (l + r) =>
      binaryTables P 0 p.1 p.2) (fun p => S p.1 p.2))
    (A B : Fin (l + r) → P.field.K)
    (hAz : ∀ c, unaryTable (shadowTables P S) (crossDomains l r) (Fin.last 1) 1 c = 0 → A c = 0)
    (hAp : HasProductMaps (unaryTable (shadowTables P S) (crossDomains l r) (Fin.last 1) 1) A)
    (hBz : ∀ c, unaryTable (shadowTables P S) (crossDomains l r) (Fin.last 1) 0 c = 0 → B c = 0)
    (hBp : HasProductMaps (unaryTable (shadowTables P S) (crossDomains l r) (Fin.last 1) 0) B) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph sidePolicies (AppendShorePolicies T)))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph sidePolicies T))
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph sidePolicies (AppendShorePolicies T) g} =>
        totalEvaluation (binaryTables P) (extendedUnaries (appendShoreTables U A B)
          (crossDomains l r)) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph sidePolicies T g} =>
        totalEvaluation (binaryTables P) (extendedUnaries U (crossDomains l r))
          (fun _ => 1) g.val) := by
  let basis := P.field.planarHomBasis
  let M := shadowTables P S
  let D := crossDomains l r
  have leftPlacement : ShadowPolicies (Fin.last 1) 0 1 := by
    rw [show ShadowPolicies = appendOne sidePolicies crossPolicy from rfl, appendOne_aux]
    change (0 : Fin 2) ≠ 1
    decide
  have rightPlacement : ShadowPolicies (Fin.last 1) 1 0 := by
    rw [show ShadowPolicies = appendOne sidePolicies crossPolicy from rfl, appendOne_aux]
    change (1 : Fin 2) ≠ 0
    decide
  let left := replacementStructuredFiniteQuery basis M U D ShadowPolicies T
    (Fin.last 1) 0 1 leftPlacement A hAz hAp
  let right := replacementStructuredFiniteQuery basis M (appendOne U A) D
    ShadowPolicies (appendOne T (· = 0)) (Fin.last 1) 1 0 rightPlacement B hBz hBp
  let includeOriginal := domainBinaryRelabelStructuredFiniteQuery basis
    (Fin.castAdd 1 : Fin 1 → Fin (1 + 1)) M (appendShoreTables U A B) (fun _ => 1)
    D sidePolicies ShadowPolicies (AppendShorePolicies T)
    (fun _ _ _ h => by simpa only [ShadowPolicies, appendOne_old] using h)
  have oldTables : M ∘ (Fin.castAdd 1 : Fin 1 → Fin (1 + 1)) = binaryTables P := by
    funext i
    exact appendOne_old (binaryTables P) S i
  rw [oldTables] at includeOriginal
  let eliminateShadow := domainBinaryAppendProductStructuredFiniteQuery
    basis (binaryTables P) U (fun _ => 1) D sidePolicies T crossPolicy S 0
    (fun _ _ h => h) hSz hSp
  exact eliminateShadow.comp (left.comp (right.comp includeOriginal))

section PrimeAmplitude

variable {l r : ℕ} (P : Presentation l r)
variable (hzero : ∀ a b, P.block a b ≠ 0)
variable (pure : P.field.K → ℂ)
variable (hpure : IsPrimeGroupPurification
  (purificationPresentation P.symmetricBlockPresentation)
  (presentationComplexEmbedding (purificationPresentation P.symmetricBlockPresentation))
  (fun _ : Unit => 1) (binaryFamily P.symmetricBlockPresentation.interaction) pure)
variable {J F : Type} [Fintype J] [CommGroup F] [Finite F]
variable (split : ghBinaryValueGroup P.symmetricBlockPresentation ≃*
  (J → Multiplicative ℤ) × F)
variable (hcharacter : pure = purificationOfValueGroup
  (purificationPresentation P.symmetricBlockPresentation)
  (presentationComplexEmbedding (purificationPresentation P.symmetricBlockPresentation))
  (fun _ : Unit => 1) (binaryFamily P.symmetricBlockPresentation.interaction)
  (splitPrimeCharacter J split
    (embeddedValueGroupCharacter (purificationPresentation P.symmetricBlockPresentation)
      (presentationComplexEmbedding (purificationPresentation P.symmetricBlockPresentation))
      (fun _ : Unit => 1) (binaryFamily P.symmetricBlockPresentation.interaction))))

variable {k₁ k₂ d : ℕ}
variable (eL : Fin l ≃ Fin k₁ × PlanarHom.Boolean.Cube d)
variable (eR : Fin r ≃ Fin k₂ × PlanarHom.Boolean.Cube d)
variable (α : Fin k₁ → J → Multiplicative ℤ) (δ : Fin k₂ → J → Multiplicative ℤ)
variable (β : Fin d → J → Multiplicative ℤ)
end PrimeAmplitude

end SymPlGH.TwoSorted
