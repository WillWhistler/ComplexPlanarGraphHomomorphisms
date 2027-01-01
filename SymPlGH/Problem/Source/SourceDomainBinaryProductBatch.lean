module

public import SymPlGH.Problem.Source.SourceDomainAliasBatch
public import SymPlGH.Problem.Source.SourceBinaryProductBatch
public import PlanarHom.DomainProductInterpolationReductions
public import PlanarHom.FiniteLanguageJointReductions

/-!
# Costed binary interpolation with prescribed domains

Positive parallel copies keep the placement policy of their label.
A product-compatible auxiliary binary table can be removed while
preserving the intrinsic domains and all companion constraints.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.Complexity.MixedCode

open PlanarHom.Complexity
open PlanarHom.PrescribedDomains
open PlanarHom.ProductCompatibility
open PlanarHom.ProductInterpolationPreparationMachines
open PlanarHom.PreparedRecoveryCorrectness
open PlanarHom.GraphInterpolationQueries
open PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact

variable {K : Type} [Field K] [Algebra ℚ K]
variable {q dimension binaryTypes unaryTypes domainTypes : ℕ}

/-- Exact parallel interpolation for one selected typed binary label. -/
def domainBinaryProductStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M M' : Fin binaryTypes → Matrix (Fin q) (Fin q) K)
    (U : Fin unaryTypes → Fin q → K) (w : Fin q → K)
    (D : Fin domainTypes → Set (Fin q))
    (B : Fin binaryTypes → Fin domainTypes → Fin domainTypes → Prop)
    (T : Fin unaryTypes → Fin domainTypes → Prop) (selected : Fin binaryTypes)
    (hunchanged : ∀ l, l.val ≠ selected.val → M' l = M l)
    (hzero : ∀ i j, M selected i j = 0 → M' selected i j = 0)
    (hproducts : HasProductMaps
      (fun p : Fin q × Fin q => M selected p.1 p.2)
      (fun p : Fin q × Fin q => M' selected p.1 p.2)) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M' (extendedUnaries U D) w g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) w g.val) := by
  classical
  let A := binaryAlphabet (M selected)
  let A' := binaryAlphabet (M' selected)
  apply sourceCertifiedPipelineFiniteQuery
    encoding encoding (metadataEncoding basis A)
    (numberFieldEncoding basis) (numberFieldEncoding basis)
    (EncodedGraph B T) (EncodedGraph B T)
    (totalEvaluation M' (extendedUnaries U D) w)
    (totalEvaluation M (extendedUnaries U D) w)
    (binaryPreparation A A' selected.val) (recoverContext A)
    (fp_binaryPreparation basis A A' selected.val) (fp_recover_context basis A)
  · intro g hg query hquery
    obtain ⟨copies, _, _, rfl⟩ := mem_queries hquery
    exact hg.parallelLabel B T selected.val copies
  · intro g hg
    have hv := (hg.planarValid B T).1
    rw [totalEvaluation_valid M' (extendedUnaries U D) w g hv]
    exact binary_preparation_recovery_correct g hv selected
      M M' (extendedUnaries U D) w hunchanged hzero
      (compatible_of_hasProductMaps _ _ hproducts)

/-- Append a product-readable binary table with endpoint placements
permitted by its original label. -/
def domainBinaryAppendProductStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin binaryTypes → Matrix (Fin q) (Fin q) K)
    (U : Fin unaryTypes → Fin q → K) (w : Fin q → K)
    (D : Fin domainTypes → Set (Fin q))
    (B : Fin binaryTypes → Fin domainTypes → Fin domainTypes → Prop)
    (T : Fin unaryTypes → Fin domainTypes → Prop)
    (policy : Fin domainTypes → Fin domainTypes → Prop)
    (newTable : Matrix (Fin q) (Fin q) K) (old : Fin binaryTypes)
    (hpolicy : ∀ x y, policy x y → B old x y)
    (hzero : ∀ i j, M old i j = 0 → newTable i j = 0)
    (hproducts : HasProductMaps
      (fun p : Fin q × Fin q => M old p.1 p.2)
      (fun p : Fin q × Fin q => newTable p.1 p.2)) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph (appendOne B policy) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph (appendOne B policy) T g} =>
        totalEvaluation (appendOne M newTable) (extendedUnaries U D) w g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) w g.val) := by
  let replaced := domainBinaryProductStructuredFiniteQuery basis
    (appendOne M (M old)) (appendOne M newTable) U w D (appendOne B policy) T
    (Fin.last binaryTypes) (fun label h => appendOne_eq_of_ne_aux M newTable (M old) label h)
    (by simpa only [appendOne_aux] using hzero)
    (by simpa only [appendOne_aux] using hproducts)
  have aliasPolicy (i : Fin (binaryTypes + 1)) (x y : Fin domainTypes) :
      appendOne B policy i x y → B (aliasAux old i) x y := by
    refine Fin.addCases ?_ ?_ i
    · intro i hi
      simpa only [appendOne_old, aliasAux_old] using hi
    · intro i
      simpa only [appendOne, aliasAux, Fin.addCases_right] using hpolicy x y
  have renamed := domainBinaryRelabelStructuredFiniteQuery basis
    (aliasAux old) M U w D (appendOne B policy) B T aliasPolicy
  rw [comp_aliasAux] at renamed
  exact renamed.comp replaced

end PlanarHom.Complexity.MixedCode
