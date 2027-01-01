module

public import SymPlGH.Problem.Source.SourceDomainAliasBatch
public import SymPlGH.Problem.Source.SourceUnaryProductBatch
public import PlanarHom.DomainProductInterpolationReductions
public import PlanarHom.FiniteLanguageJointReductions

/-!
# Costed unary interpolation with prescribed domains

Parallel occurrences of the selected unary preserve its placement
policy and the reserved domain indicators. An appended unary can use
the same interpolation while retaining the original label and every
companion constraint.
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

variable {K : Type} [Field K] [Algebra ℚ K] [DecidableEq K]
variable {q dimension binaryTypes unaryTypes domainTypes : ℕ}

/-- Costed replacement of one unary in a prescribed-domain language. -/
def domainUnaryProductStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin binaryTypes → Matrix (Fin q) (Fin q) K)
    (U U' : Fin unaryTypes → Fin q → K) (w : Fin q → K)
    (D : Fin domainTypes → Set (Fin q))
    (B : Fin binaryTypes → Fin domainTypes → Fin domainTypes → Prop)
    (T : Fin unaryTypes → Fin domainTypes → Prop) (selected : Fin unaryTypes)
    (hunchanged : ∀ l, l.val ≠ selected.val → U' l = U l)
    (hzero : ∀ i, U selected i = 0 → U' selected i = 0)
    (hproducts : HasProductMaps (U selected) (U' selected)) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U' D) w g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) w g.val) := by
  classical
  let chosen := selected.castAdd domainTypes
  have hs : extendedUnaries U D chosen = U selected := by simp [extendedUnaries, chosen]
  have hs' : extendedUnaries U' D chosen = U' selected := by simp [extendedUnaries, chosen]
  have hunary : ∀ l : Fin (unaryTypes + domainTypes), l.val ≠ chosen.val →
      extendedUnaries U' D l = extendedUnaries U D l := by
    intro l
    refine Fin.addCases ?_ ?_ l
    · intro i hi
      simpa [extendedUnaries] using hunchanged i (by simpa [chosen] using hi)
    · intro i _
      simp [extendedUnaries]
  apply sourceCertifiedPipelineFiniteQuery
    encoding encoding (metadataEncoding basis (extendedUnaries U D chosen))
    (numberFieldEncoding basis) (numberFieldEncoding basis)
    (EncodedGraph B T) (EncodedGraph B T)
    (totalEvaluation M (extendedUnaries U' D) w)
    (totalEvaluation M (extendedUnaries U D) w)
    (unaryPreparation (extendedUnaries U D chosen) (extendedUnaries U' D chosen) chosen.val)
    (recoverContext (extendedUnaries U D chosen))
    (fp_unaryPreparation basis (extendedUnaries U D chosen) (extendedUnaries U' D chosen) chosen.val)
    (fp_recover_context basis (extendedUnaries U D chosen))
  · intro g hg query hquery
    obtain ⟨copies, _, _, rfl⟩ := mem_queries hquery
    exact hg.parallelUnaryLabel B T selected.val copies selected.isLt
  · intro g hg
    have hv := (hg.planarValid B T).1
    rw [totalEvaluation_valid M (extendedUnaries U' D) w g hv]
    exact unary_preparation_recovery_correct g hv chosen
      M (extendedUnaries U D) (extendedUnaries U' D) w hunary
      (by simpa only [hs, hs'] using hzero)
      (compatible_of_hasProductMaps _ _ (by simpa only [hs, hs'] using hproducts))

/-- Append a product-readable unary with its own allowed placement
policy, using a previously paid unary on the same permitted domains. -/
def domainUnaryAppendProductStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin binaryTypes → Matrix (Fin q) (Fin q) K)
    (U : Fin unaryTypes → Fin q → K) (w : Fin q → K)
    (D : Fin domainTypes → Set (Fin q))
    (B : Fin binaryTypes → Fin domainTypes → Fin domainTypes → Prop)
    (T : Fin unaryTypes → Fin domainTypes → Prop)
    (policy : Fin domainTypes → Prop) (newTable : Fin q → K) (old : Fin unaryTypes)
    (hpolicy : ∀ tag, policy tag → T old tag)
    (hzero : ∀ i, U old i = 0 → newTable i = 0)
    (hproducts : HasProductMaps (U old) newTable) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B (appendOne T policy)))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph B (appendOne T policy) g} =>
        totalEvaluation M (extendedUnaries (appendOne U newTable) D) w g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) w g.val) := by
  let replaced := domainUnaryProductStructuredFiniteQuery basis M
    (appendOne U (U old)) (appendOne U newTable) w D B (appendOne T policy) (Fin.last unaryTypes)
    (fun label h => appendOne_eq_of_ne_aux U newTable (U old) label h)
    (by simpa only [appendOne_aux] using hzero)
    (by simpa only [appendOne_aux] using hproducts)
  have aliasPolicy (i : Fin (unaryTypes + 1)) (tag : Fin domainTypes) :
      appendOne T policy i tag → T (aliasAux old i) tag := by
    refine Fin.addCases ?_ ?_ i
    · intro i hi
      simpa only [appendOne_old, aliasAux_old] using hi
    · intro i
      simpa only [appendOne, aliasAux, Fin.addCases_right] using hpolicy tag
  let aliasQuery := domainUnaryRelabelStructuredFiniteQuery basis
    (aliasAux old) M U w D B (appendOne T policy) T aliasPolicy
  have renamed := aliasQuery
  rw [comp_aliasAux] at renamed
  exact renamed.comp replaced

end PlanarHom.Complexity.MixedCode
