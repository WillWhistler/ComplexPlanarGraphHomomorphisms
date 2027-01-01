module

public import SymPlGH.Problem.TypedPendantFiniteQuery
public import SymPlGH.Problem.Source.SourceDomainUnaryProductBatch

/-!
# Interpolation from a typed pendant

A product-compatible replacement of the pendant table reduces to
the original palette. Interpolation and leaf substitution use the
same endpoint policy, so the replacement can occur alongside
every original constraint.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TypedPendant

open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLanguageAliases
open PlanarHom.ProductCompatibility
open SymPlGH.Reduction.Exact

/-- The root table sums exactly over the specified domain. -/
theorem unaryTable_eq_domain_sum
    {C K : Type} [Fintype C] [CommSemiring K] {b dt : ℕ}
    (M : Fin b → Matrix C C K) (D : Fin dt → Set C)
    (selected : Fin b) (leafTag : Fin dt) (colour : C)
    [DecidablePred (· ∈ D leafTag)] :
    unaryTable M D selected leafTag colour =
      ∑ y : {c : C // c ∈ D leafTag}, M selected colour y.1 := by
  unfold unaryTable
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ D leafTag)]
  have inside : (∑ y : {c : C // c ∈ D leafTag},
      M selected colour y.1 * indicator (D leafTag) y.1) =
      ∑ y : {c : C // c ∈ D leafTag}, M selected colour y.1 := by
    apply Finset.sum_congr rfl
    intro y _
    simp [indicator, y.2]
  have outside : (∑ y : {c : C // ¬c ∈ D leafTag},
      M selected colour y.1 * indicator (D leafTag) y.1) = 0 := by
    apply Finset.sum_eq_zero
    intro y _
    simp [indicator, y.2]
  rw [inside, outside, add_zero]

/-- Append a product-readable unary through a physical typed pendant
and the exact parallel unary interpolation program. -/
def replacementStructuredFiniteQuery
    {K : Type} [Field K] [Algebra ℚ K] {q b u dt dimension : ℕ}
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix (Fin q) (Fin q) K) (U : Fin u → Fin q → K)
    (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (selected : Fin b) (rootTag leafTag : Fin dt) (hB : B selected rootTag leafTag)
    (N : Fin q → K)
    (hzero : ∀ colour, unaryTable M D selected leafTag colour = 0 → N colour = 0)
    (hproducts : HasProductMaps (unaryTable M D selected leafTag) N) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B (appendOne T (· = rootTag))))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph B (appendOne T (· = rootTag)) g} =>
        totalEvaluation M (extendedUnaries (appendOne U N) D) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  classical
  let seed := unaryTable M D selected leafTag
  let replacement := domainUnaryProductStructuredFiniteQuery basis M
    (appendOne U seed) (appendOne U N) (fun _ => 1) D B (appendOne T (· = rootTag))
    (Fin.last u) (fun label h => appendOne_eq_of_ne_aux U N seed label h)
    (by simpa only [appendOne_aux, seed] using hzero)
    (by simpa only [appendOne_aux, seed] using hproducts)
  exact (structuredFiniteQuery basis M U D B T selected rootTag leafTag hB).comp replacement

end SymPlGH.TypedPendant
