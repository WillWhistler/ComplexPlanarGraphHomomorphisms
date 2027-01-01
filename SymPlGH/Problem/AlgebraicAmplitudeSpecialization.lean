module

public import SymPlGH.Problem.TypedIncidenceFiniteQuery
public import SymPlGH.Problem.Source.SourceDomainWordExpansionBatch
public import SymPlGH.Problem.TwoSorted.TwoSortedTypedPublicFiniteQuery
public import SymPlGH.Problem.PrimeIsingTypedSideTables
public import SymPlGH.Problem.Source.SourceDomainAliasBatch
public import SymPlGH.Problem.NormalizedCrossPublicComparison
public import SymPlGH.Problem.TwoSorted.TwoSortedBareBridgeTransport
public import SymPlGH.Problem.CrossGeneratorFieldMap
public import SymPlGH.Problem.Public.PublicFiniteQueryHardnessTransfer
public import SymPlGH.Statement.PlanarCountingExactFieldExtension

/-!
# Algebraic amplitude substitutions with their exact public queries

A finite collection of algebraic parameter values is represented in
one exact extension of the original field. The query compiler uses
the embedded block and converts its oracle answers from the
original field by the certified linear coordinate program.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.GHStatement
open PlanarHom.Complexity
open SymPlGH.Reduction.Exact
open scoped Classical

variable {l r k₁ k₂ d : ℕ} {J : Type} [Fintype J]

/-- Read a nonzero algebraic parameter as a unit in the common field. -/
def amplitudeParameterUnit (F : ExactFieldPresentation) (constants : Finset Qbar)
    (z : Qbar) (member : z ∈ constants) (hne : z ≠ 0) :
    (F.extendFiniteQbarConstants constants).Kˣ :=
  Units.mk0 ⟨z, F.constant_mem_extendedQbarField constants z member⟩
    (fun zero => hne (congrArg Subtype.val zero))

variable (P : Presentation l r) (hzero : ∀ x y, P.block x y ≠ 0)
variable (data : CrossGeneratorData P J)
variable (eL : Fin l ≃ Fin k₁ × PlanarHom.Boolean.Cube d)
variable (eR : Fin r ≃ Fin k₂ × PlanarHom.Boolean.Cube d)
variable (α : Fin k₁ → J → Multiplicative ℤ) (δ : Fin k₂ → J → Multiplicative ℤ)
variable (β : Fin d → J → Multiplicative ℤ)
variable (chart : ∀ x y, data.exponent (crossEntryGroup P hzero x y) =
  α (eL x).1 * δ (eR y).1 *
    ∏ i : Fin d, if (eL x).2 i = (eR y).2 i then 1 else β i)

variable (zL zR : J → Qbar) (hL : ∀ j, zL j ≠ 0) (hR : ∀ j, zR j ≠ 0)

end SymPlGH.TwoSorted
