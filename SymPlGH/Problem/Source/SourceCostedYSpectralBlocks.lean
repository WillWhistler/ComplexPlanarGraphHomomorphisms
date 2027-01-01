/-
The right-shore spectral chart adapts the arguments in
`planar-homomorphisms-lean/PlanarHom/TypedContextualSpectralBlocks.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import SymPlGH.Problem.Source.SourceCostedYGadgetSemantics
public import SymPlGH.Problem.Source.SourceCostedTypedRightAccess
public import SymPlGH.Problem.Source.SourceTypedGadgetAppendBatch
public import PlanarHom.ColoredGadgetReindex
public import PlanarHom.ColoredSeriesGadget
public import PlanarHom.TypedContextualSpectralBlocks
public import PlanarHom.TypedSideSwap

/-! The right private domain in the color chart used by the spectral batch. -/

@[expose] public section

noncomputable section
open Classical
namespace PlanarHom.TypedBipartiteContext
open AlgebraicProductInterpolation AlgebraicProductInterpolation.RealLanguage
open PrescribedDomains
open TypedBipartiteSpectral SpectralFieldPresentation
open Complexity Complexity.MixedCode FiniteLanguageAliases
variable {x y bt ut : ℕ}

/-- Identify a right-private sum with the original numeric color domain. -/
def rightSumColorEquiv (x y : ℕ) : Fin y ⊕ Fin x ≃ Fin (x + y) :=
  (finSumFinEquiv : Fin y ⊕ Fin x ≃ Fin (y + x)).trans (swapColors x y)

/-- Right colours of the first summand are numbered after the left colours. -/
@[simp] theorem rightSumColorEquiv_inl (i : Fin y) :
    rightSumColorEquiv x y (.inl i) = Fin.natAdd x i := by
  simp [rightSumColorEquiv]

/-- Colours of the second summand are numbered first. -/
@[simp] theorem rightSumColorEquiv_inr (i : Fin x) :
    rightSumColorEquiv x y (.inr i) = Fin.castAdd y i := by
  simp [rightSumColorEquiv]

end PlanarHom.TypedBipartiteContext
