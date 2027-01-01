/-
Adapted from `planar-homomorphisms-lean/PlanarHom/OrdinaryClosedFamilySource.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import SymPlGH.Problem.Source.SourceCostedXSpectralClosure
public import PlanarHom.OrdinaryClosedFamilySource

/-! The ordinary one-sided real-language family with contextual access
certified by finite batches. It satisfies the closed-family interfaces used
by the common-chart theorem and embeds in the source's raw-word family. -/

@[expose] public section

noncomputable section
open Classical
namespace PlanarHom.AlgebraicProductInterpolation.RealLanguage
open PlanarHom.Complexity
open PlanarHom.TypedBipartiteContext
open PlanarHom.ClosedMatrixFamily
variable {q : ℕ}

/-- The one-sided retained-context family with costed finite-query access. -/
def ordinaryCostedFamily (L : RealLanguage q 1 0) :
    Set (Matrix (Fin q) (Fin q) ℝ) :=
  costedXFamily (y := 0) L.matrices (fun _ => sameX)

/-- A Hermitian generator lies in the ordinary costed family. -/
theorem ordinaryCostedFamily_generator
    (L : RealLanguage q 1 0)
    (hs : (L.matrices 0).IsHermitian) :
    L.matrices 0 ∈ L.ordinaryCostedFamily := by
  apply costedXFamily_generator (y := 0) L.matrices
    (fun _ : Fin 1 => sameX) L.matrices_algebraic 0
    (L.matrices 0)
  · exact (zeroExtend_empty (L.matrices 0)).symm
  · rfl
  · exact hs

/-- The ordinary costed family is algebraically source-closed. -/
theorem ordinaryCostedFamily_algebraic
    (L : RealLanguage q 1 0) :
    AlgebraicSourceClosed L.ordinaryCostedFamily :=
  costedXFamily_algebraicSourceClosed (y := 0) L.matrices (fun _ => sameX)

/-- The ordinary costed family is effectively spectrally closed. -/
theorem ordinaryCostedFamily_effective
    (L : RealLanguage q 1 0) :
    EffectiveSpectralClosed L.ordinaryCostedFamily :=
  costedXFamily_effectiveClosed (y := 0) L.matrices (fun _ => sameX)

/-- The ordinary costed family is closed under mixed planar gadgets. -/
theorem ordinaryCostedFamily_gadgets
    (L : RealLanguage q 1 0) :
    MixedPlanarGadgetClosed L.ordinaryCostedFamily :=
  costedXFamily_mixedPlanarGadgetClosed (y := 0) L.matrices (fun _ => sameX)

end PlanarHom.AlgebraicProductInterpolation.RealLanguage
