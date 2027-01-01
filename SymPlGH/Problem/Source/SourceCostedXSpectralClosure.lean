/-
Adapted from `planar-homomorphisms-lean/PlanarHom/TypedContextualSpectralRational.lean`,
`TypedContextualSpectralEffective.lean`, and `TypedContextualSpectralClosure.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import SymPlGH.Problem.Source.SourceCostedXGadgetClosure
public import SymPlGH.Problem.Source.SourceTypedRationalSpectralBatch
public import SymPlGH.Problem.Source.SourceTypedRealEffectiveBatch
public import SymPlGH.Problem.Source.SourceTypedRawPromiseBridge
public import PlanarHom.TypedContextualSpectralClosure

/-! Rational CFC powers and effective spectral transfer preserve the
costed retained-context X family. The source family contains the costed
one through the checked raw-word bridge. -/

@[expose] public section

noncomputable section
open Classical
namespace PlanarHom.TypedBipartiteContext
open PlanarHom.AlgebraicProductInterpolation
open PlanarHom.AlgebraicProductInterpolation.RealLanguage
open PlanarHom.ClosedMatrixFamily
open PlanarHom.TypedBipartiteSpectral
open PlanarHom.SpectralProductZeros
open PlanarHom.EffectiveProductTransfer
variable {x y s : ℕ}

/-- Rational powers, including zero and negative exponents, are available
through a certified batch in every retained typed context. -/
theorem costedXFamily_rationalPower
    (F : Fin s → Matrix (Fin (x+y)) (Fin (x+y)) ℝ)
    (FB : Fin s → Fin 2 → Fin 2 → Prop)
    (H : Matrix (Fin x) (Fin x) ℝ)
    (hH : H ∈ costedXFamily F FB)
    (hpd : H.PosDef) (r : ℚ) :
    cfc (fun z : ℝ => z ^ (r : ℝ)) H ∈ costedXFamily F FB := by
  have ha := algebraic_of_zeroExtendFin H hH.2.algebraic
  refine ⟨cfc_predicate _ _, costed_typed_contextual_operation (domains x y)
    F FB (fun _ : Fin 1 => zeroExtendFin H) (fun _ => sameX)
    (fun _ => hH.2)
    (zeroExtendFin (cfc (fun z : ℝ => z ^ (r : ℝ)) H)) sameX
    (zeroExtendFin_algebraic _ (rationalPower_algebraic H ha hpd r)) ?_⟩
  intro bt ut L B T hunit index hindex
  exact ⟨rationalPowerAppendStructuredFiniteQuery L B T hunit
    (index 0) H (hindex 0).1 (hindex 0).2 hpd r ha⟩

/-- Effective spectral transfer under positive source powers and the exact
product identities for the algebraic target. -/
theorem costedXFamily_effective
    (F : Fin s → Matrix (Fin (x+y)) (Fin (x+y)) ℝ)
    (FB : Fin s → Fin 2 → Fin 2 → Prop)
    (H : Matrix (Fin x) (Fin x) ℝ)
    (hH : H ∈ costedXFamily F FB) (hpd : H.PosDef)
    (N : Matrix (Fin x) (Fin x) ℝ)
    (hN : ∀ i j, IsAlgebraic ℚ (N i j))
    (hNs : N.IsHermitian) (x₀ : Fin x)
    (n₀ : ℕ) (hn₀ : 1 ≤ n₀)
    (hp : ∀ n, n₀ ≤ n → ∀ i j, 0 < realPower H n i j)
    (hi : ProductIdentities (realPower H) N) :
    N ∈ costedXFamily F FB := by
  refine ⟨hNs, costed_typed_contextual_operation (domains x y)
    F FB (fun _ : Fin 1 => zeroExtendFin H) (fun _ => sameX)
    (fun _ => hH.2)
    (zeroExtendFin N) sameX (zeroExtendFin_algebraic N hN) ?_⟩
  intro bt ut L B T hunit index hindex
  exact ⟨effectiveAppendStructuredFiniteQuery L B T hunit
    (index 0) H (hindex 0).1 (hindex 0).2 hpd
    N hN hNs x₀ n₀ hn₀ hp hi⟩

/-- The costed family satisfies the source's spectral closure interface;
the empty X carrier follows by subsingletonality. -/
theorem costedXFamily_effectiveClosed
    (F : Fin s → Matrix (Fin (x+y)) (Fin (x+y)) ℝ)
    (FB : Fin s → Fin 2 → Fin 2 → Prop) :
    EffectiveSpectralClosed (costedXFamily F FB) where
  transfer_mem H hH N hpd _ hNs hN hp hi := by
    by_cases hx : Nonempty (Fin x)
    · obtain ⟨n₀, hn₀, hp⟩ := hp
      exact costedXFamily_effective F FB H hH hpd N hN hNs
        (Classical.choice hx) n₀ hn₀ hp hi
    · haveI : IsEmpty (Fin x) := not_nonempty_iff.mp hx
      have he : N = H := Subsingleton.elim _ _
      exact he.symm ▸ hH

/-- Every member of the costed family has algebraic real entries. -/
theorem costedXFamily_algebraic
    (F : Fin s → Matrix (Fin (x+y)) (Fin (x+y)) ℝ)
    (FB : Fin s → Fin 2 → Fin 2 → Prop)
    (H : Matrix (Fin x) (Fin x) ℝ)
    (hH : H ∈ costedXFamily F FB) :
    ∀ i j, IsAlgebraic ℚ (H i j) :=
  algebraic_of_zeroExtendFin H hH.2.algebraic

/-- The costed family meets the source's algebraic spectral and parallel
closure interface without weakening its contextual query requirement. -/
theorem costedXFamily_algebraicSourceClosed
    (F : Fin s → Matrix (Fin (x+y)) (Fin (x+y)) ℝ)
    (FB : Fin s → Fin 2 → Fin 2 → Prop) :
    AlgebraicSourceClosed (costedXFamily F FB) where
  symmetric H hH := hH.1
  algebraic H hH := costedXFamily_algebraic F FB H hH
  spectral H hH hpd _ r := costedXFamily_rationalPower F FB H hH hpd r
  parallel H hH _ K hK _ := costedXFamily_parallel F FB H K hH hK

end PlanarHom.TypedBipartiteContext
