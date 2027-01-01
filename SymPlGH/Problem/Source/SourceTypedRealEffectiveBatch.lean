/-
Adapted from `planar-homomorphisms-lean/PlanarHom/TypedContextualSpectralEffective.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import SymPlGH.Problem.Source.SourceTypedEffectiveOverfieldBatch
public import SymPlGH.Problem.Source.SourceTypedAppendRealizationBatch
public import SymPlGH.Reduction.StructuredFiniteQueryChangeSemantics
public import PlanarHom.TypedContextualSpectralEffective

/-! Effective spectral closure for the canonical real-language context.
The source's finite exact field is extended once for the algebraic target
entries, while the oracle retains its original answer presentation. -/

@[expose] public section

noncomputable section
open Classical
namespace PlanarHom.TypedBipartiteContext
open PlanarHom.AlgebraicProductInterpolation
open PlanarHom.AlgebraicProductInterpolation.RealLanguage
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLanguageAliases
open PlanarHom.TypedBipartiteSpectral
open PlanarHom.SpectralFieldPresentation
open PlanarHom.EffectiveProductTransfer
open PlanarHom.SymmetricProductIdentities
open PlanarHom.SpectralProductZeros
open SymPlGH.Reduction.Exact
variable {x y bt ut : ℕ}

/-- Costed reduction for the appended algebraic X block under the explicit
positive-power and product-identity hypotheses. -/
def effectiveAppendStructuredFiniteQuery
    (L : RealLanguage (x+y) bt ut)
    (B : Fin bt → Fin 2 → Fin 2 → Prop)
    (T : Fin ut → Fin 2 → Prop)
    (hunit : ∀ i, L.weights i = 1) (old : Fin bt)
    (H : Matrix (Fin x) (Fin x) ℝ)
    (hH : L.matrices old = zeroExtendFin H)
    (hB : B old = sameX) (hpd : H.PosDef)
    (N : Matrix (Fin x) (Fin x) ℝ)
    (hN : ∀ i j, IsAlgebraic ℚ (N i j))
    (hNs : N.IsHermitian) (x₀ : Fin x)
    (n₀ : ℕ) (hn₀ : 1 ≤ n₀)
    (hp : ∀ n, n₀ ≤ n → ∀ i j, 0 < realPower H n i j)
    (hi : ProductIdentities (realPower H) N) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (appendOne B sameX) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph B T))
      (numberFieldEncoding (L.appendBinary
        (zeroExtendFin N) (zeroExtendFin_algebraic N hN)).basis).toFinEncoding
      (numberFieldEncoding L.basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph (appendOne B sameX) T g} =>
        totalEvaluation
          (L.appendBinary (zeroExtendFin N)
            (zeroExtendFin_algebraic N hN)).matricesK
          (extendedUnaries
            (L.appendBinary (zeroExtendFin N)
              (zeroExtendFin_algebraic N hN)).unariesK (domains x y))
          (L.appendBinary (zeroExtendFin N)
            (zeroExtendFin_algebraic N hN)).weightsK g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation L.matricesK
          (extendedUnaries L.unariesK (domains x y)) L.weightsK g.val) := by
  let C := sourceBlock L old
  have hC : realMatrix C = H := sourceBlock_real L old H hH
  have hpdC : (realMatrix C).PosDef := hC.symm ▸ hpd
  let entries := fun p : Fin x × Fin x => N p.1 p.2
  let φ := sourceInclusion L.field entries
  have p := L.typedAppendBinaryRealizationStructuredFiniteQuery
    (domains x y) B T sameX
    (zeroExtendFin N) (zeroExtendFin_algebraic N hN)
    (extensionField L.field entries)
    (extensionBasis L.field entries (fun p => hN p.1 p.2))
    (fun l i j => φ (L.matricesK l i j))
    (fun l i => φ (L.unariesK l i))
    (fun i => φ (L.weightsK i))
    (zeroExtendFin (fun i j => targetValue L.field entries (i,j)))
    (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun i j => zeroExtendFin_coe _ i j)
  have hw := weightsK_eq_one L hunit
  have r := typedEffectiveOverfieldStructuredFiniteQuery
    L.basis L.matricesK L.unariesK (domains x y) B T
    old 0 domains_zero (sameX_path B old hB)
    (sameX_type B old hB) C (fun _ _ => rfl)
    N hN x₀ hpdC hNs n₀ hn₀
    (by simpa only [matrixPowerRealFamily, hC] using hp)
    (by
      change ProductIdentities (realPower (realMatrix C)) N
      rw [hC]
      exact hi)
  rw [hB] at r
  have hbase :
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation L.matricesK
          (extendedUnaries L.unariesK (domains x y))
          (fun _ => 1) g.val) =
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation L.matricesK
          (extendedUnaries L.unariesK (domains x y))
          L.weightsK g.val) := by
    simp only [hw]
  let r' := r.changeSemantics rfl hbase
  simp only [hw, map_one] at p
  exact r'.comp p

end PlanarHom.TypedBipartiteContext
