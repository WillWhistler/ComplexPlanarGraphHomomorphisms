/-
Adapted from `planar-homomorphisms-lean/PlanarHom/TypedContextualSpectralRational.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import SymPlGH.Problem.Source.SourceTypedCfcBatch
public import SymPlGH.Problem.Source.SourceTypedAppendRealizationBatch
public import SymPlGH.Problem.Source.SourceDomainColorValue
public import SymPlGH.Reduction.StructuredFiniteQueryChangeSemantics
public import PlanarHom.TypedContextualSpectralRational

/-! A rational CFC power of a positive X block reduces to its complete
original typed real-language context with fixed-field exact bit costs. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
namespace PlanarHom.TypedBipartiteContext
open AlgebraicProductInterpolation AlgebraicProductInterpolation.RealLanguage
open Complexity Complexity.MixedCode PrescribedDomains FiniteLanguageAliases
open TypedBipartiteSpectral SpectralFieldPresentation SpectralAvailability
open SymPlGH.Reduction.Exact
variable {x y bt ut : ℕ}

/-- Rational spectral append in the numeric color chart, including the
zero and negative powers. All old typed companions are retained. -/
def rationalPowerAppendStructuredFiniteQuery (L : RealLanguage (x+y) bt ut)
    (B : Fin bt → Fin 2 → Fin 2 → Prop)
    (T : Fin ut → Fin 2 → Prop)
    (hunit : ∀ i, L.weights i = 1) (old : Fin bt)
    (H : Matrix (Fin x) (Fin x) ℝ)
    (hH : L.matrices old = zeroExtendFin H)
    (hB : B old = sameX) (hpd : H.PosDef) (r : ℚ)
    (ha : ∀ i j, IsAlgebraic ℚ (H i j)) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (appendOne B sameX) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph B T))
      (numberFieldEncoding (L.appendBinary
        (zeroExtendFin (cfc (fun z : ℝ => z ^ (r : ℝ)) H))
        (zeroExtendFin_algebraic _ (rationalPower_algebraic H ha hpd r))).basis).toFinEncoding
      (numberFieldEncoding L.basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph (appendOne B sameX) T g} =>
        totalEvaluation
          (L.appendBinary
            (zeroExtendFin (cfc (fun z : ℝ => z ^ (r : ℝ)) H))
            (zeroExtendFin_algebraic _ (rationalPower_algebraic H ha hpd r))).matricesK
          (extendedUnaries
            (L.appendBinary
              (zeroExtendFin (cfc (fun z : ℝ => z ^ (r : ℝ)) H))
              (zeroExtendFin_algebraic _ (rationalPower_algebraic H ha hpd r))).unariesK
            (domains x y))
          (L.appendBinary
            (zeroExtendFin (cfc (fun z : ℝ => z ^ (r : ℝ)) H))
            (zeroExtendFin_algebraic _ (rationalPower_algebraic H ha hpd r))).weightsK g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation L.matricesK
          (extendedUnaries L.unariesK (domains x y)) L.weightsK g.val) := by
  let C := sourceBlock L old
  have hC : realMatrix C = H := sourceBlock_real L old H hH
  have hpdC : (realMatrix C).PosDef := hC.symm ▸ hpd
  let f := fun z : ℝ => z ^ (r : ℝ)
  let φ := inclusion C f
  let bF := basis C hpdC.1 f (powerFunction_algebraic C hpdC r)
  have p := L.typedAppendBinaryRealizationStructuredFiniteQuery
    (domains x y) B T sameX
    (zeroExtendFin (cfc f H))
    (zeroExtendFin_algebraic _ (rationalPower_algebraic H ha hpd r))
    (field C f) bF
    (fun l i j => φ (L.matricesK l i j))
    (fun l i => φ (L.unariesK l i))
    (fun i => φ (L.weightsK i))
    (zeroExtendFin (N C f))
    (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (by
      intro i j
      rw [zeroExtendFin_coe]
      change zeroExtendFin (cfc f (realMatrix C)) i j =
        zeroExtendFin (cfc f H) i j
      rw [hC])
  have hw := weightsK_eq_one L hunit
  let e : Fin x ⊕ Fin y ≃ Fin (x+y) := finSumFinEquiv
  let MS : Fin bt → Matrix (Fin x ⊕ Fin y) (Fin x ⊕ Fin y) L.field :=
    fun l i j => L.matricesK l (e i) (e j)
  let US : Fin ut → (Fin x ⊕ Fin y) → L.field :=
    fun l i => L.unariesK l (e i)
  let DS : Fin 2 → Set (Fin x ⊕ Fin y) :=
    fun d => e ⁻¹' domains x y d
  have hblock : ∀ i j, MS old (.inl i) (.inl j) = C i j := by
    intro i j
    rfl
  have operation := typedRationalPowerAppendStructuredFiniteQuery
    L.basis MS US DS B T old 0 sumDomains_zero
    (sameX_path B old hB) (sum_sameX_type B old hB)
    C hblock hpdC r
  have hbase :
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation MS (extendedUnaries US DS) (fun _ => 1) g.val) =
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation L.matricesK
          (extendedUnaries L.unariesK (domains x y)) L.weightsK g.val) := by
    funext g
    have hv := (g.property.planarValid B T).1
    simpa only [MS, US, DS, e, hw] using
      domainTotalEvaluation_color_equiv finSumFinEquiv
        L.matricesK L.unariesK (fun _ => (1 : L.field))
        (domains x y) g.val hv
  have htarget :
      (fun g : {g : MixedCode // EncodedGraph (appendOne B (B old)) T g} =>
        totalEvaluation
          (appendOne
            (fun l i j => φ (MS l i j))
            (zeroExtend (N C f)))
          (extendedUnaries (fun l i => φ (US l i)) DS)
          (fun _ => 1) g.val) =
      (fun g : {g : MixedCode // EncodedGraph (appendOne B (B old)) T g} =>
        totalEvaluation
          (appendOne (fun l i j => φ (L.matricesK l i j))
            (zeroExtendFin (N C f)))
          (extendedUnaries (fun l i => φ (L.unariesK l i))
            (domains x y)) (fun _ => 1) g.val) := by
    funext g
    have hv := (g.property.planarValid _ T).1
    have h := domainTotalEvaluation_color_equiv finSumFinEquiv
      (appendOne (fun l i j => φ (L.matricesK l i j))
        (zeroExtendFin (N C f)))
      (fun l i => φ (L.unariesK l i))
      (fun _ => (1 : field C f)) (domains x y) g.val hv
    rw [appendZero_pullback] at h
    simpa only [MS, US, DS, e] using h
  rw [hB] at operation
  rw [hB] at htarget
  let operation' := operation.changeSemantics htarget hbase
  simp only [hw, map_one] at p
  exact operation'.comp p

end PlanarHom.TypedBipartiteContext
