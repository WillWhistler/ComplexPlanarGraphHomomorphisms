/-
Adapted from `planar-homomorphisms-lean/PlanarHom/TypedRealLanguagePresentation.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import SymPlGH.Problem.Source.SourceTypedRealPresentationBatch
public import PlanarHom.TypedRealLanguagePresentation

/-!
Realization of an appended typed matrix in a supplied real number field as a structured finite
query.
-/

@[expose] public section

noncomputable section
namespace PlanarHom.AlgebraicProductInterpolation.RealLanguage
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact
variable {q bt ut dimension dt : ℕ}

/-- Realize an appended typed matrix in a supplied real number field.
The planar graph and its domain policy are unchanged; the query reads the
supplied field coordinates and the recovery retracts them exactly. -/
def typedAppendBinaryRealizationStructuredFiniteQuery
    (L : RealLanguage q bt ut)
    (D : Fin dt → Set (Fin q))
    (B : Fin bt → Fin dt → Fin dt → Prop)
    (T : Fin ut → Fin dt → Prop)
    (newPolicy : Fin dt → Fin dt → Prop)
    (N : Matrix (Fin q) (Fin q) ℝ)
    (hN : ∀ i j, IsAlgebraic ℚ (N i j))
    (K : IntermediateField ℚ ℝ)
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin bt → Matrix (Fin q) (Fin q) K)
    (U : Fin ut → Fin q → K)
    (w : Fin q → K)
    (NK : Matrix (Fin q) (Fin q) K)
    (hM : ∀ l i j, (M l i j : ℝ) = L.matrices l i j)
    (hU : ∀ l i, (U l i : ℝ) = L.unaries l i)
    (hw : ∀ i, (w i : ℝ) = L.weights i)
    (hNK : ∀ i j, (NK i j : ℝ) = N i j) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (appendOne B newPolicy) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (appendOne B newPolicy) T))
      (numberFieldEncoding (L.appendBinary N hN).basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph (appendOne B newPolicy) T g} =>
        totalEvaluation (L.appendBinary N hN).matricesK
          (extendedUnaries (L.appendBinary N hN).unariesK D)
          (L.appendBinary N hN).weightsK g.val)
      (fun g : {g : MixedCode // EncodedGraph (appendOne B newPolicy) T g} =>
        totalEvaluation (appendOne M NK) (extendedUnaries U D) w g.val) := by
  apply (L.appendBinary N hN).typedPresentationDescentStructuredFiniteQuery
    D (appendOne B newPolicy) T K basis (appendOne M NK) U w
  · intro l
    refine Fin.addCases (fun k => ?_) (fun k => ?_) l
    · simpa only [appendBinary, appendOne, Fin.addCases_left] using hM k
    · simpa only [appendBinary, appendOne, Fin.addCases_right] using hNK
  · exact hU
  · exact hw

end PlanarHom.AlgebraicProductInterpolation.RealLanguage
