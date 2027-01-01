module

public import SymPlGH.Problem.Source.SourceDomainAliasBatch
public import SymPlGH.Problem.Source.SourceDomainFieldBatch
public import PlanarHom.TypedRealLanguagePresentation

/-!
# Costed typed real-language presentation and relabeling

An algebraic real language generates an exact number field. Its typed
domain promise survives descent into any supplied real presentation.
Binary and unary aliases then transport a complete real language while
preserving its endpoint permissions and intrinsic domain labels.
-/

@[expose] public section

noncomputable section
namespace PlanarHom.AlgebraicProductInterpolation.RealLanguage
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open SymPlGH.Reduction.Exact
variable {q bt ut dimension dt : ℕ}

/-- Read a typed real language through a supplied number-field presentation
of the same matrix, unaries and vertex weights. -/
def typedPresentationDescentStructuredFiniteQuery
    (L : RealLanguage q bt ut)
    (D : Fin dt → Set (Fin q))
    (B : Fin bt → Fin dt → Fin dt → Prop)
    (T : Fin ut → Fin dt → Prop)
    (K : IntermediateField ℚ ℝ)
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin bt → Matrix (Fin q) (Fin q) K)
    (U : Fin ut → Fin q → K) (w : Fin q → K)
    (hM : ∀ l i j, (M l i j : ℝ) = L.matrices l i j)
    (hU : ∀ l i, (U l i : ℝ) = L.unaries l i)
    (hw : ∀ i, (w i : ℝ) = L.weights i) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding L.basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation L.matricesK (extendedUnaries L.unariesK D) L.weightsK g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) w g.val) := by
  let φ := IntermediateField.inclusion
    (L.field_le_of_realization K M U w hM hU hw)
  have hm : (fun l i j => φ (L.matricesK l i j)) = M := by
    funext l i j
    exact Subtype.ext (hM l i j).symm
  have hu : (fun l i => φ (L.unariesK l i)) = U := by
    funext l i
    exact Subtype.ext (hU l i).symm
  have hwp : (fun i => φ (L.weightsK i)) = w := by
    funext i
    exact Subtype.ext (hw i).symm
  have r := domainFieldDescentStructuredFiniteQuery L.basis basis φ
    L.matricesK L.unariesK L.weightsK D B T
  convert r using 1
  funext g
  rw [← hm, ← hu, ← hwp]
end PlanarHom.AlgebraicProductInterpolation.RealLanguage

namespace PlanarHom.AlgebraicProductInterpolation.RealLanguage
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open SymPlGH.Reduction.Exact
variable {q bt ut bs us dt : ℕ}

/-- A policy-preserving relabeling of full typed real languages, including
generated-field conversion and the unary domain-label offset. -/
def typedRelabelStructuredFiniteQuery
    (target : RealLanguage q bt ut) (source : RealLanguage q bs us)
    (D : Fin dt → Set (Fin q))
    (BT : Fin bt → Fin dt → Fin dt → Prop)
    (BS : Fin bs → Fin dt → Fin dt → Prop)
    (TT : Fin ut → Fin dt → Prop)
    (TS : Fin us → Fin dt → Prop)
    (rb : Fin bt → Fin bs) (ru : Fin ut → Fin us)
    (hB : ∀ l x y, BT l x y → BS (rb l) x y)
    (hT : ∀ l x, TT l x → TS (ru l) x)
    (hM : ∀ l i j, target.matrices l i j = source.matrices (rb l) i j)
    (hU : ∀ l i, target.unaries l i = source.unaries (ru l) i)
    (hw : ∀ i, target.weights i = source.weights i) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph BT TT))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph BS TS))
      (numberFieldEncoding target.basis).toFinEncoding
      (numberFieldEncoding source.basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph BT TT g} =>
        totalEvaluation target.matricesK (extendedUnaries target.unariesK D)
          target.weightsK g.val)
      (fun g : {g : MixedCode // EncodedGraph BS TS g} =>
        totalEvaluation source.matricesK (extendedUnaries source.unariesK D)
          source.weightsK g.val) := by
  let first := target.typedPresentationDescentStructuredFiniteQuery D BT TT
    source.field source.basis
    (source.matricesK ∘ rb) (source.unariesK ∘ ru) source.weightsK
    (fun l i j => (hM l i j).symm)
    (fun l i => (hU l i).symm)
    (fun i => (hw i).symm)
  let second := domainBinaryRelabelStructuredFiniteQuery source.basis
    rb source.matricesK (source.unariesK ∘ ru) source.weightsK
    D BT BS TT hB
  let third := domainUnaryRelabelStructuredFiniteQuery source.basis
    ru source.matricesK source.unariesK source.weightsK D BS TT TS hT
  exact (third.comp second).comp first
end PlanarHom.AlgebraicProductInterpolation.RealLanguage
