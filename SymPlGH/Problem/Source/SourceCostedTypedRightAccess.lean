/-
The right-shore contextual access proof adapts
`planar-homomorphisms-lean/PlanarHom/TypedSideSourceAccessFamily.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import SymPlGH.Problem.Source.SourceTypedRightAccessBatch
public import SymPlGH.Problem.Source.SourceCostedTypedContextualAvailability
public import SymPlGH.Problem.Source.SourceRealPresentationBatch
public import SymPlGH.Problem.Source.SourceTypedRawPromiseBridge

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Generated-field access to costed right-shore matrices

A selected right-shore matrix has a generated real number field. The
canonical source compiler tags every vertex on the right; contextual
availability eliminates the appended matrix in the retained typed
language. The composed query batch has an exact value and bit cost.
-/

noncomputable section
open Classical
namespace PlanarHom.TypedSideSourceAccessRight

open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.TypedBipartiteContext
open PlanarHom.AlgebraicProductInterpolation
open PlanarHom.AlgebraicProductInterpolation.RealLanguage
open PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact

variable {x y n bt ut : ℕ}

/-- A selected finite family of right-shore matrices reduces to every
retained typed source context containing the selected labels. -/
def canonicalStructuredFiniteQuery
    (L : RealLanguage (x + y) bt ut)
    (B : Fin bt → Fin 2 → Fin 2 → Prop)
    (T : Fin ut → Fin 2 → Prop)
    (hunit : ∀ i, L.weights i = 1)
    (index : Fin n → Fin bt)
    (hYY : ∀ l, B (index l) 1 1)
    (N : Fin n → Matrix (Fin y) (Fin y) ℝ)
    (hN : ∀ l i j, IsAlgebraic ℚ (N l i j))
    (hblock : ∀ l i j,
      L.matrices (index l) (Fin.natAdd x i) (Fin.natAdd x j) =
        N l i j) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid n 0))
      (typedSourceEncoding B T)
      (numberFieldEncoding (unitLanguage N hN).basis).toFinEncoding
      (typedFieldEncoding L)
      (fun g : {g : MixedCode // PlanarValid n 0 g} =>
        totalEvaluation (unitLanguage N hN).matricesK
          (unitLanguage N hN).unariesK
          (unitLanguage N hN).weightsK g.val)
      (typedSourceValue L (domains x y) B T) := by
  let R := unitLanguage N hN
  let selected : Fin n → Matrix (Fin y) (Fin y) L.field :=
    fun l i j => L.matricesK (index l)
      (Fin.natAdd x i) (Fin.natAdd x j)
  let first := R.presentationDescentStructuredFiniteQuery
    L.field L.basis selected
    (fun l : Fin 0 => l.elim0) (fun _ => 1)
    (fun l i j => hblock l i j)
    (fun l => l.elim0) (fun _ => rfl)
  let second := structuredFiniteQuery
    L.basis L.matricesK L.unariesK B T index hYY
  have hw : L.weightsK = fun _ => 1 := by
    funext i
    exact Subtype.ext (hunit i)
  have hvalue : typedSourceValue L (domains x y) B T =
      (fun g => totalEvaluation L.matricesK
        (extendedUnaries L.unariesK (domains x y))
        (fun _ => 1) g.val) := by
    unfold typedSourceValue
    rw [hw]
  rw [hvalue]
  simpa only [R, selected, typedSourceEncoding,
    typedFieldEncoding] using second.comp first

/-- Singleton right-shore specialization of the generated-field source
compiler. -/
def canonicalSingleStructuredFiniteQuery
    (L : RealLanguage (x + y) bt ut)
    (B : Fin bt → Fin 2 → Fin 2 → Prop)
    (T : Fin ut → Fin 2 → Prop)
    (hunit : ∀ i, L.weights i = 1)
    (selected : Fin bt)
    (hYY : B selected 1 1)
    (N : Matrix (Fin y) (Fin y) ℝ)
    (hN : ∀ i j, IsAlgebraic ℚ (N i j))
    (hblock : ∀ i j,
      L.matrices selected (Fin.natAdd x i) (Fin.natAdd x j) =
        N i j) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid 1 0))
      (typedSourceEncoding B T)
      (numberFieldEncoding
        (unitLanguage (fun _ : Fin 1 => N)
          (fun _ => hN)).basis).toFinEncoding
      (typedFieldEncoding L)
      (fun g : {g : MixedCode // PlanarValid 1 0 g} =>
        totalEvaluation
          (unitLanguage (fun _ : Fin 1 => N)
            (fun _ => hN)).matricesK
          (unitLanguage (fun _ : Fin 1 => N)
            (fun _ => hN)).unariesK
          (unitLanguage (fun _ : Fin 1 => N)
            (fun _ => hN)).weightsK g.val)
      (typedSourceValue L (domains x y) B T) :=
  canonicalStructuredFiniteQuery L B T hunit
    (fun _ => selected) (fun _ => hYY)
    (fun _ => N) (fun _ => hN) (fun _ => hblock)

end PlanarHom.TypedSideSourceAccessRight

namespace PlanarHom.TypedBipartiteContext

open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.AlgebraicProductInterpolation
open PlanarHom.AlgebraicProductInterpolation.RealLanguage
open PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact

variable {x y s bt ut : ℕ}

end PlanarHom.TypedBipartiteContext
