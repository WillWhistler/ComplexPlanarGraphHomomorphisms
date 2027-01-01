module

public import SymPlGH.Problem.Source.SourceTypedSideAccessBatch
public import SymPlGH.Problem.Source.SourceRealPresentationBatch
public import PlanarHom.TypedSideSourceAccess

/-!
# Canonical real-language access to selected same-side matrices

The selected finite matrix family generates its own real number field.
Presentation descent into the source field precedes the typed-side graph
writer, retaining the original domain policies and exact answer encoding.
-/

@[expose] public section

noncomputable section
open Classical
namespace PlanarHom.TypedSideSourceAccess
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.TypedBipartiteContext
open PlanarHom.AlgebraicProductInterpolation
open PlanarHom.AlgebraicProductInterpolation.RealLanguage
open SymPlGH.Reduction.Exact
variable {x y n bt ut : ℕ}

/-- The canonical real language of selected same-side matrices reduces to
the retained typed source language by a certified planar query batch. -/
def canonicalStructuredFiniteQuery
    (L : RealLanguage (x+y) bt ut)
    (B : Fin bt → Fin 2 → Fin 2 → Prop)
    (T : Fin ut → Fin 2 → Prop)
    (hunit : ∀ i, L.weights i = 1)
    (index : Fin n → Fin bt) (hXX : ∀ l, B (index l) 0 0)
    (N : Fin n → Matrix (Fin x) (Fin x) ℝ)
    (hN : ∀ l i j, IsAlgebraic ℚ (N l i j))
    (hblock : ∀ l i j,
      L.matrices (index l) (Fin.castAdd y i) (Fin.castAdd y j) = N l i j) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid n 0))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding (unitLanguage N hN).basis).toFinEncoding
      (numberFieldEncoding L.basis).toFinEncoding
      (fun g : {g : MixedCode // PlanarValid n 0 g} =>
        totalEvaluation (unitLanguage N hN).matricesK
          (unitLanguage N hN).unariesK
          (unitLanguage N hN).weightsK g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation L.matricesK
          (extendedUnaries L.unariesK (domains x y)) L.weightsK g.val) := by
  let R := unitLanguage N hN
  let selected : Fin n → Matrix (Fin x) (Fin x) L.field :=
    fun l i j => L.matricesK (index l) (Fin.castAdd y i) (Fin.castAdd y j)
  let first := R.presentationDescentStructuredFiniteQuery L.field L.basis
    selected (fun l : Fin 0 => l.elim0) (fun _ => 1)
    (fun l i j => hblock l i j) (fun l => l.elim0) (fun _ => rfl)
  let second := structuredFiniteQuery L.basis L.matricesK L.unariesK B T index hXX
  have hw : L.weightsK = fun _ => 1 := by
    funext i
    exact Subtype.ext (hunit i)
  simpa only [selected, hw] using second.comp first

/-- Singleton selected-block specialization of the costed family compiler. -/
def canonicalSingleStructuredFiniteQuery
    (L : RealLanguage (x+y) bt ut)
    (B : Fin bt → Fin 2 → Fin 2 → Prop)
    (T : Fin ut → Fin 2 → Prop)
    (hunit : ∀ i, L.weights i = 1)
    (selected : Fin bt) (hXX : B selected 0 0)
    (N : Matrix (Fin x) (Fin x) ℝ)
    (hN : ∀ i j, IsAlgebraic ℚ (N i j))
    (hblock : ∀ i j,
      L.matrices selected (Fin.castAdd y i) (Fin.castAdd y j) = N i j) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 0))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding (unitLanguage (fun _ : Fin 1 => N) (fun _ => hN)).basis).toFinEncoding
      (numberFieldEncoding L.basis).toFinEncoding
      (fun g : {g : MixedCode // PlanarValid 1 0 g} =>
        totalEvaluation
          (unitLanguage (fun _ : Fin 1 => N) (fun _ => hN)).matricesK
          (unitLanguage (fun _ : Fin 1 => N) (fun _ => hN)).unariesK
          (unitLanguage (fun _ : Fin 1 => N) (fun _ => hN)).weightsK g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation L.matricesK
          (extendedUnaries L.unariesK (domains x y)) L.weightsK g.val) :=
  canonicalStructuredFiniteQuery L B T hunit (fun _ => selected)
    (fun _ => hXX) (fun _ => N) (fun _ => hN) (fun _ => hblock)

end PlanarHom.TypedSideSourceAccess
