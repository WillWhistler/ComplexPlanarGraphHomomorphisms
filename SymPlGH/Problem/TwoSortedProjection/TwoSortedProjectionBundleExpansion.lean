module

public import SymPlGH.Problem.TwoSorted.TwoSortedGramGadgetOfficial
public import SymPlGH.Problem.GraphMatrix.GraphMatrixActiveIsolateCountProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixPlanarHomFieldMap
public import SymPlGH.Problem.TwoSorted.TwoSortedSelectedRowProjection
public import SymPlGH.Problem.BrownTypedNormPowerPlane
public import SymPlGH.Problem.TwoSorted.TwoSortedSwap

/-!
# Parallel bundle expansion of a two-label typed query

For a fixed positive order `k`, each conjugate-labelled edge becomes
`k−1` parallel occurrences of the base table. The ordinary-labelled
edge remains one occurrence. The exact value and planar drawing are
preserved by this fixed expansion.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators
open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.FiniteLabelWordLookupMachines

/-- Expand the second label into a parallel bundle and erase labels. -/
def expandConjugateBundleTypedEdges {n m : ℕ}
    (k : ℕ) (edges : List ((Fin n × Fin m) × Bool)) :
    List ((Fin n × Fin m) × Bool) :=
  edges.flatMap fun edge =>
    List.replicate (if edge.2 then k - 1 else 1) (edge.1, false)

/-- The bundle words of the two labels: one copy for label 0 and `k - 1` copies for label 1. -/
def conjugateBundleWord (k : ℕ) : Fin 2 → List (Fin 1)
  | 0 => [0]
  | 1 => List.replicate (k - 1) 0

/-- Expanding bundle words in the mixed code gives the mixed code of the bundle expansion. -/
theorem typedEdgesMixedCode_expandConjugateBundle
    {n m : ℕ} (k : ℕ)
    (edges : List ((Fin n × Fin m) × Bool)) :
    (typedEdgesMixedCode edges).expandBinaryWords
        (finTable (conjugateBundleWord k)) =
      typedEdgesMixedCode (expandConjugateBundleTypedEdges k edges) := by
  simp [typedEdgesMixedCode, MixedCode.expandBinaryWords,
    expandConjugateBundleTypedEdges, List.flatMap_map]
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro edge hedge
  rcases edge with ⟨⟨left, right⟩, label⟩
  cases label <;> simp [conjugateBundleWord, finTable, lookup]

/-- Bundle expansion keeps the graph plane. -/
theorem expandConjugateBundleTypedEdges_plane
    {n m : ℕ} (k : ℕ)
    (edges : List ((Fin n × Fin m) × Bool))
    (hplane : ((graphCodeOfTypedLabelledEdges edges).toGraph
      (graphCodeOfTypedLabelledEdges_valid edges)).IsPlane) :
    ((graphCodeOfTypedLabelledEdges
        (expandConjugateBundleTypedEdges k edges)).toGraph
      (graphCodeOfTypedLabelledEdges_valid
        (expandConjugateBundleTypedEdges k edges))).IsPlane := by
  have hsource := typedEdgesMixedCode_planarValid edges hplane
  have hexp := MixedCode.expandBinaryWords_planar
    (finTable (conjugateBundleWord k)) hsource
    (lookup_finTable_lt (conjugateBundleWord k))
  rw [typedEdgesMixedCode_expandConjugateBundle] at hexp
  let g := graphCodeOfTypedLabelledEdges
    (expandConjugateBundleTypedEdges k edges)
  have hordinary : g.toOrdinaryCode.toPlanarHomCode.PlanarValid := by
    rw [← typedEdgesMixedCode_underlying]
    exact hexp.2
  obtain ⟨hvalid, hp⟩ :=
    (g.toOrdinaryCode.toPlanarHomCode_planarValid_iff).mp hordinary
  have hcanonical :
      (g.toOrdinaryCode.toGraph
        (g.toOrdinaryCode_valid
          (graphCodeOfTypedLabelledEdges_valid
            (expandConjugateBundleTypedEdges k edges)))).IsPlane := by
    simpa only [Subsingleton.elim hvalid
      (g.toOrdinaryCode_valid
        (graphCodeOfTypedLabelledEdges_valid
          (expandConjugateBundleTypedEdges k edges)))] using hp
  exact (g.toOrdinaryCode_isPlane_iff
    (graphCodeOfTypedLabelledEdges_valid
      (expandConjugateBundleTypedEdges k edges))).mp hcanonical

/-- Applying the fixed parallel expansion to the four-slot Gram
replacement yields a plane graph for every checked plane source. -/
theorem gramTwoCentreRootBundle_plane
    (source : SymPlGH.Problem.GraphMatrix.Code)
    (hsource : source.toPlanarHomMultiGraph.Planar) (k : ℕ) :
    ((graphCodeOfTypedLabelledEdges
        (expandConjugateBundleTypedEdges k
          (gramTwoCentreTypedEdges source))).toGraph
      (graphCodeOfTypedLabelledEdges_valid
        (expandConjugateBundleTypedEdges k
          (gramTwoCentreTypedEdges source)))).IsPlane := by
  obtain ⟨hvalid, hplane⟩ :=
    gramTwoCentreGraphCode_plane source hsource
  apply expandConjugateBundleTypedEdges_plane k
    (gramTwoCentreTypedEdges source)
  simpa only [gramTwoCentreGraphCode,
    Subsingleton.elim hvalid
      (graphCodeOfTypedLabelledEdges_valid
        (gramTwoCentreTypedEdges source))] using hplane

/-- The bundled graph, with the private selected-row centres placed on
the left shore. Old source vertices remain on the right shore. -/
noncomputable def gramTwoCentreRootBundlePlaneInput
    (source : SymPlGH.Problem.GraphMatrix.Code)
    (hsource : source.toPlanarHomMultiGraph.Planar) (k : ℕ) :
    PlaneInput :=
  PlaneInput.swapShores (⟨graphCodeOfTypedLabelledEdges
      (expandConjugateBundleTypedEdges k
        (gramTwoCentreTypedEdges source)),
    ⟨graphCodeOfTypedLabelledEdges_valid _,
      gramTwoCentreRootBundle_plane source hsource k⟩⟩ : PlaneInput)

/-- Place one supplied left-shore mark at each private centre of the
root-order bundle query. -/
noncomputable def gramTwoCentreRootBundleMarkedInput
    {l r : ℕ} (P : Presentation r l)
    (mark : Fin P.leftFields.length)
    (source : SymPlGH.Problem.GraphMatrix.Code)
    (hsource : source.toPlanarHomMultiGraph.Planar) (k : ℕ) :
    FieldedInput P where
  graph := gramTwoCentreRootBundlePlaneInput source hsource k
  leftMarks := fun _ => [mark]
  rightMarks := fun _ => []

end SymPlGH.TwoSorted
