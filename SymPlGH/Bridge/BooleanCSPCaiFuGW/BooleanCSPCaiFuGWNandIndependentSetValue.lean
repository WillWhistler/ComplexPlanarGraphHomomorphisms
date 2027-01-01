module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWNandPositiveGadgetObstruction
public import SymPlGH.Problem.GraphMatrix.GraphMatrixThreeColourLeafSemantics
public import SymPlGH.Problem.GraphMatrix.GraphMatrixNaturalCastHardness

/-!
# The concrete degree-three/four NAND model counts independent sets

The right NAND row is the indicator that its two endpoint spins are not
both selected. Reverse incidence makes the physical left EQ rows graph
vertices and the right NAND rows ordered graph edges. The exact value is
therefore the number of independent vertex sets, with loops, parallel
edges, and isolated vertices handled by the checked graph code.

This is a semantic identification, not a hardness proof for planar
degree-three/four graph inputs.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.GraphMatrix

/-- The matrix used by the bounded-degree model is literally the
natural independent-set NAND matrix embedded in rational weights. -/
theorem caiFuGWNandMatrix_eq_independentSetNAND :
    caiFuSymmetricBinaryMatrix (1 : ℚ) 1 0 =
      (fun first second =>
        (independentSetNAND first second : ℚ)) := by
  funext first second
  fin_cases first <;> fin_cases second <;>
    norm_num [caiFuSymmetricBinaryMatrix, independentSetNAND]

/-- The presentation of the single binary NAND palette. -/
noncomputable abbrev caiFuGWNandSinglePresentation : Presentation 2 :=
  caiFuGWBinarySinglePresentation
    caiFuNandRationalClassPresentation
    (caiFuSymmetricBinaryMatrix (1 : ℚ) 1 0)

/-- Erase the geometry from the certified degree-three/four source and
view its exact numeric incidence as a checked one-binary graph code. -/
noncomputable def caiFuGWNandDegree34GraphCode
    (input : CaiFuGWBinaryDegree34Source
      caiFuGWNandSinglePresentation) : Code := by
  refine ⟨input.val.val.1, ?_⟩
  have hwell := input.val.property.wellFormed
  simpa only [caiFuGWNandSinglePresentation,
    caiFuGWBinarySingle_language, matrixLanguage_family]
    using hwell

/-- The numeric CSP value of the physical NAND source is exactly the
rational image of its graph-code independent-set value. -/
theorem caiFuGWNandDegree34_value_eq_graphValue
    (input : CaiFuGWBinaryDegree34Source
      caiFuGWNandSinglePresentation) :
    fixedLanguageRawPlanarIncidenceCSPValue
        caiFuGWNandSinglePresentation
        (languageOfList
          caiFuGWNandSinglePresentation.palette.right)
        input.val =
      ((value independentSetNAND
        (caiFuGWNandDegree34GraphCode input) : ℕ) : ℚ) := by
  have hlanguage :
      languageOfList caiFuGWNandSinglePresentation.palette.right =
        matrixLanguage (caiFuSymmetricBinaryMatrix (1 : ℚ) 1 0) :=
    caiFuGWBinarySingle_language caiFuNandRationalClassPresentation _
  calc
    _ = value (caiFuSymmetricBinaryMatrix (1 : ℚ) 1 0)
        (caiFuGWNandDegree34GraphCode input) := by
      unfold fixedLanguageRawPlanarIncidenceCSPValue value
      simp only [hlanguage]
      rfl
    _ = _ := by
      rw [caiFuGWNandMatrix_eq_independentSetNAND]
      exact value_natural_cast caiFuNandRationalClassPresentation
        independentSetNAND (caiFuGWNandDegree34GraphCode input)

/-- Exact independent-set interpretation of the encoded source value. -/
theorem caiFuGWNandDegree34_value_eq_independentSets
    (input : CaiFuGWBinaryDegree34Source
      caiFuGWNandSinglePresentation) :
    fixedLanguageRawPlanarIncidenceCSPValue
        caiFuGWNandSinglePresentation
        (languageOfList
          caiFuGWNandSinglePresentation.palette.right)
        input.val =
      (Nat.card {selected : Finset
          (Fin (caiFuGWNandDegree34GraphCode input).val.variableCount) //
        GraphIndependent
          (edgesOfCode (caiFuGWNandDegree34GraphCode input))
          selected} : ℚ) := by
  rw [caiFuGWNandDegree34_value_eq_graphValue]
  rw [← ofEdges_edgesOfCode
    (caiFuGWNandDegree34GraphCode input)]
  rw [independentSetNAND_value_eq_card]
  change (Nat.card {selected : Finset
      (Fin (caiFuGWNandDegree34GraphCode input).val.variableCount) //
    GraphIndependent
      (edgesOfCode (caiFuGWNandDegree34GraphCode input)) selected} : ℚ) = _
  rw [ofEdges_edgesOfCode (caiFuGWNandDegree34GraphCode input)]

/-- A vertex cover of an ordered edge list, permitting repeated edges
and loops. -/
def GraphVertexCover {n : ℕ}
    (edges : List (Fin n × Fin n))
    (cover : Finset (Fin n)) : Prop :=
  ∀ edge ∈ edges, edge.1 ∈ cover ∨ edge.2 ∈ cover

/-- Complementing vertex membership exchanges NAND independent sets
with OR vertex covers on exactly the same edge occurrences. -/
theorem graphIndependent_iff_complement_vertexCover
    {n : ℕ} (edges : List (Fin n × Fin n))
    (selected : Finset (Fin n)) :
    GraphIndependent edges selected ↔
      GraphVertexCover edges (Finset.univ \ selected) := by
  classical
  simp only [GraphIndependent, GraphVertexCover,
    Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · intro h edge hedge
    exact not_and_or.mp (h edge hedge)
  · intro h edge hedge
    exact not_and_or.mpr (h edge hedge)

/-- Complement is a cardinality-preserving bijection from independent
sets to vertex covers. -/
theorem graphIndependent_card_eq_vertexCover_card
    {n : ℕ} (edges : List (Fin n × Fin n)) :
    Nat.card {selected : Finset (Fin n) //
      GraphIndependent edges selected} =
      Nat.card {cover : Finset (Fin n) //
        GraphVertexCover edges cover} := by
  classical
  let complement : Finset (Fin n) → Finset (Fin n) :=
    fun set => Finset.univ \ set
  have hinvolutive (set : Finset (Fin n)) :
      complement (complement set) = set := by
    ext vertex
    simp [complement]
  let equiv :
      {selected : Finset (Fin n) // GraphIndependent edges selected} ≃
      {cover : Finset (Fin n) // GraphVertexCover edges cover} :=
    { toFun := fun selected =>
        ⟨complement selected.1,
          (graphIndependent_iff_complement_vertexCover
            edges selected.1).mp selected.2⟩
      invFun := fun cover =>
        ⟨complement cover.1, by
          apply (graphIndependent_iff_complement_vertexCover
            edges (complement cover.1)).mpr
          change GraphVertexCover edges
            (complement (complement cover.1))
          simpa only [hinvolutive] using cover.2⟩
      left_inv := by
        intro selected
        apply Subtype.ext
        exact hinvolutive selected.1
      right_inv := by
        intro cover
        apply Subtype.ext
        exact hinvolutive cover.1 }
  exact Nat.card_congr equiv

end SymPlGH.Bridge
