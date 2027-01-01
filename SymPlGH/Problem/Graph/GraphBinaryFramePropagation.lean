module

public import SymPlGH.Problem.ConnectedTreeContour
public import SymPlGH.Problem.Graph.GraphConjugateTables
public import SymPlGH.Problem.Binary.BinaryFrameWithEquality
public import SymPlGH.Problem.Binary.BinaryFrameCoefficientEmbedding
public import SymPlGH.Core.Finite.FinitePowerTableCalibration

/-!
# Propagating a finite binary graph frame

Structural equality permits the tree contour contraction. Conjugation
uses positive parallel bundles of the original labels. With both
resources, a finite binary frame bounds the actual tensors at every
specified ordered boundary.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.TwoTerminal SymPlGH
open scoped Classical Matrix

variable {C K : Type} [Fintype C] [Field K]

/-- Every table of the label set is a planar binary graph value. -/
theorem PlanarBinaryGraphValue.of_label (tables : Set (Matrix C C K))
    (A : Matrix C C K) (label : A ∈ tables) : PlanarBinaryGraphValue tables A := by
  refine ⟨Empty,PUnit,inferInstance,inferInstance,TwoTerminal.singleEdge,
    TwoTerminal.StripDrawing.singleEdge_planarEdgeGadget,fun _ => A,fun _ => label,1,?_⟩
  rw [Units.val_one,one_smul,coloredSignature_const,signature_singleEdge]

/-- A table in the binary frame has torsion ratios. -/
theorem hasTorsionRatios_of_binaryFrame
    (tables : Set (Matrix C C K))
    (finite : (projectiveRay K '' {A | PlanarBinaryGraphValue tables A}).Finite)
    (A : Matrix C C K) (actual : PlanarBinaryGraphValue tables A) :
    HasTorsionRatios (fun p : C × C => A p.1 p.2) := by
  let values : Set ((C × C) → K) :=
    {f | PlanarBinaryGraphValue tables (Matrix.of fun i j => f (i,j))}
  have frame : (projectiveRay K '' values).Finite := by
    apply (finite_projectiveRay_image K (matrixFromEntries.symm.toLinearMap) _ finite).subset
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨f,⟨Matrix.of fun i j => f (i,j),hf,rfl⟩,rfl⟩
  intro x y hx hy
  exact isOfFinOrder_iff_pow_eq_one.mpr
    (finite_power_tables_nonzero_entry_ratio_has_finite_order values frame
      (fun p : C × C => A p.1 p.2) id 1 one_pos
      (fun k p => A p.1 p.2 ^ (k+1))
      (fun k => actual.pointwise_pow (k+1) (Nat.succ_pos k))
      (fun k a => by rw [mul_one]; rfl) hx hy)

/-- Finite projective binary type bounds all ordered boundaries,
including after adjoining structural equality and conjugation. -/
theorem finite_orderedBoundaryGraphRays_of_binaryFrame
    [DecidableEq C] [Nonempty C] [NumberField K]
    (tables : Set (Matrix C C K)) (finite : tables.Finite)
    (embed : K →+* ℂ) (conjugate : K →+* K)
    (compatible : ∀ x, embed (conjugate x) = star (embed x))
    (binary : (projectiveRay K '' {A | PlanarBinaryGraphValue tables A}).Finite)
    (n : ℕ) :
    (projectiveRay K '' orderedBoundaryGraphValues
      (insert 1 (conjugateGraphTables conjugate tables)) n).Finite := by
  let all := insert 1 (conjugateGraphTables conjugate tables)
  have allFinite : all.Finite := (finite.union (finite.image _)).insert _
  have involutive : Function.Involutive conjugate := by
    intro x
    apply embed.injective
    simp [compatible]
  have closed (A : Matrix C C K) (mem : A ∈ all) : A.map conjugate ∈ all := by
    rcases Set.mem_insert_iff.mp mem with rfl | actual
    · have idMap : (1 : Matrix C C K).map conjugate = 1 := by
        ext i j
        by_cases same : i = j <;> simp [Matrix.one_apply,same]
      rw [idMap]
      exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (conjugateGraphTables_contains_conjugates
        conjugate involutive tables A actual)
  have ratios (A : Matrix C C K) (mem : A ∈ tables) :
      HasTorsionRatios (fun p : C × C => A p.1 p.2) :=
    hasTorsionRatios_of_binaryFrame tables binary A (.of_label tables A mem)
  have allBinary : (projectiveRay K '' {A | PlanarBinaryGraphValue all A}).Finite :=
    finite_planarBinaryGraphRays_insert_equality _ (Classical.choice inferInstance)
      (finite_conjugateGraphBinaryRays embed conjugate compatible tables ratios binary)
  exact finite_orderedBoundaryGraphRays_of_closedAssemblies all allFinite
    embed conjugate compatible closed allBinary (graphPrimitiveNorms conjugate all)
    (finite_graphPrimitiveNorms conjugate all allFinite)
    (closedPlaneGraphValue_normAssembly_of_connectedContours conjugate all
      (connected_tree_contour_existence conjugate all (Set.mem_insert _ _))) n

end SymPlGH
