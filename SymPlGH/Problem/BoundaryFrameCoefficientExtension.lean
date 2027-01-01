module

public import SymPlGH.Core.ProjectiveCoefficientExtension
public import SymPlGH.Problem.Graph.GraphBinaryFramePropagation
public import SymPlGH.Problem.ConjugateClosedExtension

/-!
# The ordered frame in the original exact field

The conjugation calculation can use a finite exact overfield.
Every preserved boundary evaluation still lies in the original
field, where scalar proportionality can be recovered.
-/

@[expose] public section

noncomputable section

open PlanarCounting.Statement

/-- The field of an exact field presentation is a number field. -/
theorem PlanarCounting.Statement.ExactFieldPresentation.numberField (F : ExactFieldPresentation) : NumberField F.K := by
  let finite : FiniteDimensional ℚ F.K := Module.Finite.of_basis F.planarHomBasis
  exact {
    to_charZero := F.charZero
    to_finiteDimensional := by
      convert finite using 1
      exact congrArg (fun A : Algebra ℚ F.K => A.toModule) (Subsingleton.elim _ _) }

namespace SymPlGH

open PlanarHom PlanarHom.TwoTerminal SymPlGH.GHStatement SymPlGH
open scoped Classical Matrix

variable {C : Type} [Fintype C] [DecidableEq C] [Nonempty C]

/-- A finite table set with an exact binary frame has finitely many ordered boundary graph rays. -/
theorem finite_orderedBoundaryGraphRays_of_exactBinaryFrame
    (F : ExactFieldPresentation) (tables : Set (Matrix C C F.K)) (finite : tables.Finite)
    (binary : (projectiveRay F.K '' {A | PlanarBinaryGraphValue tables A}).Finite) (n : ℕ) :
    (projectiveRay F.K '' orderedBoundaryGraphValues tables n).Finite := by
  let L : ExactFieldPresentation := F.conjugateExtension
  let _ : NumberField L.K := L.numberField
  let inclusion : F.K →+* L.K := F.conjugateExtensionMap.toRingHom
  let conjugate : L.K →+* L.K := conjugateClosedExactFieldConj F.extensionConstants
  let extended := (fun A : Matrix C C F.K => A.map inclusion) '' tables
  have compatible (x : L.K) : L.complexEmbedding (conjugate x) = star (L.complexEmbedding x) :=
    conjugateClosedExactFieldConj_complex F.extensionConstants x
  have target := finite_orderedBoundaryGraphRays_of_binaryFrame extended (finite.image _)
    L.complexEmbedding conjugate compatible (finite_planarBinaryGraphRays_map inclusion tables binary) n
  apply finite_projectiveRays_of_coefficientMap inclusion
  apply target.subset
  rintro _ ⟨_,⟨f,⟨V,E,_,_,G,plane,W,labels,rfl⟩,rfl⟩,rfl⟩
  refine ⟨_,⟨V,E,inferInstance,inferInstance,G,plane,fun e => (W e).map inclusion,
    fun e => Set.mem_insert_of_mem _ (Or.inl ⟨W e,labels e,rfl⟩),?_⟩,rfl⟩
  funext pins
  simp only [Function.comp_apply,boundaryGraphValue,Finset.prod_const_one,one_mul,
    map_sum,map_prod,Matrix.map_apply]

end SymPlGH
