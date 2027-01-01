module

public import SymPlGH.Problem.Actual.ActualBinaryGraphOperations
public import SymPlGH.Problem.Binary.BinaryFiniteType
/-!
# Binary graph frames in the coefficient embedding

Each transported actual graph has the same edge occurrences.
Projective scaling over the complex numbers leaves its ray equal
to the ray of an evaluation in the original coefficient field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom.TwoTerminal SymPlGH
open scoped Classical Matrix

variable {C K : Type} [Fintype C] [Field K]

omit [Fintype C] in
private theorem span_map_projectiveRay {L : Type} [Field L] (embed : K →+* L) (A : Matrix C C K) :
    Submodule.span L ((fun B : Matrix C C K => B.map embed) ''
      (projectiveRay K A : Set (Matrix C C K))) = projectiveRay L (A.map embed) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨B,hB,rfl⟩
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hB
    have eq : (c • A).map embed = embed c • A.map embed := by
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
    change (c • A).map embed ∈ projectiveRay L (A.map embed)
    rw [eq]
    exact (projectiveRay L (A.map embed)).smul_mem _
      (Submodule.subset_span (Set.mem_singleton _))
  · apply Submodule.span_le.mpr
    intro B hB
    rw [Set.mem_singleton_iff.mp hB]
    exact Submodule.subset_span ⟨A,Submodule.subset_span (Set.mem_singleton _),rfl⟩

/-- Extension of the coefficient field preserves finiteness of
actual binary projective frames at the same exposed colour domain. -/
theorem finite_planarBinaryGraphRays_map {L : Type} [Field L]
    (embed : K →+* L) (palette : Set (Matrix C C K))
    (source : (projectiveRay K '' {A | PlanarBinaryGraphValue palette A}).Finite) :
    (projectiveRay L '' {B | PlanarBinaryGraphValue
      ((fun W : Matrix C C K => W.map embed) '' palette) B}).Finite := by
  let lift (ray : Submodule K (Matrix C C K)) :=
    Submodule.span L ((fun B : Matrix C C K => B.map embed) '' (ray : Set (Matrix C C K)))
  apply (source.image lift).subset
  rintro _ ⟨_,⟨V,E,_,_,G,hG,Z,hZ,c,rfl⟩,rfl⟩
  choose W hW hmap using hZ
  let A := coloredSignature G W (fun _ => 1)
  have actual : PlanarBinaryGraphValue palette A :=
    ⟨V,E,inferInstance,inferInstance,G,hG,W,hW,1,by simp [A]⟩
  have mapped : A.map embed = coloredSignature G Z (fun _ => 1) := by
    ext i j
    change embed (coloredSignature G W (fun _ => 1) i j) = _
    rw [map_coloredSignature]
    have labels (e : E) (i j : C) : embed (W e i j) = Z e i j :=
      congrArg (fun M : Matrix C C L => M i j) (hmap e)
    simp only [labels, map_one]
  refine ⟨projectiveRay K A,⟨A,actual,rfl⟩,?_⟩
  rw [projectiveRay_smul_nonzero L _ c.ne_zero]
  change Submodule.span L ((fun B : Matrix C C K => B.map embed) ''
      (projectiveRay K A : Set (Matrix C C K))) = _
  rw [span_map_projectiveRay, mapped]

/-- The complex embedding preserves finiteness of the binary frame. -/
theorem finite_complexPlanarBinaryGraphRays_of_source
    (embed : K →+* ℂ) (palette : Set (Matrix C C K))
    (source : (projectiveRay K '' {A | PlanarBinaryGraphValue palette A}).Finite) :
    (projectiveRay ℂ '' {B | PlanarBinaryGraphValue
      ((fun W : Matrix C C K => W.map embed) '' palette) B}).Finite :=
  finite_planarBinaryGraphRays_map embed palette source

/-- Assemble a matrix from a table keyed by pairs of indices. -/
def matrixFromEntries : (C × C → K) ≃ₗ[K] Matrix C C K where
  toFun f := Matrix.of (fun i j => f (i,j))
  invFun A p := A p.1 p.2
  left_inv f := by funext ⟨i,j⟩; rfl
  right_inv A := by ext; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end SymPlGH
