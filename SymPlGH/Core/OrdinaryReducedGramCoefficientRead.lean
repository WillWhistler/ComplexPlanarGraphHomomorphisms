module

public import SymPlGH.Core.OrdinaryReducedGramContraction
public import SymPlGH.Core.ProjectiveCoefficientExtension

/-!
# Exact-field reads of the complex reduced Grams

The field array stores the retained coordinate as a column.
The placed complex map uses it as a row, so the normalized
Gram is read with a transpose.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open Matrix
open scoped Classical BigOperators

variable {K A X : Type} [Field K]
  (embed : K →+* ℂ) (conjugate : K →+* K)
  (compatible : ∀ t, embed (conjugate t) = star (embed t))
include compatible in
/-- The embedding of the reduced Gram matrix is the reduced Gram matrix of the embedding. -/
theorem ordinaryReducedGram_map [Fintype A] (U : Matrix A X K) :
    (ordinaryReducedGram conjugate U).map embed =
      (((U.map embed)ᵀ) * ((U.map embed)ᵀ)ᴴ)ᵀ := by
  rw [ordinaryReducedGram,Matrix.map_mul,Matrix.transpose_mul,Matrix.transpose_transpose]
  congr 1
  ext x a
  exact compatible (U a x)

/-- Trace normalisation commutes with the embedding. -/
theorem ordinaryTraceNormalize_map [Fintype X] (G : Matrix X X K) :
    (ordinaryTraceNormalize G).map embed = ordinaryTraceNormalize (G.map embed) := by
  ext i j
  simp only [ordinaryTraceNormalize,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul,map_inv₀]
  simp only [Matrix.trace,Matrix.diag,Matrix.map_apply,map_sum]

include compatible in
/-- Applying `embed` to the normalized reduced Gram matrix of `U` gives the transpose of the
    trace-normalized matrix `Vᵀ (Vᵀ)ᴴ`, where `V = U.map embed`. -/
theorem normalizedOrdinaryReducedGram_map [Fintype A] [Fintype X] (U : Matrix A X K) :
    ((normalizedOrdinaryReducedGram conjugate U).map embed)ᵀ =
      ordinaryTraceNormalize (((U.map embed)ᵀ) * ((U.map embed)ᵀ)ᴴ) := by
  change ((ordinaryTraceNormalize (ordinaryReducedGram conjugate U)).map embed)ᵀ = _
  rw [ordinaryTraceNormalize_map,ordinaryReducedGram_map embed conjugate compatible]
  unfold ordinaryTraceNormalize
  rw [Matrix.transpose_smul,Matrix.trace_transpose,Matrix.transpose_transpose]

/-- Read a column-indexed Gram on the selected coordinates of the
row-indexed complex chart. -/
def ordinaryGramRead {Y : Type} (coordinates : Y → X) (G : Matrix X X K) : Matrix Y Y ℂ :=
  ((G.map embed)ᵀ).submatrix coordinates coordinates


/-- Projective finiteness is preserved by extension of the
coefficient field at the same ordered coordinate set. -/
theorem finite_projectiveRays_coefficientMap {L : Type} [Field L]
    (inclusion : K →+* L) (values : Set (X → K))
    (finite : (projectiveRay K '' values).Finite) :
    (projectiveRay L '' ((fun f : X → K => inclusion ∘ f) '' values)).Finite := by
  let lift (ray : Submodule K (X → K)) :=
    Submodule.span L ((fun f : X → K => inclusion ∘ f) '' (ray : Set (X → K)))
  apply (finite.image lift).subset
  rintro _ ⟨_,⟨f,hf,rfl⟩,rfl⟩
  exact ⟨projectiveRay K f,⟨f,hf,rfl⟩,span_coefficientMap_ray inclusion f⟩

end SymPlGH
