module

public import SymPlGH.Evaluation.Odd.Typed.Cyclic
public import SymPlGH.Problem.Native.NativeControlFieldExtension

/-!
# Whole finite type of the typed actual class with extended coefficients

Lemma 15.6, read
with the coefficients of the palette embedded in a larger exact field (Theorem 15.20:
the record is read in a number field containing the original one, with the square root of `q` and the
algebraic coordinates of the datum).

Extending the coefficients keeps the graphs, marks and currents of the palette and maps every table
entrywise, so the theta data and the complex mirror of the palette pass to the extended palette
(`ThetaData.coefficientExtend`, `ComplexMirror.coefficientExtend`), every marked test of the extended
palette is the extension of an original one (`ResidueBoundaryGadget.finite_rays_coefficientExtend`),
and the typed actual class of the extended local palette of a cyclic presentation with finite raw type
has finitely many projective rays between any two typed words
(`typedPaletteFiniteType_coefficientExtend`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Typed

open SymPlGH.TwoSorted SymPlGH.Decision.Spaces Word
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted.FramedCyclicPresentation (localPalette)

section Transport

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {F : ExactFieldPresentation} (lift : P.field.K →+* F.K) (keep : ∀ z, F.complexEmbedding (lift z) = emb z)

include keep in
/-- **The theta data with extended coefficients**: the same period, the blocks read through the
extension. -/
def ThetaData.coefficientExtend (T : ThetaData R emb) :
    ThetaData (R.coefficientExtend lift) F.complexEmbedding where
  period := T.period
  positive := T.positive
  leftDiv := T.leftDiv
  rightDiv := T.rightDiv
  hadamard := by
    have h : (fun x y => F.complexEmbedding ((P.coefficientExtend lift).block x y)) =
        fun x y => emb (P.block x y) := by
      funext x y
      exact keep (P.block x y)
    rw [h]
    exact T.hadamard
  torsion x y := by
    change F.complexEmbedding (lift (P.block x y)) ^ T.period = 1
    rw [keep]
    exact T.torsion x y
  colours := T.colours

include keep in
/-- **The complex mirror with extended coefficients**: the mirror placement with the labels
renumbered, reading the same complex conjugates. -/
def ComplexMirror.coefficientExtend (M : ComplexMirror R emb) :
    ComplexMirror (R.coefficientExtend lift) F.complexEmbedding where
  placement := M.placement.coefficientExtend lift
  edge x y := by
    change F.complexEmbedding (lift (P.block x y) ^ (M.placement.period - 1)) =
      star (F.complexEmbedding (lift (P.block x y)))
    rw [← map_pow, keep, keep]
    exact M.edge x y
  left m x := by
    obtain ⟨m₀, rfl⟩ := (coefficientLeftLabel lift).surjective m
    change F.complexEmbedding ((P.coefficientExtend lift).leftFields.get
      (coefficientLeftLabel lift (M.placement.leftLabel ((coefficientLeftLabel lift).symm
        (coefficientLeftLabel lift m₀)))) x) = _
    rw [Equiv.symm_apply_apply, coefficientLeftLabel_get, coefficientLeftLabel_get, keep, keep]
    exact M.left m₀ x
  right m y := by
    obtain ⟨m₀, rfl⟩ := (coefficientRightLabel lift).surjective m
    change F.complexEmbedding ((P.coefficientExtend lift).rightFields.get
      (coefficientRightLabel lift (M.placement.rightLabel ((coefficientRightLabel lift).symm
        (coefficientRightLabel lift m₀)))) y) = _
    rw [Equiv.symm_apply_apply, coefficientRightLabel_get, coefficientRightLabel_get, keep, keep]
    exact M.right m₀ y

end Transport

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} {period : ℕ}

/-- **Lemma 15.6 with extended coefficients**: at a framed cyclic presentation with finite raw type, the
typed actual class of its local palette with the coefficients embedded in a larger exact field, read
by the complex embedding of that field, has finitely many projective rays between any two typed
words. -/
theorem typedPaletteFiniteType_coefficientExtend (C : FramedCyclicPresentation D period)
    (finite : C.HasFiniteRawType) {F : ExactFieldPresentation} (lift : D.presentation.field.K →+* F.K)
    (keep : ∀ z, F.complexEmbedding (lift z) = frameEmb D z)
    (X Y : Word (Letter ((localPalette D period).coefficientExtend lift))) :
    (actualRays F.complexEmbedding X Y).Finite := by
  rcases Nat.eq_zero_or_pos q with zero | positive
  · have := index_subsingleton_of_zero (R' := (localPalette D period).coefficientExtend lift) zero X
    have := index_subsingleton_of_zero (R' := (localPalette D period).coefficientExtend lift) zero Y
    exact matrix_rays_finite_of_subsingleton _
  · obtain ⟨M⟩ := exists_localComplexMirror C
    exact actualRays_finite F.complexEmbedding ((thetaData C positive).coefficientExtend lift keep)
      (M.coefficientExtend lift keep)
      (fun w => ResidueBoundaryGadget.finite_rays_coefficientExtend lift
        (C.finite_markedRays_of_rawType finite w)) X Y

end SymPlGH.Evaluation.Odd.Typed
