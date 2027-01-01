module

public import SymPlGH.Problem.Twin.TwinSplitGramCertificate
public import SymPlGH.Problem.Planar.PlanarHomFieldPresentation
public import SymPlGH.Problem.HolantDrawnCompile

/-!
# The real subfield of an exact field presentation

The elements of an exact field whose complex realization is real form a
subfield (`realSubfield`); its realization in `ℝ` is an injective ring map
(`realize`). A palette with entries in this subfield is a presentation
(`realPresentation`) whose value can be read back from the exact field by a
polynomial-time program through a rational-linear left inverse of the
inclusion (`realRecode`, `realRecode_run`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Real

open SymPlGH.Statement SymPlGH.Complexity.Structured PlanarCounting.Statement SymPlGH.Bridge
open scoped ComplexConjugate

variable (F : ExactFieldPresentation)

/-- **The real subfield**: the elements with real complex realization. -/
def realSubfield : Subfield F.K where
  carrier := {x | (F.complexEmbedding x).im = 0}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, map_mul, Complex.mul_im] at hx hy ⊢
    rw [hx, hy]; ring
  one_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, map_add, Complex.add_im] at hx hy ⊢
    rw [hx, hy]; ring
  zero_mem' := by simp
  neg_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq, map_neg, Complex.neg_im] at hx ⊢
    rw [hx]; ring
  inv_mem' x hx := by
    simp only [Set.mem_ofPred_eq, map_inv₀, Complex.inv_im] at hx ⊢
    rw [hx]; simp

/-- The real subfield of an exact field presentation has characteristic zero. -/
instance realSubfield_charZero : CharZero (realSubfield F) :=
  have : CharZero F.K := charZero_of_injective_algebraMap (algebraMap ℚ F.K).injective
  RingHom.charZero (realSubfield F).subtype

/-- The inclusion of the real subfield as a rational-linear map. -/
def realVal : realSubfield F →ₗ[ℚ] F.K where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' q x := by
    show ((q • x : realSubfield F) : F.K) = q • (x : F.K)
    rw [Algebra.smul_def q (x : F.K), Algebra.smul_def q x, eq_ratCast (algebraMap ℚ F.K),
      eq_ratCast (algebraMap ℚ (realSubfield F))]
    simp

/-- The real subfield inclusion is injective. -/
theorem realVal_injective : Function.Injective (realVal F) := Subtype.val_injective

/-- The realization of the real subfield in `ℝ`. -/
def realize : realSubfield F →+* ℝ where
  toFun x := (F.complexEmbedding x).re
  map_one' := by simp
  map_mul' x y := by
    have hx : (F.complexEmbedding x).im = 0 := x.property
    have hy : (F.complexEmbedding y).im = 0 := y.property
    show (F.complexEmbedding (x * y : F.K)).re = _
    rw [map_mul, Complex.mul_re, hx, hy]; ring
  map_zero' := by simp
  map_add' x y := by
    show (F.complexEmbedding (x + y : F.K)).re = _
    rw [map_add, Complex.add_re]

/-- An element of the real subfield, realized as a real number, has the field's complex embedding. -/
theorem realize_complex (x : realSubfield F) : ((realize F x : ℝ) : ℂ) = F.complexEmbedding x := by
  apply Complex.ext
  · simp [realize]
  · simp only [Complex.ofReal_im]
    exact x.property.symm

/-- The realisation map of a real presentation is injective. -/
theorem realize_injective : Function.Injective (realize F) := by
  intro x y h
  apply Subtype.ext
  apply F.complexEmbedding_injective
  rw [← realize_complex, ← realize_complex, h]

/-- `realSubfield F` is finite-dimensional over `ℚ`. -/
instance realSubfield_finiteDimensional : FiniteDimensional ℚ (realSubfield F) := by
  have : FiniteDimensional ℚ F.K := LinearEquiv.finiteDimensional F.coordinates.symm
  exact Module.Finite.of_injective (realVal F) (realVal_injective F)

/-- **The presentation of a palette over the real subfield.** -/
def realPresentation {d : ℕ} (pal : Palette (realSubfield F) d) : Presentation d where
  K := realSubfield F
  algebra := inferInstance
  dimension := Module.finrank ℚ (realSubfield F)
  coordinates := (Module.finBasis ℚ (realSubfield F)).equivFun
  intoQbar := F.intoQbar.comp (realSubfield F).subtype
  palette := pal

/-- The inclusion of the real subfield, as a map out of the presentation's field. -/
def realInclusion {d : ℕ} (pal : Palette (realSubfield F) d) : (realPresentation F pal).K →+* F.K :=
  (realSubfield F).subtype

/-- A rational-linear left inverse of the inclusion. -/
def realRetraction : F.K →ₗ[ℚ] realSubfield F :=
  Classical.choose (LinearMap.exists_leftInverse_of_injective (realVal F)
    (by rw [LinearMap.ker_eq_bot]; exact realVal_injective F))

/-- The real retraction fixes real elements. -/
theorem realRetraction_val (x : realSubfield F) : realRetraction F x = x := by
  have := Classical.choose_spec (LinearMap.exists_leftInverse_of_injective (realVal F)
    (by rw [LinearMap.ker_eq_bot]; exact realVal_injective F))
  exact LinearMap.congr_fun this x

/-- **The recode program** from the exact field to the real presentation. -/
def realRecode {d : ℕ} (pal : Palette (realSubfield F) d) :
    Program F.K (realPresentation F pal).K (PlanarHom.Complexity.numberFieldEncoding F.planarHomBasis).toFinEncoding
      (valueBitEncoding (realPresentation F pal)) :=
  (presentation_value_encoding_adapters (realPresentation F pal)).toStatementProgram.comp
    ((PlanarHomFieldAnswerRecode.source_to_presentation_bits F.planarHomBasis (realPresentation F pal)
      (realRetraction F)).toLocalProgram (realPresentation F pal).bitEncoding (fun _ => rfl))

/-- Recoding the real inclusion of an element of the real presentation returns the element. -/
theorem realRecode_run {d : ℕ} (pal : Palette (realSubfield F) d) (x : (realPresentation F pal).K) :
    (realRecode F pal).run (realInclusion F pal x) = x := by
  simp [realRecode, ValueEncodingAdapters.toStatementProgram]
  exact (PlanarHom.Complexity.FP.toLocalProgram_run _ _ _ _).trans (by exact realRetraction_val F x)

end SymPlGH.Real
