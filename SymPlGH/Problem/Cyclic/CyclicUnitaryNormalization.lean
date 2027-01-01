module

public import SymPlGH.Problem.FixedPowerExtension
public import SymPlGH.Problem.TwoSorted.TwoSortedCoefficientQueries
public import SymPlGH.Problem.TwoSorted.TwoSortedWordResidueEdgeScale
public import SymPlGH.Problem.Twin.TwinSplitGramCertificate
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exact unitary normalization of a cyclic interaction

The positive square root of the colour count lives in one fixed exact
overfield. Each edge is scaled by its inverse. The certified graphs
and unary words keep the same encoding, while the recovery program
uses a power of the fixed scalar for each edge occurrence.
-/

@[expose] public section

noncomputable section

namespace PlanarCounting.Statement.ExactFieldPresentation

open scoped Classical

/-- Adjoin the positive square root of a natural number to an exact
presentation, preserving the denotation of each old coefficient. -/
theorem exists_extension_positiveNatSqrt (F : ExactFieldPresentation) (q : ℕ) :
    ∃ (L : ExactFieldPresentation) (embed : F.K →ₐ[ℚ] L.K) (root : L.K),
      (∀ x, L.intoQbar (embed x) = F.intoQbar x) ∧
        L.complexEmbedding root = (Real.sqrt (q : ℝ) : ℂ) := by
  obtain ⟨L,embed,preserve,u,_,power,_⟩ := F.exists_fixed_powerExtension
    (by decide : 0 < 2) Nat.one_pos (fun _ : Unit => (q : F.K)) (fun _ : Unit => 1)
  have imageSquare : L.complexEmbedding (u ()) ^ 2 = (q : ℂ) := by
    rw [← map_pow,power (),map_natCast,map_natCast]
  have realSquare : (Real.sqrt (q : ℝ) : ℂ) ^ 2 = (q : ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg q),Complex.ofReal_natCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (imageSquare.trans realSquare.symm) with read | read
  · exact ⟨L,embed,u (),preserve,read⟩
  · exact ⟨L,embed,-u (),preserve,by rw [map_neg,read,neg_neg]⟩

end PlanarCounting.Statement.ExactFieldPresentation

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement (ghFieldAnswerToPublic ghPublicAnswerReader
  ghFieldAnswerToPublic_run ghPublicAnswerReader_run)
open SymPlGH SymPlGH.Bridge SymPlGH.Reduction.Exact
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} (R : ResiduePalette P)
  {L : ExactFieldPresentation} (embed : P.field.K →ₐ[ℚ] L.K) (root : L.K)

/-- Extend the unchanged marks and scale every edge by the inverse
square root. Only the interaction and its coefficient field change. -/
abbrev ResiduePalette.unitaryNormalized :
    ResiduePalette ((P.coefficientExtend embed.toRingHom).edgeScaled root⁻¹) :=
  (R.coefficientExtend embed.toRingHom).edgeScaled root⁻¹

/-- The identical plane multigraph and literal mark words form a legal
input before and after edge normalization. -/
def ResiduePalette.unitaryNormalizeEquiv :
    ResidueInput R ≃ ResidueInput (R.unitaryNormalized embed root) :=
  (R.coefficientEquiv embed).trans ((R.coefficientExtend embed.toRingHom).wordEdgeScaleEquiv root⁻¹)

/-- Unitary normalization keeps the graph of an instance. -/
@[simp] theorem ResiduePalette.unitaryNormalizeEquiv_graph (input : ResidueInput R) :
    (R.unitaryNormalizeEquiv embed root input).val.graph = input.val.graph := rfl

/-- Unitary normalization keeps the encoding of an instance. -/
@[simp] theorem ResiduePalette.unitaryNormalizeEquiv_encode (input : ResidueInput R) :
    (residueInputBits (R.unitaryNormalized embed root)).encode (R.unitaryNormalizeEquiv embed root input) =
      (residueInputBits R).encode input :=
  (((R.coefficientExtend embed.toRingHom).wordEdgeScaleEquiv_encode root⁻¹
    (R.coefficientEquiv embed input)).trans (R.coefficientEquiv_bits embed input))

private theorem hadamard_sqrtInv_mem_unitary (positive : 0 < q)
    (H : Matrix (Fin q) (Fin q) ℂ) (hadamard : H.IsHadamard) :
    (Real.sqrt (q : ℝ) : ℂ)⁻¹ • H ∈ unitary (Matrix (Fin q) (Fin q) ℂ) := by
  let ρ : ℂ := (Real.sqrt (q : ℝ) : ℂ)
  change ρ⁻¹ • H ∈ _
  have realRoot : star ρ = ρ := by simp [ρ]
  have starScale : star ρ⁻¹ = ρ⁻¹ := by
    change (starRingEnd ℂ) ρ⁻¹ = ρ⁻¹
    rw [map_inv₀]
    exact congrArg Inv.inv realRoot
  have square : ρ ^ 2 = (q : ℂ) := by
    dsimp only [ρ]
    rw [← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg q),Complex.ofReal_natCast]
  have live : ρ ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr positive)).ne'
  have scale : ρ⁻¹ * ρ⁻¹ * (Fintype.card (Fin q) : ℂ) = 1 := by
    rw [Fintype.card_fin,← square,← pow_two,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ live)]
  refine Unitary.mem_iff.mpr ⟨?_,?_⟩
  · rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_smul,starScale,Matrix.smul_mul,
      Matrix.mul_smul,hadamard.conjTranspose_mul,smul_smul,smul_smul,scale,one_smul]
  · rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_smul,starScale,Matrix.smul_mul,
      Matrix.mul_smul,hadamard.mul_conjTranspose,smul_smul,smul_smul,scale,one_smul]

/-- The actual complex block is the old block divided by the positive
square root of the colour count. -/
theorem cyclicNormalizedBlock_apply
    (preserve : ∀ x, L.intoQbar (embed x) = P.field.intoQbar x)
    (read : L.complexEmbedding root = (Real.sqrt (q : ℝ) : ℂ)) (i j : Fin q) :
    L.complexEmbedding (((P.coefficientExtend embed.toRingHom).edgeScaled root⁻¹).block i j) =
      P.field.complexEmbedding (P.block i j) / (Real.sqrt (q : ℝ) : ℂ) := by
  have denotation : L.complexEmbedding (embed (P.block i j)) =
      P.field.complexEmbedding (P.block i j) :=
    congrArg qbarComplexEmbedding (preserve (P.block i j))
  change L.complexEmbedding (root⁻¹ * embed (P.block i j)) = _
  rw [map_mul,map_inv₀,read,denotation,div_eq_mul_inv,mul_comm]

/-- The actual complex reading of the scaled interaction is unitary. -/
theorem cyclicNormalizedBlock_mem_unitary
    (positive : 0 < q)
    (hadamard : (show Matrix (Fin q) (Fin q) ℂ from
      fun i j => P.field.complexEmbedding (P.block i j)).IsHadamard)
    (preserve : ∀ x, L.intoQbar (embed x) = P.field.intoQbar x)
    (read : L.complexEmbedding root = (Real.sqrt (q : ℝ) : ℂ)) :
    (show Matrix (Fin q) (Fin q) ℂ from fun i j =>
      L.complexEmbedding (((P.coefficientExtend embed.toRingHom).edgeScaled root⁻¹).block i j))
      ∈ unitary (Matrix (Fin q) (Fin q) ℂ) := by
  let H : Matrix (Fin q) (Fin q) ℂ := fun i j => P.field.complexEmbedding (P.block i j)
  have scaled : (fun (i j : Fin q) =>
      L.complexEmbedding (((P.coefficientExtend embed.toRingHom).edgeScaled root⁻¹).block i j)) =
        (Real.sqrt (q : ℝ) : ℂ)⁻¹ • H := by
    funext i j
    rw [cyclicNormalizedBlock_apply embed root preserve read]
    change P.field.complexEmbedding (P.block i j) / (Real.sqrt (q : ℝ) : ℂ) =
      (Real.sqrt (q : ℝ) : ℂ)⁻¹ * P.field.complexEmbedding (P.block i j)
    rw [div_eq_mul_inv,mul_comm]
  rw [scaled]
  exact hadamard_sqrtInv_mem_unitary positive H hadamard

abbrev ValueBits_cyclicUnitaryNormalization (F : ExactFieldPresentation) : BitEncoding F.K :=
  valueBitEncoding F.toValueCodecPresentation

/-- The normalized word reduces to the original word, recovering the
scalar power in the fixed overfield. -/
def ResiduePalette.unitaryNormalizedToOriginalFiniteQuery :
    StructuredFiniteQuery (residueInputBits (R.unitaryNormalized embed root)) (residueInputBits R)
      (ValueBits_cyclicUnitaryNormalization L) (ValueBits_cyclicUnitaryNormalization P.field)
      (residueValue (R.unitaryNormalized embed root)) (residueValue R) :=
  ((residueCoefficientExtensionFiniteQuery embed R).recodeValues
    (ghFieldAnswerToPublic L) (ghPublicAnswerReader P.field)
    (ghFieldAnswerToPublic_run L) (ghPublicAnswerReader_run P.field)).comp
    ((R.coefficientExtend embed.toRingHom).edgeScaledToWordFiniteQuery root⁻¹)

/-- Query the unitary normalization and recover the exact value in
the original field by the inverse scaling and fixed rational retraction. -/
theorem ResiduePalette.exists_originalToUnitaryNormalizedFiniteQuery (live : root ≠ 0) :
    Nonempty (StructuredFiniteQuery (residueInputBits R) (residueInputBits (R.unitaryNormalized embed root))
      (ValueBits_cyclicUnitaryNormalization P.field) (ValueBits_cyclicUnitaryNormalization L)
      (residueValue R) (residueValue (R.unitaryNormalized embed root))) := by
  obtain ⟨extension⟩ := exists_residueCoefficientDescentFiniteQuery embed R
  exact ⟨((R.coefficientExtend embed.toRingHom).wordToEdgeScaledFiniteQuery root⁻¹ (inv_ne_zero live)).comp
    (extension.recodeValues (ghFieldAnswerToPublic P.field) (ghPublicAnswerReader L)
      (ghFieldAnswerToPublic_run P.field) (ghPublicAnswerReader_run L))⟩

/-- Closed local words have an exact unitary normalization over one
fixed overfield, with both costed query directions. -/
theorem ResiduePalette.exists_cyclicUnitaryNormalization
    (positive : 0 < q)
    (hadamard : (show Matrix (Fin q) (Fin q) ℂ from
      fun i j => P.field.complexEmbedding (P.block i j)).IsHadamard) :
    ∃ (L : ExactFieldPresentation) (embed : P.field.K →ₐ[ℚ] L.K) (root : L.K),
      (∀ x, L.intoQbar (embed x) = P.field.intoQbar x) ∧
      L.complexEmbedding root = (Real.sqrt (q : ℝ) : ℂ) ∧
      (show Matrix (Fin q) (Fin q) ℂ from fun i j =>
        L.complexEmbedding (((P.coefficientExtend embed.toRingHom).edgeScaled root⁻¹).block i j))
        ∈ unitary (Matrix (Fin q) (Fin q) ℂ) ∧
      Nonempty (StructuredFiniteQuery (residueInputBits R) (residueInputBits (R.unitaryNormalized embed root))
        (ValueBits_cyclicUnitaryNormalization P.field) (ValueBits_cyclicUnitaryNormalization L) (residueValue R) (residueValue (R.unitaryNormalized embed root))) ∧
      Nonempty (StructuredFiniteQuery (residueInputBits (R.unitaryNormalized embed root)) (residueInputBits R)
        (ValueBits_cyclicUnitaryNormalization L) (ValueBits_cyclicUnitaryNormalization P.field) (residueValue (R.unitaryNormalized embed root)) (residueValue R)) := by
  obtain ⟨E,φ,ρ,preserve,read⟩ := P.field.exists_extension_positiveNatSqrt q
  have live : ρ ≠ 0 := by
    intro zero
    rw [zero,map_zero] at read
    exact Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr positive)).ne' read.symm
  exact ⟨E,φ,ρ,preserve,read,cyclicNormalizedBlock_mem_unitary φ ρ positive hadamard preserve read,
    R.exists_originalToUnitaryNormalizedFiniteQuery φ ρ live,
    ⟨R.unitaryNormalizedToOriginalFiniteQuery φ ρ⟩⟩

end SymPlGH.TwoSorted
