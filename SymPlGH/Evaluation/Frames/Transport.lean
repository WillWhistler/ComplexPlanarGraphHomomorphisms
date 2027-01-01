module

public import SymPlGH.Evaluation.Frames.Diagonal
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Transport of ranges and the curl

See Section 13 for the transport of ranges and for the curls with the COPY cup, which become `I`; here
in coordinates.

**Transport of ranges.** `h : X ⊗ A → B ⊗ X` is a unitary with
`h (x ⊗ η_A) = η_B ⊗ x` and `P` an orthogonal projection fixing `η_A`. Put
`Z = h (I ⊗ P) h*` and let `P'` be the normalized partial trace of `Z` over
`X`. Then `P'` is a positive contraction fixing `η_B`; when its positive
powers lie on finitely many rays it is a projection, `Z = P' ⊗ I`, and `P`,
`P'` have the same rank. If `A = B` and `h (ξ ⊗ a) = a ⊗ ξ` for one nonzero
`ξ`, then `P' = P`. The finite-type hypothesis is exactly the powers of
`P'` (`FinitePowerRays`).

**Curl.** Write `R (e_i ⊗ x) = ∑_j M_{ij} x ⊗ e_j`. If `R Δ = Δ` (the
diagonal lemma) and `M_{ij} M_{kj} = [i = k] M_{ij}` (naturality for the
product on the first strand), the right curl `∑_j M_{ij} e_j` is `e_i`.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Frames

open Matrix
open scoped Matrix Kronecker ComplexOrder

set_option linter.unusedSectionVars false

section PartialTrace

variable {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]

/-- The partial trace over the second leg. -/
def partialTraceRight (Z : Matrix (B × X) (B × X) ℂ) : Matrix B B ℂ :=
  fun b b' => ∑ x, Z (b, x) (b', x)

/-- The inclusion `b ↦ b ⊗ e_x`. -/
def legInclusion (B : Type) [DecidableEq B] (x : X) : Matrix (B × X) B ℂ :=
  fun bx b => if bx = (b, x) then 1 else 0

/-- Compressing a matrix on `B × X` by the leg inclusion at `x` gives the block at `x`. -/
theorem legInclusion_compress (Z : Matrix (B × X) (B × X) ℂ) (x : X) :
    (legInclusion B x)ᴴ * Z * legInclusion B x = fun b b' => Z (b, x) (b', x) := by
  ext b b'
  simp only [Matrix.mul_apply, conjTranspose_apply, legInclusion, apply_ite star,
    star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- The right partial trace is the sum of the compressions by the leg inclusions. -/
theorem partialTraceRight_eq_sum (Z : Matrix (B × X) (B × X) ℂ) :
    partialTraceRight Z = ∑ x : X, (legInclusion B x)ᴴ * Z * legInclusion B x := by
  ext b b'
  rw [Matrix.sum_apply]
  simp only [legInclusion_compress, partialTraceRight]

omit [DecidableEq X] [DecidableEq B] in
/-- The trace of the right partial trace is the trace. -/
theorem trace_partialTraceRight (Z : Matrix (B × X) (B × X) ℂ) :
    trace (partialTraceRight Z) = trace Z := by
  simp only [trace, diag, partialTraceRight, Fintype.sum_prod_type]

/-- The trace of `Z * (Q ⊗ₖ 1)` is the trace of the right partial trace of `Z` times `Q`. -/
theorem trace_mul_kronecker_one (Z : Matrix (B × X) (B × X) ℂ) (Q : Matrix B B ℂ) :
    trace (Z * (Q ⊗ₖ (1 : Matrix X X ℂ))) = trace (partialTraceRight Z * Q) := by
  simp only [trace, diag, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    partialTraceRight, mul_ite, mul_one, mul_zero, Finset.sum_mul]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

/-- The right partial trace of a positive semidefinite matrix is positive semidefinite. -/
theorem partialTraceRight_posSemidef {Z : Matrix (B × X) (B × X) ℂ} (psd : Z.PosSemidef) :
    (partialTraceRight Z).PosSemidef := by
  rw [partialTraceRight_eq_sum]
  exact posSemidef_sum _ fun x _ => psd.conjTranspose_mul_mul_same _

/-- The right partial trace applied to a vector, entrywise. -/
theorem partialTraceRight_mulVec_tensor (Z : Matrix (B × X) (B × X) ℂ) (η : B → ℂ) (b : B) :
    (partialTraceRight Z *ᵥ η) b = ∑ x, (Z *ᵥ tensorVec η (Pi.single x 1)) (b, x) := by
  simp only [mulVec, dotProduct, partialTraceRight, tensorVec, Fintype.sum_prod_type,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_mul]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
  exact Finset.sum_comm

end PartialTrace

section Transport

variable {X A B : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] [Fintype B]
  [DecidableEq B]

/-- The hypotheses of the transport of ranges (Section 13). -/
structure RangeTransport (h : Matrix (B × X) (X × A) ℂ) (ηA : A → ℂ) (ηB : B → ℂ)
    (P : Matrix A A ℂ) : Prop where
  unitaryLeft : hᴴ * h = 1
  unitaryRight : h * hᴴ = 1
  anchor : ∀ x, h *ᵥ tensorVec x ηA = tensorVec ηB x
  projection : IsOrthProjection P
  fixed : P *ᵥ ηA = ηA

/-- `Z = h (I ⊗ P) h*`. -/
def transportedRange (h : Matrix (B × X) (X × A) ℂ) (P : Matrix A A ℂ) : Matrix (B × X) (B × X) ℂ :=
  h * ((1 : Matrix X X ℂ) ⊗ₖ P) * hᴴ

/-- `P' = (id ⊗ tr_X) Z`, with the normalized trace. -/
noncomputable def transportedProjection (h : Matrix (B × X) (X × A) ℂ) (P : Matrix A A ℂ) :
    Matrix B B ℂ :=
  ((Fintype.card X : ℂ)⁻¹) • partialTraceRight (transportedRange h P)

variable {h : Matrix (B × X) (X × A) ℂ} {ηA : A → ℂ} {ηB : B → ℂ} {P : Matrix A A ℂ}

namespace RangeTransport

variable (T : RangeTransport h ηA ηB P)
include T

/-- The transported range is an orthogonal projection. -/
theorem range_isOrthProjection : IsOrthProjection (transportedRange h P) := by
  have kp : IsOrthProjection ((1 : Matrix X X ℂ) ⊗ₖ P) := IsOrthProjection.one.kronecker T.projection
  refine ⟨?_, ?_⟩
  · unfold transportedRange
    calc h * ((1 : Matrix X X ℂ) ⊗ₖ P) * hᴴ * (h * ((1 : Matrix X X ℂ) ⊗ₖ P) * hᴴ) =
        h * (((1 : Matrix X X ℂ) ⊗ₖ P) * (hᴴ * h) * ((1 : Matrix X X ℂ) ⊗ₖ P)) * hᴴ := by
          simp only [Matrix.mul_assoc]
      _ = h * ((1 : Matrix X X ℂ) ⊗ₖ P) * hᴴ := by rw [T.unitaryLeft, Matrix.mul_one, kp.idempotent, Matrix.mul_assoc]
  · unfold transportedRange
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, kp.hermitian,
      Matrix.mul_assoc]

/-- The adjoint transport sends the tensor of the anchor `ηB` with `x` to the tensor of `x` with
    `ηA`. -/
theorem adjoint_anchor (x : X → ℂ) : hᴴ *ᵥ tensorVec ηB x = tensorVec x ηA := by
  rw [← T.anchor x, mulVec_mulVec, T.unitaryLeft, one_mulVec]

/-- `Z` fixes `η_B ⊗ X`. -/
theorem range_fixes (x : X → ℂ) : transportedRange h P *ᵥ tensorVec ηB x = tensorVec ηB x := by
  unfold transportedRange
  rw [← mulVec_mulVec, ← mulVec_mulVec, T.adjoint_anchor, kronecker_mulVec_tensorVec, one_mulVec,
    T.fixed, T.anchor]

/-- The transported projection fixes the anchor `ηB`. -/
theorem projection_fixes [Nonempty X] : transportedProjection h P *ᵥ ηB = ηB := by
  funext b
  unfold transportedProjection
  rw [smul_mulVec, Pi.smul_apply, partialTraceRight_mulVec_tensor]
  simp only [T.range_fixes, tensorVec, Pi.single_eq_same, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
  have : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

/-- The transported projection is positive semidefinite. -/
theorem projection_posSemidef : (transportedProjection h P).PosSemidef := by
  unfold transportedProjection
  refine (partialTraceRight_posSemidef T.range_isOrthProjection.posSemidef).smul ?_
  exact inv_nonneg.mpr (Nat.cast_nonneg _)

/-- At finite type `P'` is a projection (powers rule). -/
theorem projection_isOrthProjection [Nonempty X] (hη : ηB ≠ 0)
    (finite : FinitePowerRays (transportedProjection h P)) :
    IsOrthProjection (transportedProjection h P) :=
  projection_of_fixed T.projection_posSemidef finite hη T.projection_fixes

/-- The trace of the transported range is `card X` times the trace of `P`. -/
theorem trace_range : trace (transportedRange h P) = Fintype.card X * trace P := by
  unfold transportedRange
  rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, T.unitaryLeft, Matrix.mul_one,
    trace_kronecker, trace_one]

/-- The right partial trace of the transported range is `card X` times the transported projection. -/
theorem partialTrace_eq [Nonempty X] :
    partialTraceRight (transportedRange h P) = (Fintype.card X : ℂ) • transportedProjection h P := by
  unfold transportedProjection
  have : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [smul_smul, mul_inv_cancel₀ this, one_smul]

/-- **Transport of ranges** (Lemma 13.3): `Z = P' ⊗ I`. -/
theorem range_eq_kronecker [Nonempty X] (hη : ηB ≠ 0)
    (finite : FinitePowerRays (transportedProjection h P)) :
    transportedRange h P = transportedProjection h P ⊗ₖ (1 : Matrix X X ℂ) := by
  set Z := transportedRange h P
  set Q := transportedProjection h P ⊗ₖ (1 : Matrix X X ℂ)
  have hZ := T.range_isOrthProjection
  have hP' := T.projection_isOrthProjection hη finite
  have hQ : IsOrthProjection Q := hP'.kronecker IsOrthProjection.one
  have card : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have trZQ : trace (Z * Q) = trace Z := by
    rw [trace_mul_kronecker_one, ← trace_partialTraceRight, T.partialTrace_eq, Matrix.smul_mul,
      hP'.idempotent]
  have trQ : trace Q = trace Z := by
    rw [trace_kronecker, trace_one, ← trace_partialTraceRight, T.partialTrace_eq, trace_smul,
      smul_eq_mul, mul_comm]
  -- `Z (1 - Q) = 0`
  have kill : Z * (1 - Q) = 0 := by
    apply (trace_conjTranspose_mul_self_eq_zero_iff).mp
    have e : (Z * (1 - Q))ᴴ * (Z * (1 - Q)) = (1 - Q) * Z * (1 - Q) := by
      rw [conjTranspose_mul, hQ.compl.hermitian, hZ.hermitian]
      calc (1 - Q) * Z * (Z * (1 - Q)) = (1 - Q) * (Z * Z) * (1 - Q) := by simp only [Matrix.mul_assoc]
        _ = (1 - Q) * Z * (1 - Q) := by rw [hZ.idempotent]
    rw [e, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hQ.compl.idempotent, Matrix.mul_sub,
      Matrix.mul_one, trace_sub, trZQ, sub_self]
  have ZQ : Z * Q = Z := by
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at kill
    exact kill.symm
  have QZ : Q * Z = Z := by
    have := congrArg conjTranspose ZQ
    rwa [conjTranspose_mul, hQ.hermitian, hZ.hermitian] at this
  have diff : IsOrthProjection (Q - Z) := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hQ.idempotent, QZ, ZQ, hZ.idempotent]
      abel
    · rw [conjTranspose_sub, hQ.hermitian, hZ.hermitian]
  have zero : Q - Z = 0 := by
    apply (trace_conjTranspose_mul_self_eq_zero_iff).mp
    rw [diff.hermitian, diff.idempotent, trace_sub, trQ, sub_self]
  exact (sub_eq_zero.mp zero).symm

/-- The ranks of `P` and `P'` agree Lemma 13.3. -/
theorem trace_projection_eq [Nonempty X] : trace (transportedProjection h P) = trace P := by
  have card : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have := T.trace_range
  rw [← trace_partialTraceRight, T.partialTrace_eq, trace_smul, smul_eq_mul] at this
  exact mul_left_cancel₀ card this

end RangeTransport

/-- With a second anchor `h (ξ ⊗ a) = a ⊗ ξ` on `A = B`, `P' = P` Lemma 13.3. -/
theorem RangeTransport.projection_eq_of_anchor [Nonempty X] {h : Matrix (A × X) (X × A) ℂ}
    {ηB : A → ℂ} (T : RangeTransport h ηA ηB P) (hη : ηB ≠ 0)
    (finite : FinitePowerRays (transportedProjection h P)) {ξ : X → ℂ} (hξ : ξ ≠ 0)
    (second : ∀ a : A → ℂ, h *ᵥ tensorVec ξ a = tensorVec a ξ) :
    transportedProjection h P = P := by
  have back : ∀ a : A → ℂ, hᴴ *ᵥ tensorVec a ξ = tensorVec ξ a := fun a => by
    rw [← second a, mulVec_mulVec, T.unitaryLeft, one_mulVec]
  have read : ∀ a : A → ℂ, transportedRange h P *ᵥ tensorVec a ξ = tensorVec (P *ᵥ a) ξ := fun a => by
    unfold transportedRange
    rw [← mulVec_mulVec, ← mulVec_mulVec, back, kronecker_mulVec_tensorVec, one_mulVec, second]
  obtain ⟨x0, hx0⟩ : ∃ x, ξ x ≠ 0 := Function.ne_iff.mp hξ
  ext a b
  have eq := congrFun (read (Pi.single b 1)) (a, x0)
  rw [T.range_eq_kronecker hη finite, kronecker_mulVec_tensorVec, one_mulVec] at eq
  simp only [tensorVec, mulVec_single_one] at eq
  have := mul_right_cancel₀ hx0 eq
  simpa [col] using this

end Transport

section Curl

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The block `M_{ij}` of `R (e_i ⊗ x) = ∑_j M_{ij} x ⊗ e_j`. -/
def slotBlock (R : Matrix (X × X) (X × X) ℂ) (i j : X) : Matrix X X ℂ :=
  fun a b => R (a, j) (i, b)

end Curl

end SymPlGH.Evaluation.Frames
