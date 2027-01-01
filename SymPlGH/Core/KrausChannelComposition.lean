module

public import SymPlGH.Core.NormalizedKrausChannel

/-!
# Composition of normalized Gram channels

A serial seam between two Kraus channels uses all pairs of Kraus
labels, with their matrices multiplied in application order.
-/

@[expose] public section

namespace SymPlGH

open ChannelProjection (entries)
open scoped Matrix

variable {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]

/-- Factor of the Choi matrix for the composite, with the labels of
the outer channel listed first. -/
noncomputable def composeKrausFactors (V : Matrix (I × I) B ℂ) (U : Matrix (I × I) A ℂ) :
    Matrix (I × I) (B × A) ℂ :=
  Matrix.of fun p z => (adjacentKraus V z.1 * adjacentKraus U z.2) p.2 p.1

omit [Fintype A] [Fintype B] in
/-- The adjacent Kraus operator of a composition at `(b, a)` is the product of the adjacent Kraus
    operators of `V` at `b` and of `U` at `a`. -/
theorem adjacentKraus_composeKrausFactors (V : Matrix (I × I) B ℂ) (U : Matrix (I × I) A ℂ)
    (z : B × A) :
    adjacentKraus (composeKrausFactors V U) z = adjacentKraus V z.1 * adjacentKraus U z.2 := rfl

/-- A product of normalized channel operators is exactly the
Gram channel of the product Kraus matrices. -/
theorem normalizedGramChannel_compose (V : Matrix (I × I) B ℂ)
    (U : Matrix (I × I) A ℂ) (m n : ℕ) :
    normalizedGramChannel V n * normalizedGramChannel U m =
      normalizedGramChannel (composeKrausFactors V U) (m * n) := by
  apply Matrix.mulVec_injective
  funext v
  let X : Matrix I I ℂ := Matrix.of fun i j => v (i,j)
  change (normalizedGramChannel V n * normalizedGramChannel U m) *ᵥ entries X =
    normalizedGramChannel (composeKrausFactors V U) (m*n) *ᵥ entries X
  rw [← Matrix.mulVec_mulVec,normalizedGramChannel_kraus,normalizedGramChannel_kraus,
    normalizedGramChannel_kraus]
  let K := adjacentKraus V
  let L := adjacentKraus U
  have distribute (j : B) :
      K j * (((m : ℂ)⁻¹ • ∑ i, L i * (X * (L i)ᴴ)) * (K j)ᴴ) =
        (m : ℂ)⁻¹ • ∑ i, (K j * L i) * (X * (K j * L i)ᴴ) := by
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.sum_mul,Matrix.mul_sum]
    refine congrArg ((m : ℂ)⁻¹ • ·) ?_
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  simp only [adjacentKraus_composeKrausFactors,Fintype.sum_prod_type, Nat.cast_mul]
  change entries ((n : ℂ)⁻¹ • ∑ j, K j * (((m : ℂ)⁻¹ • ∑ i, L i * (X * (L i)ᴴ)) * (K j)ᴴ)) =
    entries ((((m : ℂ) * (n : ℂ))⁻¹) • ∑ j, ∑ i, (K j * L i) * (X * (K j * L i)ᴴ))
  simp_rw [distribute,← Finset.smul_sum, smul_smul, mul_inv_rev]

end SymPlGH
