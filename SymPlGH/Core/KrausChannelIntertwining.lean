module

public import SymPlGH.Core.KrausChannelComposition
public import SymPlGH.Core.KrausChannelFixedPoints
public import Mathlib.Algebra.Star.Subalgebra

/-!
# Multiplication on the initial fixed algebra of a channel

The Kraus products of the initial return are the mixed pairs
of a normalized channel and its adjoint. Their commutant
intertwines the original Kraus matrices with the transported
matrices.
-/

@[expose] public section

namespace SymPlGH

open ChannelProjection (entries)
open scoped Matrix Classical

variable {I Z : Type*} [Fintype I] [Fintype Z] [DecidableEq I]

/-- The matrix action corresponding to the linearized channel. -/
noncomputable def applyNormalizedGramChannel (U : Matrix (I × I) Z ℂ) (mass : ℕ) (X : Matrix I I ℂ) :
    Matrix I I ℂ :=
  Matrix.of fun x y => (normalizedGramChannel U mass *ᵥ entries X) (x,y)

omit [DecidableEq I] in
/-- The normalized Gram channel is the averaged sum of the conjugations by its Kraus operators. -/
theorem applyNormalizedGramChannel_kraus (U : Matrix (I × I) Z ℂ) (mass : ℕ) (X : Matrix I I ℂ) :
    applyNormalizedGramChannel U mass X =
      (mass : ℂ)⁻¹ • ∑ z, adjacentKraus U z * (X * (adjacentKraus U z)ᴴ) := by
  ext x y
  exact congrFun (normalizedGramChannel_kraus U mass X) (x,y)

omit [DecidableEq I] in
/-- The normalized Gram channel commutes with the adjoint. -/
theorem applyNormalizedGramChannel_adjoint (U : Matrix (I × I) Z ℂ) (mass : ℕ) (X : Matrix I I ℂ) :
    applyNormalizedGramChannel U mass Xᴴ = (applyNormalizedGramChannel U mass X)ᴴ := by
  rw [applyNormalizedGramChannel_kraus,applyNormalizedGramChannel_kraus]
  simp only [Matrix.conjTranspose_smul,star_inv₀,star_natCast,Matrix.conjTranspose_sum,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

/-- The fixed space of the initial return is the star-commutant
of the pairwise Kraus products. -/
theorem normalizedGramChannel_initialFixed_iff
    (U : Matrix (I × I) Z ℂ) {mass : ℕ} (positive : 0 < mass)
    (forward : normalizedGramChannel U mass *ᵥ entries (1 : Matrix I I ℂ) = entries 1)
    (backward : (normalizedGramChannel U mass)ᴴ *ᵥ entries (1 : Matrix I I ℂ) = entries 1)
    (X : Matrix I I ℂ) :
    let T := normalizedGramChannel U mass
    (Tᴴ*T) *ᵥ entries X = entries X ↔
      X ∈ StarSubalgebra.centralizer ℂ
        (Set.range fun z : Z × Z => (adjacentKraus U z.1)ᴴ * adjacentKraus U z.2) := by
  let T := normalizedGramChannel U mass
  let F := composeKrausFactors (adjointAdjacentFactor U) U
  have initial : normalizedGramChannel F (mass * mass) = Tᴴ * T := by
    rw [← normalizedGramChannel_compose,← normalizedGramChannel_adjoint]
  have fixed : normalizedGramChannel F (mass * mass) *ᵥ entries (1 : Matrix I I ℂ) = entries 1 := by
    rw [initial,← Matrix.mulVec_mulVec,forward,backward]
  have self : (normalizedGramChannel F (mass * mass))ᴴ = normalizedGramChannel F (mass * mass) := by
    rw [initial,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  change (Tᴴ*T) *ᵥ entries X = entries X ↔ _
  rw [← initial, normalizedGramChannel_fixed_iff_commutes_of_identities F (Nat.mul_pos positive positive)
    fixed (self.symm ▸ fixed),StarSubalgebra.mem_centralizer_iff]
  simp only [Set.forall_mem_range]
  constructor <;> intro law z
  · exact ⟨(law z).1.eq.symm,(law z).2.eq.symm⟩
  · exact ⟨(law z).1.symm,(law z).2.symm⟩

/-- On the initial fixed algebra, the transferred matrix slides
through every occupied Kraus line. -/
theorem normalizedGramChannel_initialIntertwine
    (U : Matrix (I × I) Z ℂ) {mass : ℕ} (positive : 0 < mass)
    (forward : normalizedGramChannel U mass *ᵥ entries (1 : Matrix I I ℂ) = entries 1)
    (backward : (normalizedGramChannel U mass)ᴴ *ᵥ entries (1 : Matrix I I ℂ) = entries 1)
    (X : Matrix I I ℂ)
    (fixed : ((normalizedGramChannel U mass)ᴴ * normalizedGramChannel U mass) *ᵥ entries X = entries X)
    (j : Z) :
    applyNormalizedGramChannel U mass X * adjacentKraus U j = adjacentKraus U j * X := by
  let K := adjacentKraus U
  have central := (normalizedGramChannel_initialFixed_iff U positive forward backward X).mp fixed
  rw [StarSubalgebra.mem_centralizer_iff] at central
  have commutes (i : Z) : X * ((K i)ᴴ * K j) = ((K i)ᴴ * K j) * X :=
    (central _ ⟨(i,j),rfl⟩).1.symm
  have unit : applyNormalizedGramChannel U mass 1 = 1 := by
    ext i j
    exact congrFun forward (i,j)
  have covar : ((mass : ℂ)⁻¹ • ∑ i, K i * (K i)ᴴ) = 1 := by
    rw [applyNormalizedGramChannel_kraus] at unit
    simpa only [Matrix.one_mul] using unit
  rw [applyNormalizedGramChannel_kraus]
  change ((mass : ℂ)⁻¹ • ∑ i, K i * (X * (K i)ᴴ)) * K j = K j * X
  rw [Matrix.smul_mul,Matrix.sum_mul]
  have rearrange (i : Z) :
      (K i * (X * (K i)ᴴ)) * K j = (K i * (K i)ᴴ) * (K j * X) := by
    calc
      _ = K i * (X * ((K i)ᴴ * K j)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [commutes]; simp only [Matrix.mul_assoc]
  simp_rw [rearrange]
  rw [← Matrix.sum_mul,← Matrix.smul_mul,covar,Matrix.one_mul]

/-- Multiplication by a fixed point of the initial return is
preserved on the left for every matrix in the input host. -/
theorem normalizedGramChannel_initial_mul
    (U : Matrix (I × I) Z ℂ) {mass : ℕ} (positive : 0 < mass)
    (forward : normalizedGramChannel U mass *ᵥ entries (1 : Matrix I I ℂ) = entries 1)
    (backward : (normalizedGramChannel U mass)ᴴ *ᵥ entries (1 : Matrix I I ℂ) = entries 1)
    (X Y : Matrix I I ℂ)
    (fixed : ((normalizedGramChannel U mass)ᴴ * normalizedGramChannel U mass) *ᵥ entries X = entries X) :
    applyNormalizedGramChannel U mass (X * Y) =
      applyNormalizedGramChannel U mass X * applyNormalizedGramChannel U mass Y := by
  rw [applyNormalizedGramChannel_kraus U mass (X * Y),applyNormalizedGramChannel_kraus U mass Y]
  rw [Matrix.mul_smul,Matrix.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← Matrix.mul_assoc (applyNormalizedGramChannel U mass X),
    normalizedGramChannel_initialIntertwine U positive forward backward X fixed j]
  simp only [Matrix.mul_assoc]

end SymPlGH
