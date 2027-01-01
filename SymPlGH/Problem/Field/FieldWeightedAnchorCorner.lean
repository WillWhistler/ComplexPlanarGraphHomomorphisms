module

public import SymPlGH.Core.UniformKrausCorner
public import SymPlGH.Problem.Field.FieldWeightedAnchorStochastic

/-!
# The original field channel on the uniform corner

The left leg of the native conjugated reader channel sees the same
weighted anchor as the right class reader. Its native mate sees the
adjoint of that anchor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH Matrix
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical

variable {q mass : ℕ} {P : Presentation q q}
  (conj : P.field.K →+* P.field.K)
  (A B : Matrix (Fin q) (Fin q) P.field.K) (f : Fin q → P.field.K)

local notation "embed" => P.field.complexEmbedding
local notation "U" => fieldChannelFactor embed (fieldCurrentHost conj A B f)
local notation "Phi" => normalizedGramChannel U mass
local notation "anchor" => fieldWeightedAnchor (mass := mass) A B f

private theorem fieldKraus_uniformEigenvalues
    (compatible : ∀ z : P.field.K, P.field.complexEmbedding (conj z) = star (P.field.complexEmbedding z))
    (order : 0 < q)
    (hA : (A.map embed).IsHadamard) (hB : (B.map embed).IsHadamard) :
    (∀ y, adjacentKraus U y *ᵥ (1 : Fin q → ℂ) = star (embed (f y)) • (1 : Fin q → ℂ)) ∧
    (∀ y, (adjacentKraus U y)ᴴ *ᵥ (1 : Fin q → ℂ) = embed (f y) • (1 : Fin q → ℂ)) := by
  let _ : Nonempty (Fin q) := ⟨⟨0,order⟩⟩
  let C := fieldCurrent (starRingEnd ℂ) (A.map embed) (B.map embed) (embed ∘ f)
  have read (y : Fin q) : adjacentKraus U y = (C y).map (starRingEnd ℂ) :=
    adjacentKraus_fieldCurrentHost embed conj compatible A B f y
  have conjugate (M : Matrix (Fin q) (Fin q) ℂ) (c : ℂ)
      (sums : ∀ i, ∑ j, M i j = c) :
      M.map (starRingEnd ℂ) *ᵥ (1 : Fin q → ℂ) = star c • (1 : Fin q → ℂ) := by
    funext i
    simpa only [map_sum,starRingEnd_apply,Matrix.mulVec,dotProduct,Matrix.map_apply,Pi.one_apply,
      mul_one,Pi.smul_apply,smul_eq_mul] using congrArg (starRingEnd ℂ) (sums i)
  constructor
  · intro y
    rw [read]
    exact conjugate _ _ (fieldCurrent_rowSum _ _ _ hB hA y)
  · intro y
    rw [read,← Matrix.conjTranspose_map (starRingEnd ℂ) (fun _ => rfl)]
    simpa only [star_star] using conjugate (C y)ᴴ (star (embed (f y)))
      (fieldCurrent_adjoint_rowSum _ _ _ hA hB y)

/-- The exact weighted sum of native Kraus matrices equals the
real original anchor in its two original source coordinates. -/
theorem fieldWeightedAnchor_krausSum
    (compatible : ∀ z : P.field.K, P.field.complexEmbedding (conj z) = star (P.field.complexEmbedding z))
    (order : 0 < q) :
    (mass : ℂ)⁻¹ • (∑ y, embed (f y) • adjacentKraus U y) = anchor := by
  ext x z
  have exactRead := congrFun (conjugatedFieldMatrix_weightedAnchor embed conj compatible A B f order mass) (x,z)
  change (∑ y, (adjacentKraus U y) x z * (embed (f y) / (mass : ℂ))) = anchor x z at exactRead
  simp only [Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  rw [← exactRead,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp only [div_eq_mul_inv]
  ring

/-- The native channel and its placed mate carry the original
uniform corner by the weighted anchor and its adjoint. -/
theorem fieldWeightedAnchor_corner
    (compatible : ∀ z : P.field.K, P.field.complexEmbedding (conj z) = star (P.field.complexEmbedding z))
    (order : 0 < q)
    (hA : (A.map embed).IsHadamard) (hB : (B.map embed).IsHadamard) (v : Fin q → ℂ) :
    let corner := fun w => entries (vecMulVec w (star (1 : Fin q → ℂ)))
    Phi *ᵥ corner v = corner (anchor *ᵥ v) ∧
      Phiᴴ *ᵥ corner v = corner (anchorᴴ *ᵥ v) := by
  intro corner
  obtain ⟨row,col⟩ := fieldKraus_uniformEigenvalues conj A B f compatible order hA hB
  have weighted := fieldWeightedAnchor_krausSum (mass := mass) conj A B f compatible order
  have reverseWeighted :
      (mass : ℂ)⁻¹ • (∑ y, star (embed (f y)) • (adjacentKraus U y)ᴴ) = anchorᴴ := by
    simpa only [Matrix.conjTranspose_smul,star_inv₀,star_natCast,Matrix.conjTranspose_sum]
      using congrArg Matrix.conjTranspose weighted
  constructor
  · have read := normalizedGramChannel_rankOneCorner U mass _ (fun y => star (embed (f y))) row v
    simpa only [star_star,weighted] using read
  · rw [normalizedGramChannel_adjoint]
    have mateLine (y : Fin q) : adjacentKraus (adjointAdjacentFactor U) y *ᵥ (1 : Fin q → ℂ) =
        (embed ∘ f) y • (1 : Fin q → ℂ) := by
      rw [adjacentKraus_adjointAdjacentFactor]
      exact col y
    have read := normalizedGramChannel_rankOneCorner (adjointAdjacentFactor U) mass _
      (embed ∘ f) mateLine v
    simpa only [adjacentKraus_adjointAdjacentFactor,Function.comp_apply,reverseWeighted] using read

end SymPlGH.TwoSorted.FieldReaderCycle
