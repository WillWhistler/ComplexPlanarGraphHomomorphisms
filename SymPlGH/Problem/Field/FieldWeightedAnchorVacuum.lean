module

public import SymPlGH.Problem.Field.FieldWeightedAnchorCorner
public import SymPlGH.Core.SplitExpectationKrausCoefficients
public import SymPlGH.Core.KrausSpanChannel

/-!
# The vacuum rank of the weighted original field anchor

The original reader class width and the spatial atom size are
the same nonzero eigenvalue of the normalized Choi Gram.
On the corner with a uniform right leg, the initial expectation
reads just the uniform atom.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope SymPlGH SymPlGH.CopyPartition Matrix
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical ComplexOrder

variable {q mass : ℕ} {P : Presentation q q}
  (conj : P.field.K →+* P.field.K)
  (A B : Matrix (Fin q) (Fin q) P.field.K) (f : Fin q → P.field.K)

local notation "embed" => P.field.complexEmbedding
local notation "rows" => fieldCurrentHost conj A B f
local notation "U" => fieldChannelFactor embed rows
local notation "Phi" => normalizedGramChannel U mass
local notation "anchor" => fieldWeightedAnchor (mass := mass) A B f

/-- The occupied original reader column width equals the
common size of the spatial atoms of its own marked channel. -/
theorem fieldReaderClassWidth_eq_atomSize
    (compatible : ∀ z : P.field.K, P.field.complexEmbedding (conj z) = star (P.field.complexEmbedding z))
    (chart : FieldReaderClassChart conj rows mass) [Fintype (FieldReaderClass rows)]
    (positive : 0 < mass) (D : SplitExpectationModel (Fin q) (Phiᴴ * Phi))
    (one : ∀ a, D.multiplicity a = 1) (root : Fin D.blockCount)
    (uniform : ∀ a, D.size a = D.size root)
    (W : Matrix (Fin q) (Fin q) ℂ) (iso : Wᴴ * W = 1)
    (spatial : Phi = normalizedGramChannel (leftKrausFactor W (checkerboardCodeAtomFactor D.codeAtom)) 1) :
    chart.width = D.size root := by
  let J := fieldRangeInclusion embed rows mass
  let F := leftKrausFactor W (checkerboardCodeAtomFactor D.codeAtom)
  let K := krausColumnFactor F
  let G := K * Kᴴ
  let c : ℂ := (chart.width : ℂ)
  let d : ℂ := (D.size root : ℂ)
  have j_gram : Jᴴ * J = 1 := fieldRangeInclusion_isometry chart embed positive compatible
  have kGram : Kᴴ * K = d • 1 := D.carriedAtomFactor_gram W iso root one uniform
  have factor : krausColumnFactor U = conjugatedFieldMatrix embed rows := by
    ext ⟨x,z⟩ y
    rfl
  have gramEq := congrArg (fun E => (adjacentChoiOperator E).map (starRingEnd ℂ)) spatial
  change (adjacentChoiOperator Phi).map (starRingEnd ℂ) =
    (adjacentChoiOperator (normalizedGramChannel F 1)).map (starRingEnd ℂ) at gramEq
  rw [normalizedChoi_conjugate_gram,normalizedChoi_conjugate_gram,factor,
    conjugatedFieldMatrix_rangeGram chart embed positive compatible,Nat.cast_one,inv_one,one_smul,
    smul_smul,← mul_assoc,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr positive.ne' : (mass : ℂ) ≠ 0),
    one_mul] at gramEq
  change c • (J * Jᴴ) = G at gramEq
  have gLive : G ≠ 0 := by
    intro zero
    have rank := Matrix.rank_self_mul_conjTranspose K
    change G.rank = K.rank at rank
    rw [zero,Matrix.rank_zero,← Matrix.rank_conjTranspose_mul_self K,kGram,
      Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero
        (Nat.cast_ne_zero.mpr (D.size_pos root).ne' : d ≠ 0)),Matrix.rank_one,Fintype.card_fin] at rank
    exact (Nat.ne_of_gt (Nat.zero_lt_of_lt root.isLt)) rank.symm
  have first : G * G = c • G := by
    rw [← gramEq,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc J Jᴴ,
      ← Matrix.mul_assoc Jᴴ J Jᴴ,j_gram,Matrix.one_mul,smul_smul]
  have second : G * G = d • G := by
    change (K * Kᴴ) * (K * Kᴴ) = _
    rw [Matrix.mul_assoc K Kᴴ,← Matrix.mul_assoc Kᴴ K Kᴴ,kGram,Matrix.smul_mul,
      Matrix.one_mul,Matrix.mul_smul]
  have equal : c = d := smul_left_injective ℂ gLive (first.symm.trans second)
  exact Nat.cast_injective equal

/-- The weighted anchor's input Gram is exactly the native
split's vacuum atom, on the original left colour chart. -/
theorem fieldWeightedAnchor_initialVacuum
    (compatible : ∀ z : P.field.K, P.field.complexEmbedding (conj z) = star (P.field.complexEmbedding z))
    (order : 0 < q)
    (hA : (A.map embed).IsHadamard) (hB : (B.map embed).IsHadamard)
    (D : SplitExpectationModel (Fin q) (Phiᴴ * Phi))
    (one : ∀ a, D.multiplicity a = 1) (root : Fin D.blockCount)
    (uniform : ∀ a, D.codeAtom a *ᵥ (1 : Fin q → ℂ) = if a = root then 1 else 0) :
    anchorᴴ * anchor = D.codeAtom root := by
  let eta : Fin q → ℂ := 1
  let atCorner (v : Fin q → ℂ) := entries (vecMulVec v (star eta))
  let G := checkerboardCodeAtomFactor D.codeAtom
  let indicator (a : Fin D.blockCount) : ℂ := if a = root then 1 else 0
  have line (a : Fin D.blockCount) : adjacentKraus G a *ᵥ eta = indicator a • eta := by
    change D.codeAtom a *ᵥ eta = indicator a • eta
    rw [uniform]
    by_cases same : a = root <;> simp only [indicator,same,ite_true,ite_false,one_smul,zero_smul,eta]
  have vacuumSum : ((1 : ℕ) : ℂ)⁻¹ • (∑ a, star (indicator a) • adjacentKraus G a) =
      D.codeAtom root := by
    have read (a : Fin D.blockCount) : adjacentKraus G a = D.codeAtom a := rfl
    simp only [read,indicator,apply_ite,star_one,star_zero,ite_smul,one_smul,zero_smul,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,Nat.cast_one,inv_one]
  apply Matrix.mulVec_injective
  funext v x
  have vac := normalizedGramChannel_rankOneCorner G 1 eta indicator line v
  change normalizedGramChannel G 1 *ᵥ atCorner v = _ at vac
  have atomRead : Phiᴴ * Phi = normalizedGramChannel G 1 := D.normalizedGramChannel_codeAtoms one
  rw [vacuumSum,← atomRead] at vac
  obtain ⟨forward,_⟩ := fieldWeightedAnchor_corner (mass := mass) conj A B f compatible order hA hB v
  obtain ⟨_,backward⟩ := fieldWeightedAnchor_corner (mass := mass) conj A B f compatible order hA hB (anchor *ᵥ v)
  have read : (Phiᴴ * Phi) *ᵥ atCorner v = atCorner ((anchorᴴ * anchor) *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec,forward,backward,Matrix.mulVec_mulVec]
  have component := congrFun (read.symm.trans vac) (x,⟨0,order⟩)
  simpa only [atCorner,entries,Matrix.vecMulVec_apply,eta,Pi.star_apply,Pi.one_apply,
    star_one,mul_one] using component

end SymPlGH.TwoSorted.FieldReaderCycle
