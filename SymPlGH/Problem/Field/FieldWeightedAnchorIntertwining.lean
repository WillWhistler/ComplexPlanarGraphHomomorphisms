module

public import SymPlGH.Core.OrthogonalColumnProjection
public import SymPlGH.Problem.Field.FieldWeightedAnchorSameClass
public import SymPlGH.Problem.Field.FieldWeightedAnchorVacuum

/-!
# The weighted anchor intertwines every original source block

For fixed reader colour, the ratios within its class fill the
anchor's initial and final vacuum ranges. Orthogonality of the
full Hadamard ratio bases kills all other ratios on both shores.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope SymPlGH SymPlGH.Core SymPlGH.CopyPartition Matrix
open scoped Matrix Classical ComplexOrder

variable {q mass : ℕ} {P : Presentation q q}
  (conj : P.field.K →+* P.field.K)
  (A B : Matrix (Fin q) (Fin q) P.field.K) (f : Fin q → P.field.K)

local notation "embed" => P.field.complexEmbedding
local notation "rows" => fieldCurrentHost conj A B f
local notation "U" => (A.map embed)
local notation "V" => (B.map embed)
local notation "anchor" => fieldWeightedAnchor (mass := mass) A B f

private def sourceRatioMatrix (H : Matrix (Fin q) (Fin q) ℂ) (k : Fin q) :
    Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun x i => H x i * star (H x k)

private theorem sourceRatioMatrix_gram (H : Matrix (Fin q) (Fin q) ℂ) (hadamard : H.IsHadamard)
    (k : Fin q) : (sourceRatioMatrix H k)ᴴ * sourceRatioMatrix H k = (q : ℂ) • 1 := by
  ext i j
  calc
    ((sourceRatioMatrix H k)ᴴ * sourceRatioMatrix H k) i j = (Hᴴ * H) i j := by
      simp only [sourceRatioMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,
        star_mul,star_star]
      apply Finset.sum_congr rfl
      intro x _
      calc
        _ = (H x k * star (H x k)) * (star (H x i) * H x j) := by ring
        _ = _ := by rw [Unitary.mul_star_self_of_mem (hadamard.apply_mem x k),one_mul]
    _ = _ := by rw [hadamard.conjTranspose_mul,Fintype.card_fin]

/-- On colours from different original reader classes the two
source ratio images vanish. The guard is the exact vacuum Gram
rank, read from the original channel in the native theorem. -/
theorem fieldWeightedAnchor_otherClass_zero
    (chart : FieldReaderClassChart conj rows mass)
    (compatible : ∀ z : P.field.K, P.field.complexEmbedding (conj z) = star (P.field.complexEmbedding z))
    (order : 0 < q) (positive : 0 < mass)
    (hA : (U).IsHadamard) (hB : (V).IsHadamard)
    (norm : (∑ y, embed (f y) * star (embed (f y))) = (mass : ℂ))
    (idempotent : (anchorᴴ * anchor) * (anchorᴴ * anchor) = anchorᴴ * anchor)
    (width : (anchorᴴ * anchor).rank = chart.width)
    (k i : Fin q) (different : fieldReaderClass rows i ≠ fieldReaderClass rows k) :
    anchor *ᵥ (fun z => V z i * star (V z k)) = 0 ∧
      anchorᴴ *ᵥ (fun x => U x i * star (U x k)) = 0 := by
  let Pin := anchorᴴ * anchor
  let Pout := anchor * anchorᴴ
  let s := Finset.univ.filter fun j => fieldReaderClass rows j = fieldReaderClass rows k
  have count : s.card = chart.width := chart.size k
  have scaleLive : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr order.ne'
  have outRank : Pout.rank = chart.width := by
    rw [show Pout = anchor * anchorᴴ from rfl,Matrix.rank_self_mul_conjTranspose,
      ← Matrix.rank_conjTranspose_mul_self anchor, width]
  have pinKeep : ∀ j ∈ s, Pin *ᵥ (sourceRatioMatrix V k).col j = (sourceRatioMatrix V k).col j := by
    intro j included
    have same := (Finset.mem_filter.mp included).2
    obtain ⟨phase,unit,forward,backward⟩ :=
      fieldWeightedAnchor_sameClass_images conj A B f chart compatible order positive hA hB norm k j same
    change (anchorᴴ * anchor) *ᵥ (fun z => V z j * star (V z k)) = (fun z => V z j * star (V z k))
    rw [← Matrix.mulVec_mulVec,forward,Matrix.mulVec_smul,backward,smul_smul,mul_comm phase,unit,one_smul]
  have poutKeep : ∀ j ∈ s, Pout *ᵥ (sourceRatioMatrix U k).col j = (sourceRatioMatrix U k).col j := by
    intro j included
    have same := (Finset.mem_filter.mp included).2
    obtain ⟨phase,unit,forward,backward⟩ :=
      fieldWeightedAnchor_sameClass_images conj A B f chart compatible order positive hA hB norm k j same
    change (anchor * anchorᴴ) *ᵥ (fun x => U x j * star (U x k)) = (fun x => U x j * star (U x k))
    rw [← Matrix.mulVec_mulVec,backward,Matrix.mulVec_smul,forward,smul_smul,unit,one_smul]
  have outside : i ∉ s := fun member => different (Finset.mem_filter.mp member).2
  have pinZero := projection_mulVec_col_eq_zero_of_not_selected Pin (Matrix.isHermitian_conjTranspose_mul_self _)
    (sourceRatioMatrix V k) scaleLive (sourceRatioMatrix_gram V hB k) s (width.trans count.symm) pinKeep i outside
  have outHerm : Pout.IsHermitian := by
    simpa only [Pout,Matrix.conjTranspose_conjTranspose] using Matrix.isHermitian_conjTranspose_mul_self anchorᴴ
  have poutZero := projection_mulVec_col_eq_zero_of_not_selected Pout outHerm
    (sourceRatioMatrix U k) scaleLive (sourceRatioMatrix_gram U hA k) s
    (outRank.trans count.symm) poutKeep i outside
  have throughIn : anchor * Pin = anchor :=
    checkerboardEncoder_mul_support anchor idempotent (show anchorᴴ * anchor = (1 : ℂ) • Pin by rw [one_smul])
  have throughOut' : Pout * anchor = anchor := (Matrix.mul_assoc _ _ _).trans throughIn
  have throughOut : anchorᴴ * Pout = anchorᴴ := by
    simpa only [Matrix.conjTranspose_mul,outHerm.eq] using congrArg Matrix.conjTranspose throughOut'
  constructor
  · change anchor *ᵥ (sourceRatioMatrix V k).col i = 0
    calc
      _ = (anchor * Pin) *ᵥ (sourceRatioMatrix V k).col i := by rw [throughIn]
      _ = _ := by rw [← Matrix.mulVec_mulVec,pinZero,Matrix.mulVec_zero]
  · change anchorᴴ *ᵥ (sourceRatioMatrix U k).col i = 0
    calc
      _ = (anchorᴴ * Pout) *ᵥ (sourceRatioMatrix U k).col i := by rw [throughOut]
      _ = _ := by rw [← Matrix.mulVec_mulVec,poutZero,Matrix.mulVec_zero]

/-- The exact weighted anchor intertwines the two source
arrays in their original colour order. -/
theorem fieldWeightedAnchor_intertwines_of_vacuum
    (chart : FieldReaderClassChart conj rows mass)
    (compatible : ∀ z : P.field.K, P.field.complexEmbedding (conj z) = star (P.field.complexEmbedding z))
    (order : 0 < q) (positive : 0 < mass)
    (hA : (U).IsHadamard) (hB : (V).IsHadamard)
    (norm : (∑ y, embed (f y) * star (embed (f y))) = (mass : ℂ))
    (idempotent : (anchorᴴ * anchor) * (anchorᴴ * anchor) = anchorᴴ * anchor)
    (width : (anchorᴴ * anchor).rank = chart.width) (k i : Fin q) :
    passageBlock (checkerboardSourceCrossing U) k i * anchor =
      anchor * passageBlock (checkerboardSourceCrossing V) k i := by
  by_cases same : fieldReaderClass rows i = fieldReaderClass rows k
  · exact fieldWeightedAnchor_intertwines_sameClass conj A B f chart compatible order positive hA hB norm k i same
  · obtain ⟨forward,backward⟩ :=
      fieldWeightedAnchor_otherClass_zero conj A B f chart compatible order positive hA hB norm
        idempotent width k i same
    exact checkerboardSourceBlock_intertwines_of_ratioImages U V anchor k i 0
      (by rw [forward,zero_smul]) (by rw [backward,star_zero,zero_smul])

end SymPlGH.TwoSorted.FieldReaderCycle
