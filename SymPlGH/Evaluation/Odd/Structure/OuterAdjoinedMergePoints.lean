module

public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedMergeLeft
public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedMergeRight
public import SymPlGH.Core.RawMergesWirePoint

/-!
# The old slot points on the copies of the old frame (Lemma 15.17)

Lemma 15.17 (the old slot maps into it by the relative unit, a unital algebra map; the
`c`-summand of `F_R(X_)` is the transported `X^c` over `R`), Lemma 13.19 (opened points: the merges copy slots
into new wires).

* `rawAdjoinedMergeOn_adjoint_mulVec_point`, `rawAdjoinedMerge_adjoint_mulVec_point`: **the adjoints of the raw merges
  keep a point at an old slot**: the point `t` of the fused frame at an old slot of the frame with the pairs is carried
  to the point `t` at that slot of the old frame (`rawPairMerges_adjoint_mulVec_wirePoint`, read on the sectors);
* `adjoinedIota_rightMulM_merges`: **a right multiplication of the frame with the pairs whose vector the adjoints of all
  the merges carry to one vector `v` is, on the regular coordinates, the sum over the merges of the copies of the right
  multiplication of the old reference by `v`**: `ι′ᴴ R_w ι′ = Σ_c m_c (ιᴴ R_v ι) m_cᴴ` (the raw merges are algebra maps
  with multiplicative adjoints, they pass the regular projections, and the merges are orthogonal isometries summing to
  the identity).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable (F : CodeFamily Bool) (O : OuterOpening F)

local notation "RM" => rawPairMerges (n := O.n) F.fR F.fR_square F.fR_braid

/-- The point `t` of the fused frame at the slot `k` of a frame, on its tuples. -/
abbrev tupSlotPoint {N : ℕ} (s : Fin N → Bool) (k : Fin N) (t : F.Pt) : F.Tup s → ℂ :=
  fun x => if F.sectorEmb s x k = t then 1 else 0

/-- The tuple slot point is the sector restriction of the wire point. -/
theorem tupSlotPoint_eq_sector {N : ℕ} (s : Fin N → Bool) (k : Fin N) (t : F.Pt) :
    tupSlotPoint F s k t = (F.sectorMat s)ᴴ *ᵥ wirePoint k t := by
  funext x
  simp only [Matrix.mulVec, dotProduct, conjTranspose_apply, CodeFamily.sectorMat, of_apply, apply_ite star,
    star_one, star_zero, ite_mul, one_mul, zero_mul, wirePoint]
  rw [Finset.sum_ite_eq' Finset.univ (F.sectorEmb s x) (fun i => if i k = t then (1 : ℂ) else 0)]
  simp only [Finset.mem_univ, ↓reduceIte]

/-- The adjoint sector matrix absorbs the sort projection. -/
theorem sectorMat_adjoint_mul_sortProjection {N : ℕ} (s : Fin N → Bool) :
    (F.sectorMat s)ᴴ * F.sortProjection s = (F.sectorMat s)ᴴ := by
  rw [← F.sectorMat_range, ← Matrix.mul_assoc, F.sectorMat_iso, Matrix.one_mul]

/-- **The adjoints of the raw merges keep a point at an old slot.** -/
theorem rawAdjoinedMergeOn_adjoint_mulVec_point (p : ℕ) (c : Fin p → PositionPair F O) (k : ℕ) (hk : k < O.n + 2)
    (t : F.Pt) :
    (rawAdjoinedMergeOn F O p c)ᴴ *ᵥ tupSlotPoint F (adjoinedSort F O p) ⟨k, by omega⟩ t =
      tupSlotPoint F O.sort ⟨k, hk⟩ t := by
  have hsec := (rawPairMerges_exchangeCopy F O p c).sector
  have hsec' : F.sortProjection O.sort * (RM p fun j => pairSlots F O (c j))ᴴ =
      (RM p fun j => pairSlots F O (c j))ᴴ * F.sortProjection (adjoinedSort F O p) := by
    have h := congrArg conjTranspose hsec
    have hP : ∀ {N : ℕ} (s : Fin N → Bool), (F.sortProjection s)ᴴ = F.sortProjection s := by
      intro N s
      rw [← F.sectorMat_range, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [conjTranspose_mul, conjTranspose_mul, hP, hP] at h
    exact h
  unfold rawAdjoinedMergeOn
  have hM : (F.sectorMat O.sort)ᴴ * ((RM p fun j => pairSlots F O (c j))ᴴ * F.sectorMat (adjoinedSort F O p)) *
      (F.sectorMat (adjoinedSort F O p))ᴴ = (F.sectorMat O.sort)ᴴ * (RM p fun j => pairSlots F O (c j))ᴴ := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, F.sectorMat_range, ← hsec', ← Matrix.mul_assoc,
      sectorMat_adjoint_mul_sortProjection]
  rw [tupSlotPoint_eq_sector, tupSlotPoint_eq_sector, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mulVec_mulVec, hM, ← Matrix.mulVec_mulVec,
    rawPairMerges_adjoint_mulVec_wirePoint F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_flip p _ k hk]

/-- **The adjoints of the raw merges of the pairs `J` keep a point at an old slot.** -/
theorem rawAdjoinedMerge_adjoint_mulVec_point (J : Type) [Fintype J] [DecidableEq J] (e : J ≃ Fin (Fintype.card J))
    (c : J → PositionPair F O)
    (k : ℕ) (hk : k < O.n + 2) (t : F.Pt) :
    (rawAdjoinedMerge F O J e c)ᴴ *ᵥ tupSlotPoint F (adjoinedSort F O (Fintype.card J)) ⟨k, by omega⟩ t =
      tupSlotPoint F O.sort ⟨k, hk⟩ t :=
  rawAdjoinedMergeOn_adjoint_mulVec_point F O _ _ k hk t

/-- **A right multiplication carried by the adjoints of all the merges to one vector splits over the merges**:
`ι′ᴴ R_w ι′ = Σ_c m_c (ιᴴ R_v ι) m_cᴴ`. -/
theorem adjoinedIota_rightMulM_merges (J : Type) [Fintype J] [DecidableEq J] (e : J ≃ Fin (Fintype.card J))
    (w : F.Tup (adjoinedSort F O (Fintype.card J)) → ℂ) (v : F.Tup O.sort → ℂ)
    (hw : ∀ c, (rawAdjoinedMerge F O J e c)ᴴ *ᵥ w = v) :
    (adjoinedIota F O J e)ᴴ * rightMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) w * adjoinedIota F O J e =
      ∑ c, mergeCoord F O J e c * (O.res.ιᴴ * rightMulM (F.frameMul O.sort) v * O.res.ι) *
        (mergeCoord F O J e c)ᴴ := by
  set X := (adjoinedIota F O J e)ᴴ * rightMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) w *
    adjoinedIota F O J e with hX
  set B := O.res.ιᴴ * rightMulM (F.frameMul O.sort) v * O.res.ι with hB
  have hm : ∀ c, mergeCoord F O J e c = (adjoinedIota F O J e)ᴴ * rawAdjoinedMerge F O J e c * O.res.ι := by
    intro c
    rw [mergeCoord, Matrix.mul_assoc, adjoinedMerge_mul_iota, ← Matrix.mul_assoc]
  have hreg : ∀ c, adjoinedIota F O J e * mergeCoord F O J e c = rawAdjoinedMerge F O J e c * O.res.ι := by
    intro c
    rw [hm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, rawAdjoinedMerge_regular, Matrix.mul_assoc, Matrix.mul_assoc,
      O.res.iso, Matrix.mul_one]
  have hcomm : O.res.ι * O.res.ιᴴ * rightMulM (F.frameMul O.sort) v =
      rightMulM (F.frameMul O.sort) v * (O.res.ι * O.res.ιᴴ) :=
    rightMulM_commute _ _ (CodeFamily.SlotResolution.frameMul_regular_left O.res) v
  have hblock : ∀ c c', (mergeCoord F O J e c)ᴴ * X * mergeCoord F O J e c' = if c = c' then B else 0 := by
    intro c c'
    have e1 : (mergeCoord F O J e c)ᴴ * X * mergeCoord F O J e c' =
        O.res.ιᴴ * (rawAdjoinedMerge F O J e c)ᴴ * rightMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) w *
          (rawAdjoinedMerge F O J e c' * O.res.ι) := by
      have h1 : (mergeCoord F O J e c)ᴴ * (adjoinedIota F O J e)ᴴ = O.res.ιᴴ * (rawAdjoinedMerge F O J e c)ᴴ := by
        rw [← conjTranspose_mul, hreg, conjTranspose_mul]
      rw [hX, ← hreg c']
      simp only [← Matrix.mul_assoc]
      rw [h1]
    have e2 : (rawAdjoinedMerge F O J e c)ᴴ * rightMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) w =
        rightMulM (F.frameMul O.sort) v * (rawAdjoinedMerge F O J e c)ᴴ := by
      rw [rightMulM_intertwine _ _ _ (rawAdjoinedMerge_adjoint_mul_frameMul F O J e c) w, hw]
    rw [e1, Matrix.mul_assoc (O.res.ιᴴ), e2]
    by_cases hc : c = c'
    · subst hc
      simp only [↓reduceIte]
      rw [hB, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (rawAdjoinedMerge F O J e c)ᴴ,
        rawAdjoinedMerge_adjoint_mul_self, Matrix.one_mul, ← Matrix.mul_assoc]
    · simp only [hc, ↓reduceIte]
      have horth : O.res.ιᴴ * (rawAdjoinedMerge F O J e c)ᴴ * (rawAdjoinedMerge F O J e c' * O.res.ι) = 0 := by
        have h := mergeCoord_adjoint_mul F O J e c c'
        simp only [hc, ↓reduceIte] at h
        have h1 : O.res.ιᴴ * (rawAdjoinedMerge F O J e c)ᴴ = (mergeCoord F O J e c)ᴴ * (adjoinedIota F O J e)ᴴ := by
          rw [← conjTranspose_mul, ← hreg, conjTranspose_mul]
        rw [h1, ← hreg c', Matrix.mul_assoc, ← Matrix.mul_assoc (adjoinedIota F O J e)ᴴ, adjoinedIota_iso,
          Matrix.one_mul, h]
      have hι : O.res.ιᴴ * rightMulM (F.frameMul O.sort) v =
          O.res.ιᴴ * rightMulM (F.frameMul O.sort) v * O.res.ι * O.res.ιᴴ := by
        rw [Matrix.mul_assoc _ O.res.ι, Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          O.res.iso, Matrix.one_mul]
      rw [← Matrix.mul_assoc O.res.ιᴴ, hι]
      simp only [Matrix.mul_assoc] at horth ⊢
      rw [horth, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero]
  have hsum := mergeCoord_sum F O J e
  calc X = (∑ c, mergeCoord F O J e c * (mergeCoord F O J e c)ᴴ) * X *
        (∑ c', mergeCoord F O J e c' * (mergeCoord F O J e c')ᴴ) := by rw [hsum, Matrix.one_mul, Matrix.mul_one]
    _ = ∑ c, ∑ c', mergeCoord F O J e c * ((mergeCoord F O J e c)ᴴ * X * mergeCoord F O J e c') *
          (mergeCoord F O J e c')ᴴ := by
        rw [Matrix.sum_mul, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun c' _ => ?_
        simp only [Matrix.mul_assoc]
    _ = _ := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single c]
        · rw [hblock]
          simp only [↓reduceIte]
        · intro c' _ hc'
          rw [hblock]
          simp only [Ne.symm hc', ↓reduceIte, Matrix.mul_zero, Matrix.zero_mul]
        · intro h
          exact absurd (Finset.mem_univ _) h

end SymPlGH.Evaluation.Odd
