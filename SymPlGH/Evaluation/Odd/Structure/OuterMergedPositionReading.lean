module

public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedMergePoints
public import SymPlGH.Evaluation.Odd.Structure.RightMulCompress
public import SymPlGH.Evaluation.Odd.Structure.OuterCellTrace
public import SymPlGH.Evaluation.Frames.SlotImageLiteral
public import SymPlGH.Core.RawMergesPairWirePoint

/-!
# The merged readings of the positions of the pairs (Lemmas 13.19 and 15.17)

Lemma 13.19 (the merges copy slots into new wires; the opened readers `Σ_x R(h_x) ⊗ ρ_x`), Lemma 15.17
(`F_R(X_)` is the direct sum over the position pairs `c` of the transported `X^c`; the physical pair read at the
reference classes, the `Y_(ij)` over the middle positions `c` summing to the identity).

For a code family `F` on two sorts with an outer opening `O` and a finite type `J` of adjoined pairs:

* `compSlotImage_fun`, `rightMulM_compSlotImage`: the compressed image of a point at a slot is the compression of the
  literal slot point, and its right multiplication the compression of the right multiplication of the frame;
* `rawAdjoinedMerge_adjoint_mulVec_newFst`, `rawAdjoinedMerge_adjoint_mulVec_newSnd`: **the adjoint of the raw merge
  at the position pairs `c` carries a point at a wire of the pair `j` to the same point at the old slot of `c j`**;
* `adjoinedIota_rightMulM_merges_dep`: a right multiplication of the frame with the pairs whose vector the adjoint of
  the merge at `c` carries to `v c` splits over the merges, `ι′ᴴ R_w ι′ = Σ_c m_c (ιᴴ R_(v c) ι) m_cᴴ`;
* `pairReading O c f`: **the reading of a pair of slots at the point pair `f`**, the right multiplications by the
  images of `f.2` at the slot of sort `true` and of `f.1` at the slot of sort `false`;
  `openedRight_pairPosition`: the right action of the product of the positions of the points `p false`, `p true` at
  the two slots of `c` on an opening is `Σ_f pairReading c f ⊗ (B^false_(p false ← f.1) B^true_(p true ← f.2))ᴴ`;
* `mergedPairReading J j f`: the right multiplications of the frame with the pairs by the points of `f` at the two
  wires of the pair `j`, compressed; `sum_merge_pairReading`: **the readings of the pair of slots `c j`, merged over
  `c`, are the reading of the pair `j` in the frame with the pairs**, the same for every `c`;
  `sum_merge_pairReading_kron`: the same beside any family of matrices.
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

/-! ### Compressed slot images -/

/-- **The compressed image of a point at a slot is the compression of the literal slot point.** -/
theorem compSlotImage_fun (j : Fin (O.n + 2)) (t : F.Pt) :
    (fun i => F.compSlotImage O.sort O.res t j i ()) = O.res.ιᴴ *ᵥ tupSlotPoint F O.sort j t := by
  obtain ⟨s, x⟩ := t
  have h1 : F.compSlotImage O.sort O.res ⟨s, x⟩ j = O.res.ιᴴ * F.slotImageOn O.sort j ⟨s, x⟩ := rfl
  rw [CodeFamily.slotImageOn_eq_regular, ← O.res.range, ← Matrix.mul_assoc, ← Matrix.mul_assoc, O.res.iso,
    Matrix.one_mul] at h1
  funext i
  rw [h1]
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id]
  refine Finset.sum_congr rfl fun u _ => ?_
  first | (refine congrArg (HMul.hMul _) ?_; rfl) | (refine congrArg (HSMul.hSMul _) ?_; rfl) | congr 1

/-- **The right multiplication by a compressed slot image is the compression of the right multiplication of the
frame by the literal slot point.** -/
theorem rightMulM_compSlotImage (j : Fin (O.n + 2)) (t : F.Pt) :
    rightMulM O.mul (fun i => F.compSlotImage O.sort O.res t j i ()) =
      O.res.ιᴴ * rightMulM (F.frameMul O.sort) (tupSlotPoint F O.sort j t) * O.res.ι := by
  rw [compSlotImage_fun, compress_rightMulM (F.frameMul O.sort) O.res.ι O.res.iso
    (CodeFamily.SlotResolution.frameMul_regular_right O.res), ← CodeFamily.SlotResolution.compMulOf_eq]

/-! ### The adjoints of the merges at the new wires -/

/-- **The adjoint of the raw merges of `p` numbered pairs carries a point at the wire of sort `false` of the pair `j`
to the same point at the old slot of sort `false` of `c j`.** -/
theorem rawAdjoinedMergeOn_adjoint_mulVec_newFst (p : ℕ) (c : Fin p → PositionPair F O) (j : ℕ) (hj : j < p)
    (t : F.Pt) :
    (rawAdjoinedMergeOn F O p c)ᴴ *ᵥ tupSlotPoint F (adjoinedSort F O p) ⟨O.n + 2 + 2 * j, by omega⟩ t =
      tupSlotPoint F O.sort (pairSlots F O (c ⟨j, hj⟩)).1 t := by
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
    rawPairMerges_adjoint_mulVec_newFst F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_flip p _ j hj]

/-- **The adjoint of the raw merges of `p` numbered pairs carries a point at the wire of sort `true` of the pair `j`
to the same point at the old slot of sort `true` of `c j`.** -/
theorem rawAdjoinedMergeOn_adjoint_mulVec_newSnd (p : ℕ) (c : Fin p → PositionPair F O) (j : ℕ) (hj : j < p)
    (t : F.Pt) :
    (rawAdjoinedMergeOn F O p c)ᴴ *ᵥ tupSlotPoint F (adjoinedSort F O p) ⟨O.n + 3 + 2 * j, by omega⟩ t =
      tupSlotPoint F O.sort (pairSlots F O (c ⟨j, hj⟩)).2 t := by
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
    rawPairMerges_adjoint_mulVec_newSnd F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_flip p _ j hj]

section Pairs

variable (J : Type) [Fintype J] [DecidableEq J] (e : J ≃ Fin (Fintype.card J))

/-- The wire of sort `false` of the pair `j` in the frame with the pairs `J`. -/
abbrev newWireFst (j : J) : Fin (O.n + 2 * Fintype.card J + 2) :=
  ⟨O.n + 2 + 2 * (e j).val, by have := (e j).isLt; omega⟩

/-- The wire of sort `true` of the pair `j` in the frame with the pairs `J`. -/
abbrev newWireSnd (j : J) : Fin (O.n + 2 * Fintype.card J + 2) :=
  ⟨O.n + 3 + 2 * (e j).val, by have := (e j).isLt; omega⟩

/-- Reindexing a family of position pairs through `Fin` and back recovers its value. -/
theorem comp_equivFin_symm_mk (c : J → PositionPair F O) (j : J) :
    (c ∘ (e).symm) ⟨(e j).val, (e j).isLt⟩ = c j := by
  simp

/-- **The adjoint of the raw merge at `c` carries a point at the wire of sort `false` of the pair `j` to the same
point at the old slot of sort `false` of `c j`.** -/
theorem rawAdjoinedMerge_adjoint_mulVec_newFst (c : J → PositionPair F O) (j : J) (t : F.Pt) :
    (rawAdjoinedMerge F O J e c)ᴴ *ᵥ tupSlotPoint F (adjoinedSort F O (Fintype.card J)) (newWireFst F O J e j) t =
      tupSlotPoint F O.sort (pairSlots F O (c j)).1 t := by
  have h := rawAdjoinedMergeOn_adjoint_mulVec_newFst F O (Fintype.card J) (c ∘ (e).symm)
    (e j).val (e j).isLt t
  rw [comp_equivFin_symm_mk] at h
  exact h

/-- **The adjoint of the raw merge at `c` carries a point at the wire of sort `true` of the pair `j` to the same point
at the old slot of sort `true` of `c j`.** -/
theorem rawAdjoinedMerge_adjoint_mulVec_newSnd (c : J → PositionPair F O) (j : J) (t : F.Pt) :
    (rawAdjoinedMerge F O J e c)ᴴ *ᵥ tupSlotPoint F (adjoinedSort F O (Fintype.card J)) (newWireSnd F O J e j) t =
      tupSlotPoint F O.sort (pairSlots F O (c j)).2 t := by
  have h := rawAdjoinedMergeOn_adjoint_mulVec_newSnd F O (Fintype.card J) (c ∘ (e).symm)
    (e j).val (e j).isLt t
  rw [comp_equivFin_symm_mk] at h
  exact h

/-- **A right multiplication of the frame with the pairs whose vector the adjoint of the merge at `c` carries to
`v c` splits over the merges**: `ι′ᴴ R_w ι′ = Σ_c m_c (ιᴴ R_(v c) ι) m_cᴴ`. -/
theorem adjoinedIota_rightMulM_merges_dep (w : F.Tup (adjoinedSort F O (Fintype.card J)) → ℂ)
    (v : (J → PositionPair F O) → F.Tup O.sort → ℂ) (hw : ∀ c, (rawAdjoinedMerge F O J e c)ᴴ *ᵥ w = v c) :
    (adjoinedIota F O J e)ᴴ * rightMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) w * adjoinedIota F O J e =
      ∑ c, mergeCoord F O J e c * (O.res.ιᴴ * rightMulM (F.frameMul O.sort) (v c) * O.res.ι) *
        (mergeCoord F O J e c)ᴴ := by
  set X := (adjoinedIota F O J e)ᴴ * rightMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) w *
    adjoinedIota F O J e with hX
  have hm : ∀ c, mergeCoord F O J e c = (adjoinedIota F O J e)ᴴ * rawAdjoinedMerge F O J e c * O.res.ι := by
    intro c
    rw [mergeCoord, Matrix.mul_assoc, adjoinedMerge_mul_iota, ← Matrix.mul_assoc]
  have hreg : ∀ c, adjoinedIota F O J e * mergeCoord F O J e c = rawAdjoinedMerge F O J e c * O.res.ι := by
    intro c
    rw [hm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, rawAdjoinedMerge_regular, Matrix.mul_assoc, Matrix.mul_assoc,
      O.res.iso, Matrix.mul_one]
  have hcomm : ∀ v' : F.Tup O.sort → ℂ, O.res.ι * O.res.ιᴴ * rightMulM (F.frameMul O.sort) v' =
      rightMulM (F.frameMul O.sort) v' * (O.res.ι * O.res.ιᴴ) := fun v' =>
    rightMulM_commute _ _ (CodeFamily.SlotResolution.frameMul_regular_left O.res) v'
  have hblock : ∀ c c', (mergeCoord F O J e c)ᴴ * X * mergeCoord F O J e c' =
      if c = c' then O.res.ιᴴ * rightMulM (F.frameMul O.sort) (v c) * O.res.ι else 0 := by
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
        rightMulM (F.frameMul O.sort) (v c) * (rawAdjoinedMerge F O J e c)ᴴ := by
      rw [rightMulM_intertwine _ _ _ (rawAdjoinedMerge_adjoint_mul_frameMul F O J e c) w, hw]
    rw [e1, Matrix.mul_assoc (O.res.ιᴴ), e2]
    by_cases hc : c = c'
    · subst hc
      simp only [↓reduceIte]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (rawAdjoinedMerge F O J e c)ᴴ,
        rawAdjoinedMerge_adjoint_mul_self, Matrix.one_mul, ← Matrix.mul_assoc]
    · simp only [hc, ↓reduceIte]
      have horth : O.res.ιᴴ * (rawAdjoinedMerge F O J e c)ᴴ * (rawAdjoinedMerge F O J e c' * O.res.ι) = 0 := by
        have h := mergeCoord_adjoint_mul F O J e c c'
        simp only [hc, ↓reduceIte] at h
        have h1 : O.res.ιᴴ * (rawAdjoinedMerge F O J e c)ᴴ = (mergeCoord F O J e c)ᴴ * (adjoinedIota F O J e)ᴴ := by
          rw [← conjTranspose_mul, ← hreg, conjTranspose_mul]
        rw [h1, ← hreg c', Matrix.mul_assoc, ← Matrix.mul_assoc (adjoinedIota F O J e)ᴴ, adjoinedIota_iso,
          Matrix.one_mul, h]
      have hι : O.res.ιᴴ * rightMulM (F.frameMul O.sort) (v c) =
          O.res.ιᴴ * rightMulM (F.frameMul O.sort) (v c) * O.res.ι * O.res.ιᴴ := by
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

/-- **Merged copies multiply summandwise**: for merges with orthogonal isometric ranges,
`(Σ_c m_c A_c m_cᴴ)(Σ_c m_c B_c m_cᴴ) = Σ_c m_c (A_c B_c) m_cᴴ`. -/
theorem sum_merge_mul_sum_merge (A B : (J → PositionPair F O) → Matrix (Fin O.k) (Fin O.k) ℂ) :
    (∑ c, mergeCoord F O J e c * A c * (mergeCoord F O J e c)ᴴ) *
        (∑ c, mergeCoord F O J e c * B c * (mergeCoord F O J e c)ᴴ) =
      ∑ c, mergeCoord F O J e c * (A c * B c) * (mergeCoord F O J e c)ᴴ := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single c]
  · have h := mergeCoord_adjoint_mul F O J e c c
    simp only [↓reduceIte] at h
    calc mergeCoord F O J e c * A c * (mergeCoord F O J e c)ᴴ * (mergeCoord F O J e c * B c * (mergeCoord F O J e c)ᴴ)
        = mergeCoord F O J e c * A c * ((mergeCoord F O J e c)ᴴ * mergeCoord F O J e c) * B c *
            (mergeCoord F O J e c)ᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  · intro c' _ hc'
    have h := mergeCoord_adjoint_mul F O J e c c'
    simp only [Ne.symm hc', ↓reduceIte] at h
    calc mergeCoord F O J e c * A c * (mergeCoord F O J e c)ᴴ * (mergeCoord F O J e c' * B c' * (mergeCoord F O J e c')ᴴ)
        = mergeCoord F O J e c * A c * ((mergeCoord F O J e c)ᴴ * mergeCoord F O J e c') * B c' *
            (mergeCoord F O J e c')ᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Pairs

/-! ### The reading of a pair of slots -/

section Merged

variable (J : Type) [Fintype J] [DecidableEq J] (e : J ≃ Fin (Fintype.card J))

end Merged

end SymPlGH.Evaluation.Odd
