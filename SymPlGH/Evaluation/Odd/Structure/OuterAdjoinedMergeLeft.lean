module

public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedCableNatural
public import SymPlGH.Evaluation.Frames.FusedCopyProduct
public import SymPlGH.Evaluation.Odd.Fine.RestrictReference
public import SymPlGH.Evaluation.Odd.Fine.ColInduce
public import SymPlGH.Core.Physical.PhysicalRawRegular

/-!
# The merges are algebra maps passing the regular projection; the summands are regular and commute with the left
multiplications of the old reference (Lemma 15.17)

The map `m_A : K → A` is a coisometric algebra map whose initial projection is the central summand of equal
slots, checked in the symmetric code functor on coordinate copies; the old slot maps into it by the relative unit, a
unital algebra map; the `c`-summand of `F_R(X_)` is the transported `X^c` over `R`, with its passage, and the
projection commutes with them in the orbit sense (Lemmas 13.19 and 15.17).

* `leftMulM_intertwine`: an algebra map `A` (`A m = m′ (A ⊗ A)`) carries the left multiplication by `w` to the left
  multiplication by `A w`;
* `rawAdjoinedMerge_mul_frameMul`, `rawAdjoinedMerge_adjoint_mul_frameMul`, `rawAdjoinedMerge_adjoint_mul_self`:
  **the raw merges of the pairs are isometric algebra maps** from the old frame to the frame with the pairs, with
  multiplicative adjoints (they are made of exchanges and COPYs of the last wire, `FusedCopyProduct`);
* `rawAdjoinedMergeOn_regular`, `rawAdjoinedMerge_regular`: **the raw merges carry the regular projection of the old
  frame to that of the frame with the pairs**, `ι′ι′ᴴ Mg = Mg ιιᴴ` (`rawPairMerges_regular`);
* `conj_commute_of_intertwine`: the conjugate of a map commuting with `L′ ⊗ 1 ⊗ 1`, by an `A` with `A L = L′ A` and
  `Aᴴ L′ = L Aᴴ`, commutes with `L ⊗ 1 ⊗ 1`;
* `pairsRaw`: the map merged by the raw merges, `X_c = (Mg ⊗ 1 ⊗ 1)ᴴ X (Mg ⊗ 1 ⊗ 1)`, on the old frame beside the
  tensor of the two words; `pairsSummand_eq_cmp`: the summand `J_c` is its compression to the old regular coordinates;
* `pairsRaw_leftMulM_commute`, `pairsSummand_leftLin`: **`X_c` commutes with the left multiplications of the old
  frame, and `J_c` with those of the old reference** (`LeftLin`), for `X` commuting with the left multiplications of
  the frame with the pairs;
* `pairsRaw_regular`: **`X_c` commutes with the regular projection of the old frame**, for `X` commuting with that of
  the frame with the pairs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

section Generic

variable {G H : Type} [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]

/-- The left multiplication by `w` is the product with `w ⊗ 1`. -/
theorem leftMulM_eq_mul (m : Matrix G (G × G) ℂ) (w : G → ℂ) :
    leftMulM m w = m * Matrix.of (fun (p : G × G) (k : G) => w p.1 * if p.2 = k then 1 else 0) := by
  ext i k
  simp only [leftMulM, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq' Finset.univ k, ite_eq_left (Finset.mem_univ _)]

/-- **An algebra map carries left multiplications to left multiplications**: if `A m = m′ (A ⊗ A)`, then
`A L_m(w) = L_{m′}(A w) A`. -/
theorem leftMulM_intertwine (A : Matrix H G ℂ) (m : Matrix G (G × G) ℂ) (m' : Matrix H (H × H) ℂ)
    (h : A * m = m' * (A ⊗ₖ A)) (w : G → ℂ) : A * leftMulM m w = leftMulM m' (A *ᵥ w) * A := by
  have hk : (A ⊗ₖ A) * Matrix.of (fun (p : G × G) (k : G) => w p.1 * if p.2 = k then 1 else 0) =
      Matrix.of (fun (p : H × H) (k : H) => (A *ᵥ w) p.1 * if p.2 = k then 1 else 0) * A := by
    ext ⟨b, c⟩ k
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.of_apply, Matrix.mulVec,
      dotProduct, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq Finset.univ c, ite_eq_left (Finset.mem_univ _), Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_ite_eq' Finset.univ k, ite_eq_left (Finset.mem_univ _)]
    ring
  rw [leftMulM_eq_mul, leftMulM_eq_mul, ← Matrix.mul_assoc, h, Matrix.mul_assoc, hk, Matrix.mul_assoc]

variable {W Y : Type} [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y]

/-- Products of matrices of the form `(B ⊗ 1) ⊗ 1` multiply in the first factor. -/
theorem kronecker_one_one_mul {G' : Type} [Fintype G'] [DecidableEq G'] (B : Matrix H G ℂ) (C : Matrix G G' ℂ) :
    ((B ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) * ((C ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((B * C) ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]

/-- The adjoint of `(B ⊗ 1) ⊗ 1` is `(Bᴴ ⊗ 1) ⊗ 1`. -/
theorem kronecker_one_one_adjoint (B : Matrix H G ℂ) :
    ((B ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ = (Bᴴ ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ) := by
  rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, conjTranspose_one]

/-- **The conjugate of a map commuting with `L′ ⊗ 1 ⊗ 1` commutes with `L ⊗ 1 ⊗ 1`**, by an `A` with `A L = L′ A` and
`Aᴴ L′ = L Aᴴ`. -/
theorem conj_commute_of_intertwine (A : Matrix H G ℂ) (L : Matrix G G ℂ) (L' : Matrix H H ℂ)
    (hA : A * L = L' * A) (hA' : Aᴴ * L' = L * Aᴴ) (X : Matrix ((H × W) × Y) ((H × W) × Y) ℂ)
    (hX : ((L' ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) * X =
      X * ((L' ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))) :
    ((L ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        (((A ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * X * ((A ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))) =
      (((A ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * X * ((A ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))) *
        ((L ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  rw [kronecker_one_one_adjoint]
  calc ((L ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        (((Aᴴ ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) * X * ((A ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)))
      = ((Aᴴ ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) *
          (((L' ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) * X) *
          ((A ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, kronecker_one_one_mul, ← hA', ← kronecker_one_one_mul]
        simp only [Matrix.mul_assoc]
    _ = ((Aᴴ ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) * X *
          (((L' ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) *
            ((A ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))) := by
        rw [hX]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [kronecker_one_one_mul, ← hA, ← kronecker_one_one_mul]; simp only [Matrix.mul_assoc]

/-- A commutation beside two identities, read beside the identity of their product. -/
theorem commute_kronecker_one_one_assoc (L : Matrix H H ℂ) (Z : Matrix ((H × W) × Y) ((H × W) × Y) ℂ)
    (h : ((L ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) * Z =
      Z * ((L ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))) :
    (L ⊗ₖ (1 : Matrix (W × Y) (W × Y) ℂ)) * Z.submatrix (Equiv.prodAssoc H W Y).symm (Equiv.prodAssoc H W Y).symm =
      Z.submatrix (Equiv.prodAssoc H W Y).symm (Equiv.prodAssoc H W Y).symm *
        (L ⊗ₖ (1 : Matrix (W × Y) (W × Y) ℂ)) := by
  have e := congrArg (Matrix.submatrix · (Equiv.prodAssoc H W Y).symm (Equiv.prodAssoc H W Y).symm) h
  rw [← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc H W Y).symm,
    ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc H W Y).symm, kronecker_one_one_assoc] at e
  exact e

end Generic

section Merges

variable (F : CodeFamily Bool) (O : OuterOpening F)

local notation "RM" => rawPairMerges (n := O.n) F.fR F.fR_square F.fR_braid

/-- **The raw merges are algebra maps** from the old frame to the frame with `p` pairs. -/
theorem rawAdjoinedMergeOn_mul_frameMul (p : ℕ) (c : Fin p → PositionPair F O) :
    rawAdjoinedMergeOn F O p c * F.frameMul O.sort =
      F.frameMul (adjoinedSort F O p) * (rawAdjoinedMergeOn F O p c ⊗ₖ rawAdjoinedMergeOn F O p c) :=
  (rawPairMerges_exchangeCopy F O p c).sectorConj_mul_frameMul

/-- **The adjoints of the raw merges are multiplicative.** -/
theorem rawAdjoinedMergeOn_adjoint_mul_frameMul (p : ℕ) (c : Fin p → PositionPair F O) :
    (rawAdjoinedMergeOn F O p c)ᴴ * F.frameMul (adjoinedSort F O p) =
      F.frameMul O.sort * ((rawAdjoinedMergeOn F O p c)ᴴ ⊗ₖ (rawAdjoinedMergeOn F O p c)ᴴ) :=
  (rawPairMerges_exchangeCopy F O p c).sectorConj_adjoint_mul_frameMul

/-- **The raw merges are isometries.** -/
theorem rawAdjoinedMergeOn_adjoint_mul_self (p : ℕ) (c : Fin p → PositionPair F O) :
    (rawAdjoinedMergeOn F O p c)ᴴ * rawAdjoinedMergeOn F O p c = 1 :=
  (rawPairMerges_exchangeCopy F O p c).sectorConj_adjoint_mul_self

/-- The range of the coordinates of the frame with `p` pairs, read on its sector. -/
theorem adjoinedIotaOn_range (p : ℕ) :
    adjoinedIotaOn F O p * (adjoinedIotaOn F O p)ᴴ = (F.sectorMat (adjoinedSort F O p))ᴴ *
      localizeMatrix (Fin.castLEEmb (by omega : O.n + 2 ≤ O.n + 2 * p + 2)) (F.fQ O.n) *
        F.sectorMat (adjoinedSort F O p) := by
  have h := fusedAdjoinedIota_range F O p
  unfold fusedAdjoinedIota at h
  have hS : (F.sectorMat (adjoinedSort F O p))ᴴ * F.sortProjection (adjoinedSort F O p) =
      (F.sectorMat (adjoinedSort F O p))ᴴ := by
    rw [← F.sectorMat_range, ← Matrix.mul_assoc, F.sectorMat_iso, Matrix.one_mul]
  calc adjoinedIotaOn F O p * (adjoinedIotaOn F O p)ᴴ
      = (F.sectorMat (adjoinedSort F O p))ᴴ * (F.sectorMat (adjoinedSort F O p) * adjoinedIotaOn F O p *
          (F.sectorMat (adjoinedSort F O p) * adjoinedIotaOn F O p)ᴴ) * F.sectorMat (adjoinedSort F O p) := by
        rw [conjTranspose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, F.sectorMat_iso,
          Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc, F.sectorMat_iso, Matrix.mul_one]
    _ = _ := by
        rw [h, ← Matrix.mul_assoc, hS]

/-- **The raw merges carry the old regular projection to the regular projection of the frame with the pairs**:
`ι′ι′ᴴ Mg = Mg ιιᴴ`. -/
theorem rawAdjoinedMergeOn_regular (p : ℕ) (c : Fin p → PositionPair F O) :
    adjoinedIotaOn F O p * (adjoinedIotaOn F O p)ᴴ * rawAdjoinedMergeOn F O p c =
      rawAdjoinedMergeOn F O p c * (O.res.ι * O.res.ιᴴ) := by
  have hsec := (rawPairMerges_exchangeCopy F O p c).sector
  have hreg := rawPairMerges_regular F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural p
    (fun j => pairSlots F O (c j))
  rw [← F.fQ_eq_physical] at hreg
  have hcomm := localizedRegular_sortProjection_adjoined F O p
  rw [← F.fQ_eq_physical] at hcomm
  have hQw := F.fusedRegular_sortProjection O.n O.sort
  have hSv : (F.sectorMat (adjoinedSort F O p))ᴴ * F.sortProjection (adjoinedSort F O p) =
      (F.sectorMat (adjoinedSort F O p))ᴴ := by
    rw [← F.sectorMat_range, ← Matrix.mul_assoc, F.sectorMat_iso, Matrix.one_mul]
  have hSw : F.sortProjection O.sort * F.sectorMat O.sort = F.sectorMat O.sort := by
    rw [← F.sectorMat_range, Matrix.mul_assoc, F.sectorMat_iso, Matrix.mul_one]
  rw [adjoinedIotaOn_range, O.res.range]
  unfold rawAdjoinedMergeOn CodeFamily.regularProjectionOn
  change _ = _ * ((F.sectorMat O.sort)ᴴ * F.fQ O.n * F.sectorMat O.sort)
  calc (F.sectorMat (adjoinedSort F O p))ᴴ *
        localizeMatrix (Fin.castLEEmb (by omega : O.n + 2 ≤ O.n + 2 * p + 2)) (F.fQ O.n) *
        F.sectorMat (adjoinedSort F O p) *
        ((F.sectorMat (adjoinedSort F O p))ᴴ * RM p (fun j => pairSlots F O (c j)) * F.sectorMat O.sort)
      = (F.sectorMat (adjoinedSort F O p))ᴴ *
          (localizeMatrix (Fin.castLEEmb (by omega : O.n + 2 ≤ O.n + 2 * p + 2)) (F.fQ O.n) *
            F.sortProjection (adjoinedSort F O p)) * RM p (fun j => pairSlots F O (c j)) *
          F.sectorMat O.sort := by
        rw [← F.sectorMat_range]; simp only [Matrix.mul_assoc]
    _ = (F.sectorMat (adjoinedSort F O p))ᴴ * F.sortProjection (adjoinedSort F O p) *
          (localizeMatrix (Fin.castLEEmb (by omega : O.n + 2 ≤ O.n + 2 * p + 2)) (F.fQ O.n) *
            RM p (fun j => pairSlots F O (c j))) * F.sectorMat O.sort := by
        rw [hcomm]; simp only [Matrix.mul_assoc]
    _ = (F.sectorMat (adjoinedSort F O p))ᴴ * RM p (fun j => pairSlots F O (c j)) *
          (F.fQ O.n * (F.sortProjection O.sort * F.sectorMat O.sort)) := by
        rw [hSv, hreg, hSw]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← Matrix.mul_assoc (F.fQ O.n), hQw, ← F.sectorMat_range]; simp only [Matrix.mul_assoc]

variable (J : Type) [Fintype J] [DecidableEq J] (e : J ≃ Fin (Fintype.card J))

/-- The raw merge of the adjoined pairs is multiplicative. -/
theorem rawAdjoinedMerge_mul_frameMul (c : J → PositionPair F O) :
    rawAdjoinedMerge F O J e c * F.frameMul O.sort =
      F.frameMul (adjoinedSort F O (Fintype.card J)) * (rawAdjoinedMerge F O J e c ⊗ₖ rawAdjoinedMerge F O J e c) :=
  rawAdjoinedMergeOn_mul_frameMul F O _ _

/-- The adjoint raw merge intertwines the frame multiplications. -/
theorem rawAdjoinedMerge_adjoint_mul_frameMul (c : J → PositionPair F O) :
    (rawAdjoinedMerge F O J e c)ᴴ * F.frameMul (adjoinedSort F O (Fintype.card J)) =
      F.frameMul O.sort * ((rawAdjoinedMerge F O J e c)ᴴ ⊗ₖ (rawAdjoinedMerge F O J e c)ᴴ) :=
  rawAdjoinedMergeOn_adjoint_mul_frameMul F O _ _

/-- The raw merge of the adjoined pairs is an isometry. -/
theorem rawAdjoinedMerge_adjoint_mul_self (c : J → PositionPair F O) :
    (rawAdjoinedMerge F O J e c)ᴴ * rawAdjoinedMerge F O J e c = 1 :=
  rawAdjoinedMergeOn_adjoint_mul_self F O _ _

/-- **The raw merges carry the old regular projection to the regular projection of the frame with the pairs `J`.** -/
theorem rawAdjoinedMerge_regular (c : J → PositionPair F O) :
    adjoinedIota F O J e * (adjoinedIota F O J e)ᴴ * rawAdjoinedMerge F O J e c =
      rawAdjoinedMerge F O J e c * (O.res.ι * O.res.ιᴴ) := by
  have same : adjoinedIota F O J e * (adjoinedIota F O J e)ᴴ =
      adjoinedIotaOn F O (Fintype.card J) * (adjoinedIotaOn F O (Fintype.card J))ᴴ := by
    rw [adjoinedIota_eq, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  rw [same]
  exact rawAdjoinedMergeOn_regular F O _ _

variable {W Y : Type} [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y]

/-- **The map merged by the raw merges at the position pairs `c`**, `X_c = (Mg ⊗ 1 ⊗ 1)ᴴ X (Mg ⊗ 1 ⊗ 1)`, on the old
frame beside the tensor of the two words. -/
def pairsRaw (X : Matrix ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y)
      ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y) ℂ) (c : J → PositionPair F O) :
    Matrix (F.Tup O.sort × (W × Y)) (F.Tup O.sort × (W × Y)) ℂ :=
  (((rawAdjoinedMerge F O J e c ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * X *
    ((rawAdjoinedMerge F O J e c ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))).submatrix
    (Equiv.prodAssoc (F.Tup O.sort) W Y).symm (Equiv.prodAssoc (F.Tup O.sort) W Y).symm

/-- **The summand `J_c` is the compression of `X_c` to the old regular coordinates.** -/
theorem pairsSummand_eq_cmp
    (X : Matrix ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y)
      ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y) ℂ) (c : J → PositionPair F O) :
    pairsSummand F O J e X c = (O.res.ιᴴ ⊗ₖ (1 : Matrix (W × Y) (W × Y) ℂ)) * pairsRaw F O J e X c *
      (O.res.ι ⊗ₖ (1 : Matrix (W × Y) (W × Y) ℂ)) := by
  rw [pairsSummand_eq_raw, conjTranspose_kronecker O.res.ι (1 : Matrix W W ℂ), conjTranspose_one,
    ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc (F.Tup O.sort) W Y).symm,
    ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc (F.Tup O.sort) W Y).symm,
    kronecker_one_one_assoc, kronecker_one_one_assoc]
  rfl

/-- **The map merged by the raw merges commutes with the left multiplications of the old frame**, for a map `X`
commuting with the left multiplications of the frame with the pairs. -/
theorem pairsRaw_leftMulM_commute
    (X : Matrix ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y)
      ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y) ℂ)
    (hX : ∀ y : F.Tup (adjoinedSort F O (Fintype.card J)) → ℂ,
      ((leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) y ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ
          (1 : Matrix Y Y ℂ)) * X =
        X * ((leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) y ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ
          (1 : Matrix Y Y ℂ)))
    (c : J → PositionPair F O) (v : F.Tup O.sort → ℂ) :
    (leftMulM (F.frameMul O.sort) v ⊗ₖ (1 : Matrix (W × Y) (W × Y) ℂ)) * pairsRaw F O J e X c =
      pairsRaw F O J e X c * (leftMulM (F.frameMul O.sort) v ⊗ₖ (1 : Matrix (W × Y) (W × Y) ℂ)) := by
  have hA := leftMulM_intertwine (rawAdjoinedMerge F O J e c) _ _ (rawAdjoinedMerge_mul_frameMul F O J e c) v
  have hA' := leftMulM_intertwine (rawAdjoinedMerge F O J e c)ᴴ _ _
    (rawAdjoinedMerge_adjoint_mul_frameMul F O J e c) (rawAdjoinedMerge F O J e c *ᵥ v)
  rw [Matrix.mulVec_mulVec, rawAdjoinedMerge_adjoint_mul_self, Matrix.one_mulVec] at hA'
  exact commute_kronecker_one_one_assoc _ _
    (conj_commute_of_intertwine (rawAdjoinedMerge F O J e c) _ _ hA hA' X (hX _))

/-- **Each summand of the compression commutes with the left multiplications of the old reference**
(Lemma 15.17): `J_c` commutes with `L(a) ⊗ 1` for the compressed product of the old frame, for a map `X`
commuting with the left multiplications of the frame with the pairs. -/
theorem pairsSummand_leftLin
    (X : Matrix ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y)
      ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y) ℂ)
    (hX : ∀ y : F.Tup (adjoinedSort F O (Fintype.card J)) → ℂ,
      ((leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) y ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ
          (1 : Matrix Y Y ℂ)) * X =
        X * ((leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) y ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ
          (1 : Matrix Y Y ℂ)))
    (c : J → PositionPair F O) :
    Fine.LeftLin (F.compMulOf O.sort O.res.ι) (pairsSummand F O J e X c) := by
  intro a
  have range := Fine.frameLeft_regular_right O.res (O.res.ι *ᵥ Fine.colVec a)
  have hres := compress_commute_of_conj O.res.ι O.res.iso (leftMulM (F.frameMul O.sort) (O.res.ι *ᵥ Fine.colVec a))
    range _ (pairsRaw_leftMulM_commute F O J e X hX c (O.res.ι *ᵥ Fine.colVec a))
  rw [pairsSummand_eq_cmp, Fine.leftAction_compMulOf]
  exact hres.symm

/-- **The map merged by the raw merges commutes with the regular projection of the old frame**, for a map `X`
commuting with the regular projection of the frame with the pairs (Lemma 15.17). -/
theorem pairsRaw_regular
    (X : Matrix ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y)
      ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y) ℂ)
    (hX : (((adjoinedIota F O J e * (adjoinedIota F O J e)ᴴ) ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) * X =
      X * (((adjoinedIota F O J e * (adjoinedIota F O J e)ᴴ) ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)))
    (c : J → PositionPair F O) :
    pairsRaw F O J e X c * ((O.res.ι * O.res.ιᴴ) ⊗ₖ (1 : Matrix (W × Y) (W × Y) ℂ)) =
      ((O.res.ι * O.res.ιᴴ) ⊗ₖ (1 : Matrix (W × Y) (W × Y) ℂ)) * pairsRaw F O J e X c := by
  have hA := rawAdjoinedMerge_regular F O J e c
  have hA' : (rawAdjoinedMerge F O J e c)ᴴ * (adjoinedIota F O J e * (adjoinedIota F O J e)ᴴ) =
      (O.res.ι * O.res.ιᴴ) * (rawAdjoinedMerge F O J e c)ᴴ := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using congrArg conjTranspose hA
  exact (commute_kronecker_one_one_assoc _ _
    (conj_commute_of_intertwine (rawAdjoinedMerge F O J e c) _ _ hA.symm hA' X hX)).symm

end Merges

end SymPlGH.Evaluation.Odd
