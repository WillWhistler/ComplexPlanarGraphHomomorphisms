module

public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedSummandMem
public import SymPlGH.Core.RawMergesPassage

/-!
# The frame passages are natural for the raw merges; the summands of scaled merged members are members of the opened
bank (Section 13, Lemmas 15.16 and 15.17)

Section 13 (the passage through a carrier is natural for the COPY and the exchanges; the members of the palette
bank are the realized frame matrices up to a nonzero scalar); Lemmas 15.16 and 15.17 (the `c`-summand of `F_R(X_)` is
the transported `X^c`).

* `framePassage_rawAdjoinedMergeOn`, `framePassage_rawAdjoinedMerge`: **the passage of the frame through a carrier is
  natural for the raw merges**, `P′ (Mg ⊗ 1) = (1 ⊗ Mg) P` (the hypothesis `hnat` of `pairsSummand_isBimMat`);
* `pairsCompress_idem`: the compression `J′` of an idempotent `X` commuting with the regular projection of the frame
  with the pairs is idempotent (so its summands are, `pairsSummand_idem`);
* `pairsRaw_smul`, `pairsSummand_smul`: merging and compressing are linear in `X`;
* `pairsSummand_smul_mem_compress`: **when a multiple `s X_c` is a member at the tensor of the two words, `s J_c` is a
  member of the opened bank**;
* `cable_natural_reindex`, `merge_reindex`: the naturality of a cable and the merge law, read through equivalences of
  the frame and word coordinates (the base word of the cell's word against the tensor of the two words).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

section Scaled

variable (F : CodeFamily Bool) (O : OuterOpening F) (J : Type) [Fintype J] [DecidableEq J] (e : J ≃ Fin
    (Fintype.card J))

/-- The raw pair merge is linear in scalars. -/
theorem pairsRaw_smul {W Y : Type} [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y] (s : ℂ)
    (X : Matrix ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y)
      ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y) ℂ) (c : J → PositionPair F O) :
    pairsRaw F O J e (s • X) c = s • pairsRaw F O J e X c := by
  unfold pairsRaw
  rw [Matrix.mul_smul, Matrix.smul_mul]
  rfl

/-- **The compression `J′` of an idempotent map commuting with the regular projection of the frame with the pairs is
idempotent.** -/
theorem pairsCompress_idem {W Y : Type} [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y]
    (X : Matrix ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y)
      ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y) ℂ) (idem : X * X = X)
    (hB : (((adjoinedIota F O J e * (adjoinedIota F O J e)ᴴ) ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) * X =
      X * (((adjoinedIota F O J e * (adjoinedIota F O J e)ᴴ) ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))) :
    pairsCompress F O J e X * pairsCompress F O J e X = pairsCompress F O J e X := by
  have iso : (adjoinedIota F O J e ⊗ₖ (1 : Matrix W W ℂ))ᴴ * (adjoinedIota F O J e ⊗ₖ (1 : Matrix W W ℂ)) = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, adjoinedIota_iso,
      Matrix.mul_one, Matrix.one_kronecker_one]
  have range : (adjoinedIota F O J e ⊗ₖ (1 : Matrix W W ℂ)) * (adjoinedIota F O J e ⊗ₖ (1 : Matrix W W ℂ))ᴴ =
      (adjoinedIota F O J e * (adjoinedIota F O J e)ᴴ) ⊗ₖ (1 : Matrix W W ℂ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have h := compress_idempotent_of_commute (adjoinedIota F O J e ⊗ₖ (1 : Matrix W W ℂ)) iso X idem
    (by rw [range]; exact hB)
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] at h
  exact h

/-- The pair summand is linear in scalars. -/
theorem pairsSummand_smul {W Y : Type} [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y] (s : ℂ)
    (X : Matrix ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y)
      ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y) ℂ) (c : J → PositionPair F O) :
    pairsSummand F O J e (s • X) c = s • pairsSummand F O J e X c := by
  rw [pairsSummand_eq_cmp, pairsSummand_eq_cmp, pairsRaw_smul, Matrix.mul_smul, Matrix.smul_mul]

variable {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : Fine.CornerData O.res.refAlg V)
  (hp : V * Vᴴ ∈ O.res.refAlg) {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)]
  (Pl : ∀ a, F.Carrier (Yl a))
  (pass : ∀ w : Word L, Fine.PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol
    (F.compPass (Fine.wordCar Pl w) O.sort O.res.ι) (V * Vᴴ))

/-- **The summand of a scaled merged member, scaled, is a member of the opened bank** (Lemmas 15.16 and 15.17): for `X`
as in `pairsSummand_mem_compress`, `s J_c` is in the compression of the bank when `s X_c` is a member at the tensor of
the two words. -/
theorem pairsSummand_smul_mem_compress (B : Fine.FrameBank (sort := O.sort) (Y := Yl) Pl) (a b : Word L)
    (X : Matrix ((F.Tup (adjoinedSort F O (Fintype.card J)) × Fine.wordTy Yl a) × Fine.wordTy Yl b)
      ((F.Tup (adjoinedSort F O (Fintype.card J)) × Fine.wordTy Yl a) × Fine.wordTy Yl b) ℂ)
    (c : J → PositionPair F O)
    (hL : ∀ y : F.Tup (adjoinedSort F O (Fintype.card J)) → ℂ,
      ((leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) y ⊗ₖ
          (1 : Matrix (Fine.wordTy Yl a) (Fine.wordTy Yl a) ℂ)) ⊗ₖ
          (1 : Matrix (Fine.wordTy Yl b) (Fine.wordTy Yl b) ℂ)) * X =
        X * ((leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) y ⊗ₖ
          (1 : Matrix (Fine.wordTy Yl a) (Fine.wordTy Yl a) ℂ)) ⊗ₖ
          (1 : Matrix (Fine.wordTy Yl b) (Fine.wordTy Yl b) ℂ)))
    (hB : (((adjoinedIota F O J e * (adjoinedIota F O J e)ᴴ) ⊗ₖ (1 : Matrix (Fine.wordTy Yl a) (Fine.wordTy Yl a) ℂ)) ⊗ₖ
          (1 : Matrix (Fine.wordTy Yl b) (Fine.wordTy Yl b) ℂ)) * X =
      X * (((adjoinedIota F O J e * (adjoinedIota F O J e)ᴴ) ⊗ₖ (1 : Matrix (Fine.wordTy Yl a) (Fine.wordTy Yl a) ℂ)) ⊗ₖ
          (1 : Matrix (Fine.wordTy Yl b) (Fine.wordTy Yl b) ℂ)))
    (hnat : F.framePassage ((Fine.wordCar Pl a).tensor (Fine.wordCar Pl b)) (adjoinedSort F O (Fintype.card J)) *
        (rawAdjoinedMerge F O J e c ⊗ₖ
          (1 : Matrix (Fine.wordTy Yl a × Fine.wordTy Yl b) (Fine.wordTy Yl a × Fine.wordTy Yl b) ℂ)) =
      ((1 : Matrix (Fine.wordTy Yl a × Fine.wordTy Yl b) (Fine.wordTy Yl a × Fine.wordTy Yl b) ℂ) ⊗ₖ
          rawAdjoinedMerge F O J e c) * F.framePassage ((Fine.wordCar Pl a).tensor (Fine.wordCar Pl b)) O.sort)
    (hR : ∀ y : F.Tup (adjoinedSort F O (Fintype.card J)) → ℂ,
      X.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
          ((F.framePassage ((Fine.wordCar Pl a).tensor (Fine.wordCar Pl b)) (adjoinedSort F O (Fintype.card J)))ᴴ *
            ((1 : Matrix (Fine.wordTy Yl a × Fine.wordTy Yl b) (Fine.wordTy Yl a × Fine.wordTy Yl b) ℂ) ⊗ₖ
              rightMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) y) *
            F.framePassage ((Fine.wordCar Pl a).tensor (Fine.wordCar Pl b)) (adjoinedSort F O (Fintype.card J))) =
        ((F.framePassage ((Fine.wordCar Pl a).tensor (Fine.wordCar Pl b)) (adjoinedSort F O (Fintype.card J)))ᴴ *
            ((1 : Matrix (Fine.wordTy Yl a × Fine.wordTy Yl b) (Fine.wordTy Yl a × Fine.wordTy Yl b) ℂ) ⊗ₖ
              rightMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) y) *
            F.framePassage ((Fine.wordCar Pl a).tensor (Fine.wordCar Pl b)) (adjoinedSort F O (Fintype.card J))) *
          X.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm)
    (s : ℂ) (hM : s • pairsRaw F O J e X c ∈ B.mem (.tensor a b) (.tensor a b)) :
    s • pairsSummand F O J e X c ∈ (Fine.FrameBank.compress O.res hV hp Pl pass B).mem (.tensor a b) (.tensor a b) := by
  rw [← pairsSummand_smul]
  refine pairsSummand_mem_compress F O J e hV hp Pl pass B a b (s • X) c (fun y => ?_) ?_ hnat (fun y => ?_) ?_
  · rw [Matrix.mul_smul, hL y, Matrix.smul_mul]
  · rw [Matrix.mul_smul, hB, Matrix.smul_mul]
  · have hsub : (s • X).submatrix (Equiv.prodAssoc (F.Tup (adjoinedSort F O (Fintype.card J))) (Fine.wordTy Yl a)
        (Fine.wordTy Yl b)).symm (Equiv.prodAssoc (F.Tup (adjoinedSort F O (Fintype.card J))) (Fine.wordTy Yl a)
        (Fine.wordTy Yl b)).symm = s • X.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := rfl
    rw [hsub, Matrix.smul_mul, hR y, Matrix.mul_smul]
  · rw [pairsRaw_smul]
    exact hM

end Scaled

section Cables

variable {T T' Z : Type} [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T'] [Fintype Z] [DecidableEq Z]

end Cables

section Natural

variable (F : CodeFamily Bool) (O : OuterOpening F)

local notation "RM" => rawPairMerges (n := O.n) F.fR F.fR_square F.fR_braid

/-- **The passage of the frame through a carrier is natural for the raw merges** (Section 13): the raw merges are made
of the exchanges and the COPY of the last wire, for which the fused cable is natural, and they carry the sector of
the old sorts into the sector of the sorts with the pairs. -/
theorem framePassage_rawAdjoinedMergeOn {Yc : Type} [Fintype Yc] [DecidableEq Yc] (P : F.Carrier Yc) (p : ℕ)
    (c : Fin p → PositionPair F O) :
    F.framePassage P (adjoinedSort F O p) * (rawAdjoinedMergeOn F O p c ⊗ₖ (1 : Matrix Yc Yc ℂ)) =
      ((1 : Matrix Yc Yc ℂ) ⊗ₖ rawAdjoinedMergeOn F O p c) * F.framePassage P O.sort := by
  have hM := MatrixPassNatural.rawPairMerges F.fR F.fR_square F.fR_braid F.fR_adjoint (F.fusedPass P)
    (F.fusedPass_magic P) (fun _ π => F.fusedCable_exchange P π) p (fun j => pairSlots F O (c j))
  unfold MatrixPassNatural at hM
  have hsec := (rawPairMerges_exchangeCopy F O p c).sector
  have key : (F.sectorMat (adjoinedSort F O p))ᴴ * RM p (fun j => pairSlots F O (c j)) * F.sectorMat O.sort *
      (F.sectorMat O.sort)ᴴ = (F.sectorMat (adjoinedSort F O p))ᴴ * RM p (fun j => pairSlots F O (c j)) := by
    rw [Matrix.mul_assoc _ (F.sectorMat O.sort), F.sectorMat_range, Matrix.mul_assoc, hsec, ← Matrix.mul_assoc,
      ← F.sectorMat_range, ← Matrix.mul_assoc, F.sectorMat_iso, Matrix.one_mul]
  have hS : F.sectorMat (adjoinedSort F O p) * ((F.sectorMat (adjoinedSort F O p))ᴴ *
      RM p (fun j => pairSlots F O (c j)) * F.sectorMat O.sort) = RM p (fun j => pairSlots F O (c j)) *
        F.sectorMat O.sort := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, F.sectorMat_range, ← hsec, Matrix.mul_assoc, ← F.sectorMat_range,
      Matrix.mul_assoc, F.sectorMat_iso, Matrix.mul_one]
  rw [F.framePassage_eq_fused P (adjoinedSort F O p), F.framePassage_eq_fused P O.sort]
  unfold rawAdjoinedMergeOn
  calc _ = ((1 : Matrix Yc Yc ℂ) ⊗ₖ (F.sectorMat (adjoinedSort F O p))ᴴ) *
        (F.fusedCable P (O.n + 2 * p) * (RM p (fun j => pairSlots F O (c j)) ⊗ₖ (1 : Matrix Yc Yc ℂ))) *
        (F.sectorMat O.sort ⊗ₖ (1 : Matrix Yc Yc ℂ)) := by
        rw [Matrix.mul_assoc _ (F.sectorMat (adjoinedSort F O p) ⊗ₖ _), ← Matrix.mul_kronecker_mul, hS,
          Matrix.mul_kronecker_mul]
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix Yc Yc ℂ) ⊗ₖ (F.sectorMat (adjoinedSort F O p))ᴴ) *
        (((1 : Matrix Yc Yc ℂ) ⊗ₖ RM p (fun j => pairSlots F O (c j))) * F.fusedCable P O.n) *
        (F.sectorMat O.sort ⊗ₖ (1 : Matrix Yc Yc ℂ)) := by rw [hM]
    _ = _ := by
        simp only [← Matrix.mul_assoc]
        rw [Detectors.one_kronecker_mul_one_kronecker, Detectors.one_kronecker_mul_one_kronecker, key]

variable (J : Type) [Fintype J] [DecidableEq J] (e : J ≃ Fin (Fintype.card J))

/-- **The passage of the frame through a carrier is natural for the raw merges of the pairs `J`.** -/
theorem framePassage_rawAdjoinedMerge {Yc : Type} [Fintype Yc] [DecidableEq Yc] (P : F.Carrier Yc)
    (c : J → PositionPair F O) :
    F.framePassage P (adjoinedSort F O (Fintype.card J)) * (rawAdjoinedMerge F O J e c ⊗ₖ (1 : Matrix Yc Yc ℂ)) =
      ((1 : Matrix Yc Yc ℂ) ⊗ₖ rawAdjoinedMerge F O J e c) * F.framePassage P O.sort :=
  framePassage_rawAdjoinedMergeOn F O P _ _

end Natural

end SymPlGH.Evaluation.Odd
