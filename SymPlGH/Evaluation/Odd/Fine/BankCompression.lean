module

public import SymPlGH.Evaluation.Odd.Fine.BimMatTensor
public import SymPlGH.Evaluation.Odd.Fine.OpenedBank
public import SymPlGH.Evaluation.Frames.SlotResolutionPassage

/-!
# An opened bank from a bank of frame matrices by compression to the regular range Lemma 15.16, Lemma 17.24

Lemma 15.16 (an opened map is actual when it is a composite of openings of actual
maps of the palette; a supported actual map is the restriction of an actual map to the ranges of
actual orthogonal projections), Section 13 (the regular part `K = O A` of the frame), Lemma 13.19, Lemma 13.25
(the tensor rule), Lemma 17.24 (restriction there is a single linear map).

The actual maps of the palette at the frame on `sort` and the letters of a word `u` are matrices on
`Tup ⊗ Y_u`, the frame tuples tensored with the coordinates of the letters (`FrameBank`): a set closed
under products, adjoints, the two tensor rules (the second through the passage of the frame,
`framePassage`) and the coherence maps, with finitely many rays at every pair of words. The regular
projection `P = ι ιᴴ` of a slot resolution is not itself such a map. The opened bank
(`FrameBank.compress`) consists of the compressions `(ιᴴ ⊗ 1) M (ι ⊗ 1)` of the members `M` that
commute with `P ⊗ 1` and whose compression is a bimodule matrix. Products of compressions are
compressions of products because `M` commutes with `P ⊗ 1` and `P ι = ι`; the tensor rules commute
with compression because the cable transports the regular pattern (`framePassage_regular`); bimodule
matrices are closed under the tensor rules (`isBimMat_rtensor`, `isBimMat_ltensor`); and the rays of
the compressions are the images of the rays of the members under one linear map.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

section Mats

variable {T K Y Y' Z : Type} [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
  [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] [Fintype Z] [DecidableEq Z]

/-- The passage `c : T ⊗ Z → Z ⊗ T'` on `T ⊗ Z ⊗ Y`, for distinct `T`, `T'`. -/
def passInR {T' : Type} (c : Matrix (Z × T') (T × Z) ℂ) (Y : Type) [DecidableEq Y] :
    Matrix (Z × (T' × Y)) (T × (Z × Y)) ℂ :=
  Matrix.of fun a b => c (a.1, a.2.1) (b.1, b.2.1) * (1 : Matrix Y Y ℂ) a.2.2 b.2.2

/-- The passage matrix in frame coordinates equals its right form. -/
theorem passInMat_eq (c : Matrix (Z × T) (T × Z) ℂ) : passInMat c Y = passInR c Y := rfl

/-- A passage in right form followed by `B ⊗ₖ 1` is the right form of the passage followed by `B ⊗ₖ
    1`. -/
theorem passInR_mul_kron {T' K' : Type} [Fintype K'] (c : Matrix (Z × T') (T × Z) ℂ)
    (B : Matrix T K' ℂ) :
    passInR c Y * (B ⊗ₖ (1 : Matrix (Z × Y) (Z × Y) ℂ)) =
      passInR (c * (B ⊗ₖ (1 : Matrix Z Z ℂ))) Y := by
  ext ⟨z, t', y⟩ ⟨k, z', y'⟩
  simp only [passInR, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    of_apply, Prod.mk.injEq, ite_and]
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero]

/-- `1 ⊗ₖ (A ⊗ₖ 1)` before a passage in right form is the right form of the composite. -/
theorem kron_mul_passInR {T' T'' : Type} [Fintype T'] (c : Matrix (Z × T') (T × Z) ℂ)
    (A : Matrix T'' T' ℂ) :
    ((1 : Matrix Z Z ℂ) ⊗ₖ (A ⊗ₖ (1 : Matrix Y Y ℂ))) * passInR c Y =
      passInR (((1 : Matrix Z Z ℂ) ⊗ₖ A) * c) Y := by
  ext ⟨z, t'', y⟩ ⟨t, z', y'⟩
  simp only [passInR, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    of_apply]
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum, Finset.sum_ite_irrel,
    Finset.sum_const_zero]

/-- `rtensorMat` of a compression is the compression of `rtensorMat`. -/
theorem rtensorMat_compress (M : Matrix (T × Y') (T × Y) ℂ) (A : Matrix T K ℂ) :
    rtensorMat (Aᴴ ⊗ₖ (1 : Matrix Y' Y' ℂ) * M * (A ⊗ₖ (1 : Matrix Y Y ℂ))) Z =
      Aᴴ ⊗ₖ (1 : Matrix (Y' × Z) (Y' × Z) ℂ) * rtensorMat M Z * (A ⊗ₖ (1 : Matrix (Y × Z) (Y × Z) ℂ)) := by
  ext ⟨i, y', z'⟩ ⟨j, y, z⟩
  simp only [rtensorMat, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    of_apply, Prod.mk.injEq, ite_and]
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero]

/-- The right tensor of matrices is multiplicative. -/
theorem rtensorMat_mul {Y'' : Type} [Fintype Y''] [DecidableEq Y''] (M : Matrix (T × Y') (T × Y) ℂ)
    (N : Matrix (T × Y'') (T × Y') ℂ) :
    rtensorMat (N * M) Z = rtensorMat N Z * rtensorMat M Z := by
  ext ⟨i, y', z'⟩ ⟨j, y, z⟩
  simp only [rtensorMat, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, of_apply]
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero]

/-- The right tensor of `A ⊗ₖ 1` is `A ⊗ₖ 1`. -/
theorem rtensorMat_kron (A : Matrix T T ℂ) :
    rtensorMat (A ⊗ₖ (1 : Matrix Y Y ℂ)) Z = A ⊗ₖ (1 : Matrix (Y × Z) (Y × Z) ℂ) := by
  ext ⟨i, y', z'⟩ ⟨j, y, z⟩
  simp only [rtensorMat, kroneckerMap_apply, Matrix.one_apply, of_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

end Mats

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (P : ∀ a, F.Carrier (Y a))
  (pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ))

/-- **A bank of frame matrices** on the words: matrices on `Tup ⊗ Y_u` closed under products,
adjoints, the two tensor rules and the coherence maps, with finitely many rays at every pair of words
(the actual maps of the palette at the frame and the letters, Lemma 17.24). -/
structure FrameBank where
  mem : ∀ u v : Word L, Set (Matrix (F.Tup sort × wordTy Y v) (F.Tup sort × wordTy Y u) ℂ)
  id_mem : ∀ u, (1 : Matrix (F.Tup sort × wordTy Y u) (F.Tup sort × wordTy Y u) ℂ) ∈ mem u u
  comp_mem : ∀ {u v w : Word L} {M N}, M ∈ mem u v → N ∈ mem v w → N * M ∈ mem u w
  adjoint_mem : ∀ {u v : Word L} {M}, M ∈ mem u v → Mᴴ ∈ mem v u
  rtensor_mem : ∀ {u v : Word L} (w : Word L) {M}, M ∈ mem u v →
    rtensorMat M (wordTy Y w) ∈ mem (.tensor u w) (.tensor v w)
  ltensor_mem : ∀ {u v : Word L} (w : Word L) {M}, M ∈ mem u v →
    ltensorMat (F.framePassage (wordCar P w) sort) M ∈ mem (.tensor w u) (.tensor w v)
  assoc_mem : ∀ u v w : Word L,
    ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ
      (CodeFamily.Carrier.assocMat (wordTy Y u) (wordTy Y v) (wordTy Y w))ᴴ :
      Matrix (F.Tup sort × wordTy Y (.tensor u (.tensor v w)))
        (F.Tup sort × wordTy Y (.tensor (.tensor u v) w)) ℂ) ∈
      mem (.tensor (.tensor u v) w) (.tensor u (.tensor v w))
  leftUnitor_mem : ∀ u : Word L,
    ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ (CodeFamily.Carrier.leftUnitorMat (wordTy Y u) :
      Matrix (wordTy Y u) (wordTy Y (.tensor .empty u)) ℂ)) ∈ mem (.tensor .empty u) u
  rightUnitor_mem : ∀ u : Word L,
    ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ (CodeFamily.Carrier.rightUnitorMat (wordTy Y u) :
      Matrix (wordTy Y u) (wordTy Y (.tensor u .empty)) ℂ)) ∈ mem (.tensor u .empty) u
  /-- **Finitely many rays at every pair of words** (the palette bank at fixed charts). -/
  finite : ∀ u v : Word L, (projectiveRay ℂ '' mem u v).Finite

namespace FrameBank

variable {R hV hp P pass}

local notation "D" => wordData R hV hp P pass

/-- The compression `(ιᴴ ⊗ 1) M (ι ⊗ 1)` to the regular range. -/
abbrev cmp {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]
    (M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ) : Matrix (Fin k × Yb) (Fin k × Ya) ℂ :=
  R.ιᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ) * M * (R.ι ⊗ₖ (1 : Matrix Ya Ya ℂ))

/-- A frame matrix commuting with the regular projection. -/
abbrev Regular {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]
    (M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ) : Prop :=
  M * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Ya Ya ℂ)) = ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M

section Laws

variable {Ya Yb Yc : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]
  [Fintype Yc] [DecidableEq Yc]

/-- The regular range projection fixes the regular isometry tensored with the identity. -/
theorem proj_ι {Ya : Type} [Fintype Ya] [DecidableEq Ya] :
    ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Ya Ya ℂ)) * (R.ι ⊗ₖ (1 : Matrix Ya Ya ℂ)) =
      R.ι ⊗ₖ (1 : Matrix Ya Ya ℂ) := by
  rw [← mul_kronecker_mul, Matrix.mul_assoc, R.iso, Matrix.mul_one, Matrix.one_mul]

/-- Compression to the regular range is multiplicative on regular matrices. -/
theorem cmp_mul {M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ}
    {N : Matrix (F.Tup sort × Yc) (F.Tup sort × Yb) ℂ} (hM : Regular (R := R) M) :
    cmp (R := R) N * cmp (R := R) M = cmp (R := R) (N * M) := by
  have e : (R.ι ⊗ₖ (1 : Matrix Yb Yb ℂ)) * (R.ιᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ)) =
      (R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Yb Yb ℂ) := by rw [← mul_kronecker_mul, Matrix.one_mul]
  calc cmp (R := R) N * cmp (R := R) M
      = R.ιᴴ ⊗ₖ (1 : Matrix Yc Yc ℂ) * N * ((R.ι ⊗ₖ (1 : Matrix Yb Yb ℂ)) *
          (R.ιᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ))) * M * (R.ι ⊗ₖ (1 : Matrix Ya Ya ℂ)) := by
        simp only [Matrix.mul_assoc]
    _ = R.ιᴴ ⊗ₖ (1 : Matrix Yc Yc ℂ) * N * (M * (((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Ya Ya ℂ)) *
          (R.ι ⊗ₖ (1 : Matrix Ya Ya ℂ)))) := by
        rw [e, Matrix.mul_assoc _ _ M, ← hM]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [proj_ι]; simp only [Matrix.mul_assoc]

/-- Products of regular matrices are regular. -/
theorem regular_mul {M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ}
    {N : Matrix (F.Tup sort × Yc) (F.Tup sort × Yb) ℂ} (hM : Regular (R := R) M)
    (hN : Regular (R := R) N) : Regular (R := R) (N * M) := by
  unfold Regular at *
  rw [Matrix.mul_assoc, hM, ← Matrix.mul_assoc, hN, Matrix.mul_assoc]

/-- The regular range projection is self-adjoint. -/
theorem proj_herm : (R.ι * R.ιᴴ)ᴴ = R.ι * R.ιᴴ := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose]

/-- Adjoints of regular matrices are regular. -/
theorem regular_adjoint {M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ}
    (hM : Regular (R := R) M) : Regular (R := R) Mᴴ := by
  have h := congrArg conjTranspose hM
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
    conjTranspose_conjTranspose] at h
  exact h.symm

/-- Compression to the regular range commutes with adjoints. -/
theorem cmp_adjoint (M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ) :
    (cmp (R := R) M)ᴴ = cmp (R := R) Mᴴ := by
  simp only [cmp, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
    conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- The compression of `1 ⊗ₖ A` is `1 ⊗ₖ A`. -/
theorem cmp_one_kron (A : Matrix Yb Ya ℂ) :
    cmp (R := R) ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ A) = (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ A := by
  rw [cmp, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, R.iso, Matrix.one_mul,
    Matrix.mul_one]

/-- Matrices `1 ⊗ₖ A` are regular. -/
theorem regular_one_kron (A : Matrix Yb Ya ℂ) :
    Regular (R := R) ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ A) := by
  unfold Regular
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one]

/-- Compression commutes with the right tensor. -/
theorem cmp_rtensor (M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ) (Z : Type) [Fintype Z] [DecidableEq Z] :
    cmp (R := R) (rtensorMat M Z) = rtensorMat (cmp (R := R) M) Z :=
  (rtensorMat_compress M R.ι).symm

/-- Right tensors of regular matrices are regular. -/
theorem regular_rtensor {M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ} (hM : Regular (R := R) M)
    (Z : Type) [Fintype Z] [DecidableEq Z] : Regular (R := R) (rtensorMat M Z) := by
  unfold Regular at *
  rw [← rtensorMat_kron, ← rtensorMat_kron, ← rtensorMat_mul, ← rtensorMat_mul, hM]

section Left

variable {Z : Type} [Fintype Z] [DecidableEq Z] (c : Matrix (Z × F.Tup sort) (F.Tup sort × Z) ℂ)
  (hc : c * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) = ((1 : Matrix Z Z ℂ) ⊗ₖ (R.ι * R.ιᴴ)) * c)

/-- Compressing a crossing by the regular isometry compresses its passage matrix. -/
theorem passIn_compress (Ya : Type) [Fintype Ya] [DecidableEq Ya] :
    passInMat (((1 : Matrix Z Z ℂ) ⊗ₖ R.ιᴴ) * c * (R.ι ⊗ₖ (1 : Matrix Z Z ℂ))) Ya =
      ((1 : Matrix Z Z ℂ) ⊗ₖ (R.ιᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ))) * passInR c Ya *
        (R.ι ⊗ₖ (1 : Matrix (Z × Ya) (Z × Ya) ℂ)) := by
  rw [passInMat_eq, ← passInR_mul_kron, ← kron_mul_passInR]

include hc in
/-- The passage matrix commutes with the regular range projection. -/
theorem passIn_regular (Ya : Type) [Fintype Ya] [DecidableEq Ya] :
    ((1 : Matrix Z Z ℂ) ⊗ₖ ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Ya Ya ℂ))) * passInR c Ya =
      passInR c Ya * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (Z × Ya) (Z × Ya) ℂ)) := by
  rw [kron_mul_passInR, passInR_mul_kron, hc]

include hc in
/-- Left tensors of regular matrices are regular. -/
theorem regular_ltensor {M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ} (hM : Regular (R := R) M) :
    Regular (R := R) (ltensorMat c M) := by
  have hb := passIn_regular (R := R) c hc Yb
  have hb' := congrArg conjTranspose hb
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
    conjTranspose_conjTranspose] at hb'
  have k : ((1 : Matrix Z Z ℂ) ⊗ₖ M) * ((1 : Matrix Z Z ℂ) ⊗ₖ ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Ya Ya ℂ))) =
      ((1 : Matrix Z Z ℂ) ⊗ₖ ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Yb Yb ℂ))) * ((1 : Matrix Z Z ℂ) ⊗ₖ M) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hM]
  unfold Regular ltensorMat
  rw [passInMat_eq, passInMat_eq, Matrix.mul_assoc, ← passIn_regular (R := R) c hc Ya]
  calc (passInR c Yb)ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ M) *
        (((1 : Matrix Z Z ℂ) ⊗ₖ ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Ya Ya ℂ))) * passInR c Ya)
      = (passInR c Yb)ᴴ * (((1 : Matrix Z Z ℂ) ⊗ₖ M) *
          ((1 : Matrix Z Z ℂ) ⊗ₖ ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Ya Ya ℂ)))) * passInR c Ya := by
        simp only [Matrix.mul_assoc]
    _ = (passInR c Yb)ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Yb Yb ℂ))) *
          ((1 : Matrix Z Z ℂ) ⊗ₖ M) * passInR c Ya := by
        rw [k]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hb']; simp only [Matrix.mul_assoc]

include hc in
/-- Compression commutes with the left tensor of regular matrices. -/
theorem cmp_ltensor {M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ} (hM : Regular (R := R) M) :
    ltensorMat (((1 : Matrix Z Z ℂ) ⊗ₖ R.ιᴴ) * c * (R.ι ⊗ₖ (1 : Matrix Z Z ℂ))) (cmp (R := R) M) =
      cmp (R := R) (ltensorMat c M) := by
  have pp : (R.ι * R.ιᴴ) * (R.ι * R.ιᴴ) = R.ι * R.ιᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc R.ιᴴ, R.iso, Matrix.one_mul]
  have abc : (R.ι ⊗ₖ (1 : Matrix Yb Yb ℂ)) * cmp (R := R) M * (R.ιᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ)) =
      M * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Ya Ya ℂ)) := by
    have e₁ : (R.ι ⊗ₖ (1 : Matrix Yb Yb ℂ)) * (R.ιᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ)) =
        (R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Yb Yb ℂ) := by rw [← mul_kronecker_mul, Matrix.one_mul]
    have e₂ : (R.ι ⊗ₖ (1 : Matrix Ya Ya ℂ)) * (R.ιᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ)) =
        (R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Ya Ya ℂ) := by rw [← mul_kronecker_mul, Matrix.one_mul]
    have e₃ : ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Ya Ya ℂ)) * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Ya Ya ℂ)) =
        (R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Ya Ya ℂ) := by rw [← mul_kronecker_mul, pp, Matrix.one_mul]
    calc (R.ι ⊗ₖ (1 : Matrix Yb Yb ℂ)) * cmp (R := R) M * (R.ιᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ))
        = (R.ι ⊗ₖ (1 : Matrix Yb Yb ℂ)) * (R.ιᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M *
            ((R.ι ⊗ₖ (1 : Matrix Ya Ya ℂ)) * (R.ιᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ))) := by
          simp only [cmp, Matrix.mul_assoc]
      _ = _ := by rw [e₁, e₂, ← hM, Matrix.mul_assoc, e₃]
  have mid : ((1 : Matrix Z Z ℂ) ⊗ₖ (R.ιᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ)))ᴴ *
      ((1 : Matrix Z Z ℂ) ⊗ₖ cmp (R := R) M) * ((1 : Matrix Z Z ℂ) ⊗ₖ (R.ιᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ))) =
      ((1 : Matrix Z Z ℂ) ⊗ₖ M) * ((1 : Matrix Z Z ℂ) ⊗ₖ ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Ya Ya ℂ))) := by
    rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, conjTranspose_one,
      conjTranspose_conjTranspose, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, abc,
      Matrix.one_mul, Matrix.one_mul]
  unfold ltensorMat
  rw [passIn_compress, passIn_compress, passInMat_eq, passInMat_eq]
  calc (((1 : Matrix Z Z ℂ) ⊗ₖ (R.ιᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ))) * passInR c Yb *
          (R.ι ⊗ₖ (1 : Matrix (Z × Yb) (Z × Yb) ℂ)))ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ cmp (R := R) M) *
        (((1 : Matrix Z Z ℂ) ⊗ₖ (R.ιᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ))) * passInR c Ya *
          (R.ι ⊗ₖ (1 : Matrix (Z × Ya) (Z × Ya) ℂ)))
      = (R.ι ⊗ₖ (1 : Matrix (Z × Yb) (Z × Yb) ℂ))ᴴ * (passInR c Yb)ᴴ *
          (((1 : Matrix Z Z ℂ) ⊗ₖ (R.ιᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ)))ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ cmp (R := R) M) *
            ((1 : Matrix Z Z ℂ) ⊗ₖ (R.ιᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ)))) * passInR c Ya *
          (R.ι ⊗ₖ (1 : Matrix (Z × Ya) (Z × Ya) ℂ)) := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = (R.ι ⊗ₖ (1 : Matrix (Z × Yb) (Z × Yb) ℂ))ᴴ * (passInR c Yb)ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ M) *
          (((1 : Matrix Z Z ℂ) ⊗ₖ ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Ya Ya ℂ))) * passInR c Ya) *
          (R.ι ⊗ₖ (1 : Matrix (Z × Ya) (Z × Ya) ℂ)) := by
        rw [mid]; simp only [Matrix.mul_assoc]
    _ = (R.ι ⊗ₖ (1 : Matrix (Z × Yb) (Z × Yb) ℂ))ᴴ * (passInR c Yb)ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ M) *
          passInR c Ya * (((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (Z × Ya) (Z × Ya) ℂ)) *
            (R.ι ⊗ₖ (1 : Matrix (Z × Ya) (Z × Ya) ℂ))) := by
        rw [passIn_regular (R := R) c hc Ya]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [proj_ι, conjTranspose_kronecker, conjTranspose_one]
        simp only [cmp, Matrix.mul_assoc]

end Left

end Laws

/-- The frame passage through every word commutes with the regular range projection. -/
theorem compPass_regular (w : Word L) :
    F.framePassage (wordCar P w) sort * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (wordTy Y w) (wordTy Y w) ℂ)) =
      ((1 : Matrix (wordTy Y w) (wordTy Y w) ℂ) ⊗ₖ (R.ι * R.ιᴴ)) * F.framePassage (wordCar P w) sort := by
  rw [R.range]
  exact F.framePassage_regular (wordCar P w) sort

variable (R hV hp P pass)

/-- **The opened bank of a bank of frame matrices**: the compressions to the regular range of the
members commuting with the regular projection, when the compression is a bimodule matrix. -/
def compress (B : FrameBank (sort := sort) (Y := Y) P) : OpenedBank R hV hp P pass where
  mem u v := {g | OpenedCarrierData.IsBimMat (D u) (D v) g ∧
    ∃ M ∈ B.mem u v, Regular (R := R) M ∧ g = cmp (R := R) M}
  bim hg := hg.1
  id_mem u := ⟨OpenedCarrierData.isBimMat_one _, 1, B.id_mem u, by unfold Regular; simp, by
    rw [cmp, Matrix.mul_one, ← mul_kronecker_mul, R.iso, Matrix.one_mul]; exact one_kronecker_one.symm⟩
  comp_mem := by
    rintro u v w _ _ ⟨hg, M, hM, rM, rfl⟩ ⟨hh, N, hN, rN, rfl⟩
    exact ⟨hg.comp hh, N * M, B.comp_mem hM hN, regular_mul rM rN, cmp_mul rM⟩
  adjoint_mem := by
    rintro u v _ ⟨hg, M, hM, rM, rfl⟩
    exact ⟨hg.adjoint, Mᴴ, B.adjoint_mem hM, regular_adjoint rM, cmp_adjoint M⟩
  rtensor_mem := by
    rintro u v w _ ⟨hg, M, hM, rM, rfl⟩
    exact ⟨OpenedCarrierData.isBimMat_rtensor (D u) (D v) (D w) _ (CodeFamily.compPass_tensor R _ _)
        (R.compPass_mul' _) (pass (.tensor u w)) _ (CodeFamily.compPass_tensor R _ _) (R.compPass_mul' _)
        (pass (.tensor v w)) hg,
      rtensorMat M (wordTy Y w), B.rtensor_mem w hM, regular_rtensor rM _, (cmp_rtensor M _).symm⟩
  ltensor_mem := by
    rintro u v w _ ⟨hg, M, hM, rM, rfl⟩
    refine ⟨OpenedCarrierData.isBimMat_ltensor (D w) (D u) (D v) _ (CodeFamily.compPass_tensor R _ _)
        (R.compPass_mul' _) (pass (.tensor w u)) _ (CodeFamily.compPass_tensor R _ _) (R.compPass_mul' _)
        (pass (.tensor w v)) hg,
      _, B.ltensor_mem w hM, regular_ltensor _ (compPass_regular (R := R) (P := P) w) rM, ?_⟩
    exact cmp_ltensor _ (compPass_regular (R := R) (P := P) w) rM
  assoc_mem u v w := by
    have hn := passNatural_of_hom R hV hp
      (CodeFamily.Carrier.Hom.assoc (wordCar P u) (wordCar P v) (wordCar P w)).adjoint
      (pass (.tensor (.tensor u v) w)) (pass (.tensor u (.tensor v w)))
    exact ⟨OpenedCarrierData.isBimMat_opening hn, _, B.assoc_mem u v w, regular_one_kron _,
      (cmp_one_kron _).symm⟩
  leftUnitor_mem u := by
    have hn := passNatural_of_hom R hV hp (CodeFamily.Carrier.hom_unitor (wordCar P u))
      (pass (.tensor .empty u)) (pass u)
    exact ⟨OpenedCarrierData.isBimMat_opening hn, _, B.leftUnitor_mem u, regular_one_kron _,
      (cmp_one_kron _).symm⟩
  rightUnitor_mem u := by
    have hn := passNatural_of_hom R hV hp (CodeFamily.Carrier.hom_rightUnitor (wordCar P u))
      (pass (.tensor u .empty)) (pass u)
    exact ⟨OpenedCarrierData.isBimMat_opening hn, _, B.rightUnitor_mem u, regular_one_kron _,
      (cmp_one_kron _).symm⟩
  finite u v := by
    let κ : Matrix (F.Tup sort × wordTy Y v) (F.Tup sort × wordTy Y u) ℂ →ₗ[ℂ]
        Matrix (Fin k × wordTy Y v) (Fin k × wordTy Y u) ℂ :=
      { toFun := fun M => cmp (R := R) M
        map_add' := fun M N => by simp only [cmp, Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c M => by simp only [cmp, Matrix.mul_smul, Matrix.smul_mul]; rfl }
    refine ((B.finite u v).image (fun l => l.map κ)).subset ?_
    rintro _ ⟨g, ⟨_, M, hM, _, rfl⟩, _, rfl⟩
    refine ⟨projectiveRay ℂ M, ⟨M, hM, rfl⟩, ?_⟩
    change Submodule.map κ (ℂ ∙ M) = ℂ ∙ cmp (R := R) M
    rw [Submodule.map_span, Set.image_singleton]
    rfl

variable {R hV hp P pass}

/-- **A compressed member is in the opened bank.** -/
theorem mem_compress (B : FrameBank (sort := sort) (Y := Y) P) {u v : Word L}
    {M : Matrix (F.Tup sort × wordTy Y v) (F.Tup sort × wordTy Y u) ℂ} (hM : M ∈ B.mem u v)
    (rM : Regular (R := R) M) (bM : OpenedCarrierData.IsBimMat (D u) (D v) (cmp (R := R) M)) :
    cmp (R := R) M ∈ (compress R hV hp P pass B).mem u v :=
  ⟨bM, M, hM, rM, rfl⟩

end FrameBank


end SymPlGH.Evaluation.Odd.Fine
