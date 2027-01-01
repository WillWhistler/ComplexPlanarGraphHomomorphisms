module

public import SymPlGH.Core.ProbeHalfBraidMatrices
public import SymPlGH.Core.ProbeHalfBraidRangeChart
public import SymPlGH.Core.ProbeHalfBraidReversed
public import SymPlGH.Core.CarrierPassageTensorBlocks
public import SymPlGH.Evaluation.Frames.CarrierHom

/-!
# Moving the strands of a half-braid (Section 13)

See Section 13.

A half-braid `ProbeHalfBraid C R S` is the braid relation of three strands `P`, `Q`, `X`: the crossing `C` of `P`
through `Q` is natural for the passages `R`, `S` of `P` and `Q` through `X`. With unitary crossings, the inverse
cancellations move the strands:

* `ProbeHalfBraid.rotate`: the strands `Q` and `X` exchange their roles, `S` becoming its inverse;
* `ProbeHalfBraid.compress_second`: the passing strand `Q` may be compressed to a range through which the crossing and
  its passage slide;
* `Frames.CodeFamily.Carrier.hom_tensor_iff_braid`: a map of carriers from `V ⊗ W` to `W ⊗ V` is exactly a half-braid
  of the passages of every code through `V` and `W`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Kronecker

variable {P Q X : Type} [Fintype P] [Fintype Q] [Fintype X] [DecidableEq P] [DecidableEq Q] [DecidableEq X]

/-- The first-two probe matrix is multiplicative. -/
theorem firstTwoProbeMatrix_mul {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (U : Type) [Fintype U] [DecidableEq U] (M : Matrix (C×D) (A×B) ℂ) (N : Matrix (E×F) (C×D) ℂ) :
    firstTwoProbeMatrix U N * firstTwoProbeMatrix U M = firstTwoProbeMatrix U (N * M) := by
  unfold firstTwoProbeMatrix
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- The first-two probe matrix of the identity is the identity. -/
theorem firstTwoProbeMatrix_one {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (U : Type) [Fintype U] [DecidableEq U] :
    firstTwoProbeMatrix U (1 : Matrix (A×B) (A×B) ℂ) = 1 := by
  unfold firstTwoProbeMatrix
  rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- **The rotated half-braid**: if the crossing `C` of `P` through `Q` is a half-braid for the passages `R`, `S` of
`P` and `Q` through `X`, and `S` is unitary, then the passage `R` of `P` through `X` is a half-braid for the
crossing `C` and the inverse passage `Sᴴ` of `X` through `Q`. -/
theorem ProbeHalfBraid.rotate {C : Matrix (Q×P) (P×Q) ℂ} {R : Matrix (X×P) (P×X) ℂ} {S : Matrix (X×Q) (Q×X) ℂ}
    (h : ProbeHalfBraid C R S) (iso : Sᴴ * S = 1) (coiso : S * Sᴴ = 1) : ProbeHalfBraid R C Sᴴ := by
  rw [probeHalfBraid_iff_matrices] at h ⊢
  have e1 : ((1 : Matrix P P ℂ) ⊗ₖ S) * ((1 : Matrix P P ℂ) ⊗ₖ Sᴴ) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, coiso, Matrix.one_kronecker_one]
  have e2 : firstTwoProbeMatrix P Sᴴ * firstTwoProbeMatrix P S = 1 := by
    rw [firstTwoProbeMatrix_mul, iso, firstTwoProbeMatrix_one]
  calc ((1 : Matrix Q Q ℂ) ⊗ₖ R) * firstTwoProbeMatrix X C * ((1 : Matrix P P ℂ) ⊗ₖ Sᴴ)
      = firstTwoProbeMatrix P Sᴴ * (firstTwoProbeMatrix P S * ((1 : Matrix Q Q ℂ) ⊗ₖ R) *
          firstTwoProbeMatrix X C) * ((1 : Matrix P P ℂ) ⊗ₖ Sᴴ) := by
        simp only [← Matrix.mul_assoc, e2, Matrix.one_mul]
    _ = firstTwoProbeMatrix P Sᴴ * (((1 : Matrix X X ℂ) ⊗ₖ C) * firstTwoProbeMatrix Q R *
          ((1 : Matrix P P ℂ) ⊗ₖ S)) * ((1 : Matrix P P ℂ) ⊗ₖ Sᴴ) := by rw [h]
    _ = firstTwoProbeMatrix P Sᴴ * ((1 : Matrix X X ℂ) ⊗ₖ C) * firstTwoProbeMatrix Q R := by
        simp only [Matrix.mul_assoc, e1, Matrix.mul_one]

section Compress

/-- The entry of the first-two probe matrix at `(p, q)` is the entry of `M` on the first two
    coordinates when the third coordinates agree, and `0` otherwise. -/
theorem firstTwoProbeMatrix_apply' {A B C D U : Type} [DecidableEq U] (M : Matrix (C×D) (A×B) ℂ)
    (p : C×(D×U)) (q : A×(B×U)) :
    firstTwoProbeMatrix U M p q = M (p.1, p.2.1) (q.1, q.2.1) * (if p.2.2 = q.2.2 then 1 else 0) := rfl

/-- A two-strand Kronecker product applied to the first two strands is the triple Kronecker product. -/
theorem firstTwoProbeMatrix_kron {A B C D U : Type} [DecidableEq U] (M : Matrix C A ℂ) (N : Matrix D B ℂ) :
    firstTwoProbeMatrix U (M ⊗ₖ N) = M ⊗ₖ (N ⊗ₖ (1 : Matrix U U ℂ)) := by
  ext ⟨c, d, w⟩ ⟨a, b, w'⟩
  rw [firstTwoProbeMatrix_apply']
  simp only [Matrix.kronecker_apply, Matrix.one_apply, mul_assoc]

/-- The third strand of a two-strand map applied to the first two strands is a spectator. -/
theorem firstTwoProbeMatrix_spectator {A B C D U U' : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U'] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    [DecidableEq D] (M : Matrix (C×D) (A×B) ℂ) (J : Matrix U U' ℂ) :
    firstTwoProbeMatrix U M * ((1 : Matrix A A ℂ) ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ J)) =
      ((1 : Matrix C C ℂ) ⊗ₖ ((1 : Matrix D D ℂ) ⊗ₖ J)) * firstTwoProbeMatrix U' M := by
  ext ⟨c, d, w⟩ ⟨a, b, w'⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (a, (b, w)), Matrix.mul_apply, Finset.sum_eq_single (c, (d, w'))]
  · simp only [firstTwoProbeMatrix_apply', Matrix.kronecker_apply, Matrix.one_apply, ite_true, one_mul, mul_one]
    ring
  · rintro ⟨c₁, d₁, u₁⟩ _ hne
    simp only [firstTwoProbeMatrix_apply', Matrix.kronecker_apply, Matrix.one_apply]
    by_cases h₁ : c = c₁
    · by_cases h₂ : d = d₁
      · subst h₁ h₂
        have : u₁ ≠ w' := fun e => hne (by rw [e])
        simp [this]
      · simp [h₂]
    · simp [h₁]
  · simp
  · rintro ⟨a₁, b₁, u₁⟩ _ hne
    simp only [firstTwoProbeMatrix_apply', Matrix.kronecker_apply, Matrix.one_apply]
    by_cases h₁ : a₁ = a
    · by_cases h₂ : b₁ = b
      · subst h₁ h₂
        have : w ≠ u₁ := fun e => hne (by rw [e])
        simp [this]
      · simp [h₂]
    · simp [h₁]
  · simp

/-- **A passing strand of a half-braid compressed to a kept range**: if the crossing `C` and the passage `S` slide
through an isometry `J` into `Q` (`C (1 ⊗ J) = (J ⊗ 1) C'`, `S (J ⊗ 1) = (1 ⊗ J) S'`), the compressed crossing `C'` is
a half-braid for `R` and the compressed passage `S'`. -/
theorem ProbeHalfBraid.compress_second {Q' : Type} [Fintype Q'] [DecidableEq Q'] {C : Matrix (Q×P) (P×Q) ℂ}
    {R : Matrix (X×P) (P×X) ℂ} {S : Matrix (X×Q) (Q×X) ℂ} {C' : Matrix (Q'×P) (P×Q') ℂ}
    {S' : Matrix (X×Q') (Q'×X) ℂ} (h : ProbeHalfBraid C R S) (J : Matrix Q Q' ℂ) (iso : Jᴴ * J = 1)
    (slideC : C * ((1 : Matrix P P ℂ) ⊗ₖ J) = (J ⊗ₖ (1 : Matrix P P ℂ)) * C')
    (slideS : S * (J ⊗ₖ (1 : Matrix X X ℂ)) = ((1 : Matrix X X ℂ) ⊗ₖ J) * S') :
    ProbeHalfBraid C' R S' := by
  rw [probeHalfBraid_iff_matrices] at h ⊢
  set Jin : Matrix (P×(Q×X)) (P×(Q'×X)) ℂ := (1 : Matrix P P ℂ) ⊗ₖ (J ⊗ₖ (1 : Matrix X X ℂ)) with hJin
  set Jout : Matrix (X×(Q×P)) (X×(Q'×P)) ℂ := (1 : Matrix X X ℂ) ⊗ₖ (J ⊗ₖ (1 : Matrix P P ℂ)) with hJout
  have sS : ((1 : Matrix P P ℂ) ⊗ₖ S) * Jin =
      ((1 : Matrix P P ℂ) ⊗ₖ ((1 : Matrix X X ℂ) ⊗ₖ J)) * ((1 : Matrix P P ℂ) ⊗ₖ S') := by
    rw [hJin, ← Matrix.mul_kronecker_mul, slideS, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have sC : ((1 : Matrix X X ℂ) ⊗ₖ C) * ((1 : Matrix X X ℂ) ⊗ₖ ((1 : Matrix P P ℂ) ⊗ₖ J)) =
      Jout * ((1 : Matrix X X ℂ) ⊗ₖ C') := by
    rw [hJout, ← Matrix.mul_kronecker_mul, slideC, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hL : ((1 : Matrix X X ℂ) ⊗ₖ C) * firstTwoProbeMatrix Q R * ((1 : Matrix P P ℂ) ⊗ₖ S) * Jin =
      Jout * (((1 : Matrix X X ℂ) ⊗ₖ C') * firstTwoProbeMatrix Q' R * ((1 : Matrix P P ℂ) ⊗ₖ S')) := by
    rw [Matrix.mul_assoc _ ((1 : Matrix P P ℂ) ⊗ₖ S), sS, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ (firstTwoProbeMatrix Q R), firstTwoProbeMatrix_spectator, ← Matrix.mul_assoc, sC]
    simp only [Matrix.mul_assoc]
  have fin : Jin = firstTwoProbeMatrix X ((1 : Matrix P P ℂ) ⊗ₖ J) := by
    rw [hJin, firstTwoProbeMatrix_kron]
  have fC : firstTwoProbeMatrix X C * firstTwoProbeMatrix X ((1 : Matrix P P ℂ) ⊗ₖ J) =
      (J ⊗ₖ (1 : Matrix (P×X) (P×X) ℂ)) * firstTwoProbeMatrix X C' := by
    rw [firstTwoProbeMatrix_mul, slideC, ← firstTwoProbeMatrix_mul, firstTwoProbeMatrix_kron, Matrix.one_kronecker_one]
  have fR : ((1 : Matrix Q Q ℂ) ⊗ₖ R) * (J ⊗ₖ (1 : Matrix (P×X) (P×X) ℂ)) =
      (J ⊗ₖ (1 : Matrix (X×P) (X×P) ℂ)) * ((1 : Matrix Q' Q' ℂ) ⊗ₖ R) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one,
      Matrix.one_mul]
  have fS : firstTwoProbeMatrix P S * (J ⊗ₖ (1 : Matrix (X×P) (X×P) ℂ)) = Jout * firstTwoProbeMatrix P S' := by
    rw [← Matrix.one_kronecker_one (m := X) (n := P), ← firstTwoProbeMatrix_kron, firstTwoProbeMatrix_mul, slideS,
      ← firstTwoProbeMatrix_mul, firstTwoProbeMatrix_kron, hJout]
  have hR : firstTwoProbeMatrix P S * ((1 : Matrix Q Q ℂ) ⊗ₖ R) * firstTwoProbeMatrix X C * Jin =
      Jout * (firstTwoProbeMatrix P S' * ((1 : Matrix Q' Q' ℂ) ⊗ₖ R) * firstTwoProbeMatrix X C') := by
    rw [fin, Matrix.mul_assoc, fC, ← Matrix.mul_assoc, Matrix.mul_assoc (firstTwoProbeMatrix P S), fR,
      ← Matrix.mul_assoc, fS]
    simp only [Matrix.mul_assoc]
  have hJ : Joutᴴ * Jout = 1 := by
    rw [hJout, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, iso, Matrix.one_mul,
      Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  have e := congrArg (fun M => Joutᴴ * M) (hL.symm.trans ((congrArg (· * Jin) h).trans hR))
  simp only [← Matrix.mul_assoc, hJ, Matrix.one_mul] at e
  exact e

end Compress

end SymPlGH.CopyPartition

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Kronecker

section Successive

variable {U Y Z : Type} [Fintype U] [DecidableEq U] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- Entries of a successive passage block times `f`. -/
theorem succ_entry_left (c₁ : Matrix (Y × U) (U × Y) ℂ) (c₂ : Matrix (Z × U) (U × Z) ℂ)
    (f : Matrix (Z × Y) (Y × Z) ℂ) (a b : U) (z' : Z) (y' : Y) (y : Y) (z : Z) :
    (passageBlock (successiveCarrierPassage c₂ c₁) a b * f) (z', y') (y, z) =
      ∑ h, ∑ z₁, ∑ y₁, c₂ (z', h) (b, z₁) * c₁ (y', a) (h, y₁) * f (z₁, y₁) (y, z) := by
  rw [passageBlock_successiveCarrierPassage, Matrix.sum_mul, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rfl

/-- Entries of `f` times a successive passage block. -/
theorem succ_entry_right (c₁ : Matrix (Y × U) (U × Y) ℂ) (c₂ : Matrix (Z × U) (U × Z) ℂ)
    (f : Matrix (Z × Y) (Y × Z) ℂ) (a b : U) (z' : Z) (y' : Y) (y : Y) (z : Z) :
    (f * passageBlock (successiveCarrierPassage c₁ c₂) a b) (z', y') (y, z) =
      ∑ h, ∑ y₂, ∑ z₂, f (z', y') (y₂, z₂) * c₁ (y₂, h) (b, y) * c₂ (z₂, a) (h, z) := by
  rw [passageBlock_successiveCarrierPassage, Matrix.mul_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y₂ _ => Finset.sum_congr rfl fun z₂ _ => ?_
  show f (z', y') (y₂, z₂) * (passageBlock c₁ h b y₂ y * passageBlock c₂ a h z₂ z) = _
  simp only [passageBlock]
  ring

/-- Entries of the left side of the half-braid relation. -/
theorem braid_entry_left' (c₁ : Matrix (Y × U) (U × Y) ℂ) (c₂ : Matrix (Z × U) (U × Z) ℂ)
    (f : Matrix (Z × Y) (Y × Z) ℂ) (p u : U) (q v : Y) (x' x : Z) :
    (∑ i : U × Y, c₁ (v, u) i • (passageBlock c₂ i.1 p * passageBlock f i.2 q)) x' x =
      ∑ h, ∑ z₁, ∑ y₁, c₂ (x', h) (p, z₁) * c₁ (v, u) (h, y₁) * f (z₁, y₁) (q, x) := by
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z₁ _ => ?_
  simp only [passageBlock]
  ring

/-- Entries of the right side of the half-braid relation. -/
theorem braid_entry_right' (c₁ : Matrix (Y × U) (U × Y) ℂ) (c₂ : Matrix (Z × U) (U × Z) ℂ)
    (f : Matrix (Z × Y) (Y × Z) ℂ) (p u : U) (q v : Y) (x' x : Z) :
    (∑ j : Y × U, c₁ j (p, q) • (passageBlock f v j.1 * passageBlock c₂ u j.2)) x' x =
      ∑ h, ∑ y₂, ∑ z₂, f (x', v) (y₂, z₂) * c₁ (y₂, h) (p, q) * c₂ (z₂, u) (h, x) := by
  rw [Matrix.sum_apply, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun y₂ _ => ?_
  rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z₂ _ => ?_
  simp only [passageBlock]
  ring

/-- **A map from `Y ⊗ Z` to `Z ⊗ Y` intertwining the successive passages of one code is a half-braid** of its two
passages (Section 13, the single-strand naturalities), and conversely. -/
theorem successive_hom_iff_braid (c₁ : Matrix (Y × U) (U × Y) ℂ) (c₂ : Matrix (Z × U) (U × Z) ℂ)
    (f : Matrix (Z × Y) (Y × Z) ℂ) :
    (∀ a b, passageBlock (successiveCarrierPassage c₂ c₁) a b * f =
        f * passageBlock (successiveCarrierPassage c₁ c₂) a b) ↔
      ProbeHalfBraid c₁ c₂ f := by
  constructor
  · intro h p u q v
    ext x' x
    have e := congrFun (congrFun (h u p) (x', v)) (q, x)
    rw [succ_entry_left, succ_entry_right] at e
    rw [braid_entry_left', braid_entry_right']
    exact e
  · intro h a b
    ext ⟨z', y'⟩ ⟨y, z⟩
    have e := congrFun (congrFun (h b a y y') z') z
    rw [braid_entry_left', braid_entry_right'] at e
    rw [succ_entry_left, succ_entry_right]
    exact e

end Successive

end SymPlGH.CopyPartition

namespace SymPlGH.Evaluation.Frames.CodeFamily.Carrier

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- Entries of a tensor carrier passage block times `f`. -/
theorem hom_tensor_entry_left (V : F.Carrier Y) (W : F.Carrier Z) (f : Matrix (Z × Y) (Y × Z) ℂ) (s : σ)
    (a b : F.X s) (z' : Z) (y' : Y) (y : Y) (z : Z) :
    (passageBlock ((W.tensor V).pass s) a b * f) (z', y') (y, z) =
      ∑ h, ∑ z₁, ∑ y₁, W.pass s (z', h) (b, z₁) * V.pass s (y', a) (h, y₁) * f (z₁, y₁) (y, z) := by
  rw [tensor_pass, passageBlock_successiveCarrierPassage, Matrix.sum_mul, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rfl

/-- Entries of `f` times a tensor carrier passage block. -/
theorem hom_tensor_entry_right (V : F.Carrier Y) (W : F.Carrier Z) (f : Matrix (Z × Y) (Y × Z) ℂ) (s : σ)
    (a b : F.X s) (z' : Z) (y' : Y) (y : Y) (z : Z) :
    (f * passageBlock ((V.tensor W).pass s) a b) (z', y') (y, z) =
      ∑ h, ∑ y₂, ∑ z₂, f (z', y') (y₂, z₂) * V.pass s (y₂, h) (b, y) * W.pass s (z₂, a) (h, z) := by
  rw [tensor_pass, passageBlock_successiveCarrierPassage, Matrix.mul_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y₂ _ => Finset.sum_congr rfl fun z₂ _ => ?_
  show f (z', y') (y₂, z₂) * (passageBlock (V.pass s) h b y₂ y * passageBlock (W.pass s) a h z₂ z) = _
  simp only [passageBlock]
  ring

/-- Entries of the left side of the carrier half-braid relation. -/
theorem braid_entry_left (V : F.Carrier Y) (W : F.Carrier Z) (f : Matrix (Z × Y) (Y × Z) ℂ) (s : σ)
    (p u : F.X s) (q v : Y) (x' x : Z) :
    (∑ i : F.X s × Y, V.pass s (v, u) i • (passageBlock (W.pass s) i.1 p * passageBlock f i.2 q)) x' x =
      ∑ h, ∑ z₁, ∑ y₁, W.pass s (x', h) (p, z₁) * V.pass s (v, u) (h, y₁) * f (z₁, y₁) (q, x) := by
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z₁ _ => ?_
  simp only [passageBlock]
  ring

/-- Entries of the right side of the carrier half-braid relation. -/
theorem braid_entry_right (V : F.Carrier Y) (W : F.Carrier Z) (f : Matrix (Z × Y) (Y × Z) ℂ) (s : σ)
    (p u : F.X s) (q v : Y) (x' x : Z) :
    (∑ j : Y × F.X s, V.pass s j (p, q) • (passageBlock f v j.1 * passageBlock (W.pass s) u j.2)) x' x =
      ∑ h, ∑ y₂, ∑ z₂, f (x', v) (y₂, z₂) * V.pass s (y₂, h) (p, q) * W.pass s (z₂, u) (h, x) := by
  rw [Matrix.sum_apply, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun y₂ _ => ?_
  rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z₂ _ => ?_
  simp only [passageBlock]
  ring

/-- **A map of carriers from `V ⊗ W` to `W ⊗ V` is a half-braid**: it intertwines the passages of every code through
the two tensor carriers exactly when, for every code, its passage through `V` is a half-braid for the passages through
`W` (Section 13: the single-strand naturalities). -/
theorem hom_tensor_iff_braid (V : F.Carrier Y) (W : F.Carrier Z) (f : Matrix (Z × Y) (Y × Z) ℂ) :
    Hom (V.tensor W) (W.tensor V) f ↔ ∀ s, ProbeHalfBraid (V.pass s) (W.pass s) f := by
  constructor
  · intro h s p u q v
    ext x' x
    have e := congrFun (congrFun (h s u p) (x', v)) (q, x)
    rw [hom_tensor_entry_left, hom_tensor_entry_right] at e
    rw [braid_entry_left, braid_entry_right]
    exact e
  · intro h s a b
    ext ⟨z', y'⟩ ⟨y, z⟩
    have e := congrFun (congrFun (h s b a y y') z') z
    rw [braid_entry_left, braid_entry_right] at e
    rw [hom_tensor_entry_left, hom_tensor_entry_right]
    exact e

end SymPlGH.Evaluation.Frames.CodeFamily.Carrier
