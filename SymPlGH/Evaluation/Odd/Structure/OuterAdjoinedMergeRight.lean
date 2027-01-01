module

public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedMergeLeft
public import SymPlGH.Evaluation.Odd.Fine.OpenedBimodule
public import SymPlGH.Evaluation.Odd.Fine.OpenedCompression
public import SymPlGH.Evaluation.Odd.Record.Member.MemberAct
public import SymPlGH.Evaluation.Odd.Structure.RightMulCompress
public import SymPlGH.Evaluation.Odd.Detectors.SlotPassage

/-!
# The summands commute with the right actions of the old reference: they are bimodule matrices (Lemma 15.17)

The old slot maps into it by the relative unit, a unital algebra map, and the
`c`-summand of `F_R(X_)` is the transported `X^c` over `R`, with its passage (Lemma 15.17); the passage through
a carrier is natural for the COPY and the exchanges, the right action of the reference on the opening `K ⊗ Y` is
`cᴴ (1 ⊗ R) c` through the passage `c`, and the maps of the opened category are restrictions of bimodule maps
(Lemma 13.19).

* `rightMulM_intertwine`: an algebra map `A` (`A m = m′ (A ⊗ A)`) carries the right multiplication by `w` to the
  right multiplication by `A w`;
* `passRight_intertwine`, `passRight_intertwine_adjoint`: **an algebra map natural for two unitary passages carries
  the right action through the first to the right action through the second**, and an isometry with multiplicative
  adjoint carries it back;
* `pairsRaw_passRight_commute`: **`X_c` commutes with the right actions of the old frame** through the passage of a
  carrier, for `X` commuting with those of the frame with the pairs, the passages being natural for the raw merges;
* `frobRight_compMulOf`, `compress_passRight`, `openedRight_compPass`: **the right action of the compressed reference
  on the opening of a carrier is the compression of the right action of the frame**;
* `cmp_commute_of_regular`: the compressions of two commuting matrices commute when one of them commutes with the range
  projection;
* `leftLin_comm_regularAlg`: a matrix commuting with the left multiplications commutes with every element of the
  reference;
* `pairsSummand_openedRight`, `pairsSummand_isBimMat`: **the summand `J_c` commutes with the right actions of the old
  reference, and it is a bimodule matrix** on the opening of the carrier.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

section Generic

variable {G H Z : Type} [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H] [Fintype Z] [DecidableEq Z]

/-- **An algebra map carries right multiplications to right multiplications**: for `A m = m′ (A ⊗ A)`,
`A R_w = R′_(A w) A`. -/
theorem rightMulM_intertwine (A : Matrix H G ℂ) (m : Matrix G (G × G) ℂ) (m' : Matrix H (H × H) ℂ)
    (h : A * m = m' * (A ⊗ₖ A)) (w : G → ℂ) : A * rightMulM m w = rightMulM m' (A *ᵥ w) * A := by
  rw [rightMulM_eq_mul, rightMulM_eq_mul, ← Matrix.mul_assoc, h, Matrix.mul_assoc, kronecker_mul_insertRight,
    Matrix.mul_assoc, insertRight_mul]

/-- **An algebra map natural for two unitary passages carries the right action through the first to the right action
through the second**: `(A ⊗ 1) Pᴴ (1 ⊗ R_w) P = P′ᴴ (1 ⊗ R′_(A w)) P′ (A ⊗ 1)`, for `P′ (A ⊗ 1) = (1 ⊗ A) P`. -/
theorem passRight_intertwine (A : Matrix H G ℂ) (m : Matrix G (G × G) ℂ) (m' : Matrix H (H × H) ℂ)
    (h : A * m = m' * (A ⊗ₖ A)) (P : Matrix (Z × G) (G × Z) ℂ) (P' : Matrix (Z × H) (H × Z) ℂ)
    (hP : P' * (A ⊗ₖ (1 : Matrix Z Z ℂ)) = ((1 : Matrix Z Z ℂ) ⊗ₖ A) * P) (hP' : P'ᴴ * P' = 1)
    (hPu : P * Pᴴ = 1) (w : G → ℂ) :
    (A ⊗ₖ (1 : Matrix Z Z ℂ)) * (Pᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ rightMulM m w) * P) =
      (P'ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ rightMulM m' (A *ᵥ w)) * P') * (A ⊗ₖ (1 : Matrix Z Z ℂ)) := by
  have hA : (A ⊗ₖ (1 : Matrix Z Z ℂ)) * Pᴴ = P'ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ A) := by
    calc (A ⊗ₖ (1 : Matrix Z Z ℂ)) * Pᴴ = P'ᴴ * (P' * (A ⊗ₖ (1 : Matrix Z Z ℂ))) * Pᴴ := by
          rw [← Matrix.mul_assoc P'ᴴ, hP', Matrix.one_mul]
      _ = P'ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ A) := by
          rw [hP, Matrix.mul_assoc, Matrix.mul_assoc, hPu, Matrix.mul_one]
  have hR := rightMulM_intertwine A m m' h w
  calc (A ⊗ₖ (1 : Matrix Z Z ℂ)) * (Pᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ rightMulM m w) * P)
      = ((A ⊗ₖ (1 : Matrix Z Z ℂ)) * Pᴴ) * ((1 : Matrix Z Z ℂ) ⊗ₖ rightMulM m w) * P := by
        simp only [Matrix.mul_assoc]
    _ = P'ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ (A * rightMulM m w)) * P := by
        rw [hA, ← Detectors.one_kronecker_mul_one_kronecker]; simp only [Matrix.mul_assoc]
    _ = P'ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ rightMulM m' (A *ᵥ w)) * (((1 : Matrix Z Z ℂ) ⊗ₖ A) * P) := by
        rw [hR, ← Detectors.one_kronecker_mul_one_kronecker]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← hP]; simp only [Matrix.mul_assoc]

/-- **An isometry with multiplicative adjoint, natural for two unitary passages, carries the right action through the
second back to the right action through the first**: `(A ⊗ 1)ᴴ P′ᴴ (1 ⊗ R′_(A w)) P′ = Pᴴ (1 ⊗ R_w) P (A ⊗ 1)ᴴ`. -/
theorem passRight_intertwine_adjoint (A : Matrix H G ℂ) (m : Matrix G (G × G) ℂ) (m' : Matrix H (H × H) ℂ)
    (h' : Aᴴ * m' = m * (Aᴴ ⊗ₖ Aᴴ)) (iso : Aᴴ * A = 1) (P : Matrix (Z × G) (G × Z) ℂ)
    (P' : Matrix (Z × H) (H × Z) ℂ) (hP : P' * (A ⊗ₖ (1 : Matrix Z Z ℂ)) = ((1 : Matrix Z Z ℂ) ⊗ₖ A) * P)
    (hP' : P'ᴴ * P' = 1) (hPu : P * Pᴴ = 1) (w : G → ℂ) :
    (A ⊗ₖ (1 : Matrix Z Z ℂ))ᴴ * (P'ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ rightMulM m' (A *ᵥ w)) * P') =
      (Pᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ rightMulM m w) * P) * (A ⊗ₖ (1 : Matrix Z Z ℂ))ᴴ := by
  rw [conjTranspose_kronecker, conjTranspose_one]
  have hA : (Aᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * P'ᴴ = Pᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ Aᴴ) := by
    have e := congrArg conjTranspose hP
    simpa only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] using e
  have hB : ((1 : Matrix Z Z ℂ) ⊗ₖ Aᴴ) * P' = P * (Aᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) := by
    calc ((1 : Matrix Z Z ℂ) ⊗ₖ Aᴴ) * P' = P * (Pᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ Aᴴ)) * P' := by
          rw [← Matrix.mul_assoc P, hPu, Matrix.one_mul]
      _ = P * (Aᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * (P'ᴴ * P') := by
          rw [← hA]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hP', Matrix.mul_one]
  have hR := rightMulM_intertwine Aᴴ m' m h' (A *ᵥ w)
  rw [Matrix.mulVec_mulVec, iso, Matrix.one_mulVec] at hR
  calc (Aᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * (P'ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ rightMulM m' (A *ᵥ w)) * P')
      = ((Aᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * P'ᴴ) * ((1 : Matrix Z Z ℂ) ⊗ₖ rightMulM m' (A *ᵥ w)) * P' := by
        simp only [Matrix.mul_assoc]
    _ = Pᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ (Aᴴ * rightMulM m' (A *ᵥ w))) * P' := by
        rw [hA, ← Detectors.one_kronecker_mul_one_kronecker]; simp only [Matrix.mul_assoc]
    _ = Pᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ rightMulM m w) * (((1 : Matrix Z Z ℂ) ⊗ₖ Aᴴ) * P') := by
        rw [hR, ← Detectors.one_kronecker_mul_one_kronecker]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hB]; simp only [Matrix.mul_assoc]

/-- **The conjugate of a matrix commuting with `B′` commutes with `B`**, by an `N` with `N B = B′ N` and
`Nᴴ B′ = B Nᴴ`. -/
theorem conj_commute_of_intertwines {U V : Type} [Fintype U] [Fintype V] (N : Matrix V U ℂ) (B : Matrix U U ℂ)
    (B' : Matrix V V ℂ) (hN : N * B = B' * N) (hN' : Nᴴ * B' = B * Nᴴ) (X : Matrix V V ℂ) (hX : X * B' = B' * X) :
    Nᴴ * X * N * B = B * (Nᴴ * X * N) := by
  rw [Matrix.mul_assoc, hN, ← Matrix.mul_assoc, Matrix.mul_assoc Nᴴ, hX, ← Matrix.mul_assoc, hN']
  simp only [Matrix.mul_assoc]

/-- **The compression of the right action through a passage**: for coordinates `ι` whose range projection the
passage `P` preserves, `cᴴ (1 ⊗ ιᴴ R ι) c = (ιᴴ ⊗ 1) Pᴴ (1 ⊗ R) P (ι ⊗ 1)` with `c = (1 ⊗ ιᴴ) P (ι ⊗ 1)`. -/
theorem compress_passRight {V : Type} [Fintype V] [DecidableEq V] (ι : Matrix G V ℂ) (iso : ιᴴ * ι = 1)
    (P : Matrix (Z × G) (G × Z) ℂ)
    (reg : P * ((ι * ιᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) = ((1 : Matrix Z Z ℂ) ⊗ₖ (ι * ιᴴ)) * P) (Rm : Matrix G G ℂ) :
    (((1 : Matrix Z Z ℂ) ⊗ₖ ιᴴ) * P * (ι ⊗ₖ (1 : Matrix Z Z ℂ)))ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ (ιᴴ * Rm * ι)) *
        (((1 : Matrix Z Z ℂ) ⊗ₖ ιᴴ) * P * (ι ⊗ₖ (1 : Matrix Z Z ℂ))) =
      (ιᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * (Pᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ Rm) * P) * (ι ⊗ₖ (1 : Matrix Z Z ℂ)) := by
  have regA : Pᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ (ι * ιᴴ)) = ((ι * ιᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) * Pᴴ := by
    have e := congrArg conjTranspose reg
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose] at e
    exact e.symm
  have hl : ((ι * ιᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) * (ι ⊗ₖ (1 : Matrix Z Z ℂ)) = ι ⊗ₖ (1 : Matrix Z Z ℂ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_assoc, iso, Matrix.mul_one, Matrix.mul_one]
  have hr : (ιᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * ((ι * ιᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) = ιᴴ ⊗ₖ (1 : Matrix Z Z ℂ) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, iso, Matrix.one_mul, Matrix.one_mul]
  have mid : ((1 : Matrix Z Z ℂ) ⊗ₖ ι) * ((1 : Matrix Z Z ℂ) ⊗ₖ (ιᴴ * Rm * ι)) * ((1 : Matrix Z Z ℂ) ⊗ₖ ιᴴ) =
      ((1 : Matrix Z Z ℂ) ⊗ₖ (ι * ιᴴ)) * ((1 : Matrix Z Z ℂ) ⊗ₖ Rm) * ((1 : Matrix Z Z ℂ) ⊗ₖ (ι * ιᴴ)) := by
    rw [Detectors.one_kronecker_mul_one_kronecker, Detectors.one_kronecker_mul_one_kronecker,
      Detectors.one_kronecker_mul_one_kronecker, Detectors.one_kronecker_mul_one_kronecker]
    simp only [Matrix.mul_assoc]
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose]
  calc _ = (ιᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * Pᴴ * (((1 : Matrix Z Z ℂ) ⊗ₖ ι) *
          ((1 : Matrix Z Z ℂ) ⊗ₖ (ιᴴ * Rm * ι)) * ((1 : Matrix Z Z ℂ) ⊗ₖ ιᴴ)) * P * (ι ⊗ₖ (1 : Matrix Z Z ℂ)) := by
        simp only [Matrix.mul_assoc]
    _ = (ιᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * (Pᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ (ι * ιᴴ))) * ((1 : Matrix Z Z ℂ) ⊗ₖ Rm) *
          (((1 : Matrix Z Z ℂ) ⊗ₖ (ι * ιᴴ)) * P) * (ι ⊗ₖ (1 : Matrix Z Z ℂ)) := by
        rw [mid]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [regA, ← reg]
        simp only [Matrix.mul_assoc]
        rw [hl, ← Matrix.mul_assoc (ιᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) ((ι * ιᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)), hr]

/-- **The compressions of two commuting matrices commute** when one of them commutes with the range projection of the
coordinates. -/
theorem cmp_commute_of_regular {V : Type} [Fintype V] [DecidableEq V] (ι : Matrix G V ℂ) (iso : ιᴴ * ι = 1)
    (X A : Matrix (G × Z) (G × Z) ℂ)
    (hX : X * ((ι * ιᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) = ((ι * ιᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) * X) (comm : X * A = A * X) :
    ((ιᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * X * (ι ⊗ₖ (1 : Matrix Z Z ℂ))) *
        ((ιᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * A * (ι ⊗ₖ (1 : Matrix Z Z ℂ))) =
      ((ιᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * A * (ι ⊗ₖ (1 : Matrix Z Z ℂ))) *
        ((ιᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * X * (ι ⊗ₖ (1 : Matrix Z Z ℂ))) := by
  have e : (ι ⊗ₖ (1 : Matrix Z Z ℂ)) * (ιᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) = (ι * ιᴴ) ⊗ₖ (1 : Matrix Z Z ℂ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hl : ((ι * ιᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) * (ι ⊗ₖ (1 : Matrix Z Z ℂ)) = ι ⊗ₖ (1 : Matrix Z Z ℂ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_assoc, iso, Matrix.mul_one, Matrix.mul_one]
  have hr : (ιᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * ((ι * ιᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) = ιᴴ ⊗ₖ (1 : Matrix Z Z ℂ) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, iso, Matrix.one_mul, Matrix.one_mul]
  have lhs : ((ιᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * X * (ι ⊗ₖ (1 : Matrix Z Z ℂ))) *
      ((ιᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * A * (ι ⊗ₖ (1 : Matrix Z Z ℂ))) =
      (ιᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * (X * A) * (ι ⊗ₖ (1 : Matrix Z Z ℂ)) := by
    calc _ = (ιᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * (X * ((ι ⊗ₖ (1 : Matrix Z Z ℂ)) * (ιᴴ ⊗ₖ (1 : Matrix Z Z ℂ)))) * A *
          (ι ⊗ₖ (1 : Matrix Z Z ℂ)) := by simp only [Matrix.mul_assoc]
      _ = ((ιᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * ((ι * ιᴴ) ⊗ₖ (1 : Matrix Z Z ℂ))) * X * A * (ι ⊗ₖ (1 : Matrix Z Z ℂ)) := by
          rw [e, hX]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hr]; simp only [Matrix.mul_assoc]
  have rhs : ((ιᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * A * (ι ⊗ₖ (1 : Matrix Z Z ℂ))) *
      ((ιᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * X * (ι ⊗ₖ (1 : Matrix Z Z ℂ))) =
      (ιᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * (A * X) * (ι ⊗ₖ (1 : Matrix Z Z ℂ)) := by
    calc _ = (ιᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * A * (((ι ⊗ₖ (1 : Matrix Z Z ℂ)) * (ιᴴ ⊗ₖ (1 : Matrix Z Z ℂ))) * X) *
          (ι ⊗ₖ (1 : Matrix Z Z ℂ)) := by simp only [Matrix.mul_assoc]
      _ = (ιᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * A * X * (((ι * ιᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) * (ι ⊗ₖ (1 : Matrix Z Z ℂ))) := by
          rw [e, ← hX]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hl]; simp only [Matrix.mul_assoc]
  rw [lhs, rhs, comm]

end Generic

section Reference

variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- **A matrix commuting with the left multiplications commutes with every element of the reference**, each element
`A` being the left multiplication by `A η`. -/
theorem leftLin_comm_regularAlg {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
    (laws : SpecialDaggerFrobeniusMatrix m η 1) {f : Matrix (X × Z) (X × Y) ℂ} (hf : Fine.LeftLin m f)
    {A : Matrix X X ℂ} (hA : A ∈ Fine.regularAlg m laws) :
    f * (A ⊗ₖ (1 : Matrix Y Y ℂ)) = (A ⊗ₖ (1 : Matrix Z Z ℂ)) * f := by
  rw [IntertwinesRightProduct.eq_leftAction laws.leftUnit (Matrix.mul_one A) hA]
  exact hf _

end Reference

section Compressed

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  (R : F.SlotResolution sort k) {Z : Type} [Fintype Z] [DecidableEq Z]

/-- **Right multiplication in the compressed reference is the compression of right multiplication in the frame**:
`R^c_b = ιᴴ R_(ι b) ι`. -/
theorem frobRight_compMulOf (b : Matrix (Fin k) Unit ℂ) :
    Fine.frobRight (F.compMulOf sort R.ι) b = R.ιᴴ * rightMulM (F.frameMul sort) (R.ι *ᵥ fun i => b i ()) * R.ι := by
  rw [show Fine.frobRight (F.compMulOf sort R.ι) b = rightMulM (F.compMulOf sort R.ι) (fun i => b i ()) from rfl,
    rightMulM_eq_mul, rightMulM_eq_mul, Record.compMulOf_eq R, Matrix.mul_assoc, kronecker_mul_insertRight,
    ← insertRight_mul]
  simp only [Matrix.mul_assoc]

/-- **The right action of the compressed reference on the opening of a carrier is the compression of the right action
of the frame** (Lemma 13.19): `openedRight T = (ιᴴ ⊗ 1) Pᴴ (1 ⊗ R_(ι T η)) P (ι ⊗ 1)` for the passage `P` of the frame
through the carrier. -/
theorem openedRight_compPass (Pz : F.Carrier Z) (T : Matrix (Fin k) (Fin k) ℂ) :
    Fine.openedRight (F.compMulOf sort R.ι) R.unitCol (F.compPass Pz sort R.ι) T =
      (R.ιᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * ((F.framePassage Pz sort)ᴴ *
        ((1 : Matrix Z Z ℂ) ⊗ₖ rightMulM (F.frameMul sort) (R.ι *ᵥ fun i => (T * R.unitCol) i ())) *
          F.framePassage Pz sort) * (R.ι ⊗ₖ (1 : Matrix Z Z ℂ)) := by
  unfold Fine.openedRight CodeFamily.compPass
  rw [frobRight_compMulOf]
  exact compress_passRight R.ι R.iso (F.framePassage Pz sort)
    (by rw [R.range]; exact F.framePassage_regular Pz sort) _

end Compressed

section Pairs

variable (F : CodeFamily Bool) (O : OuterOpening F) (J : Type) [Fintype J] [DecidableEq J] (e : J ≃ Fin
    (Fintype.card J))
  {W Y : Type} [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y]

/-- `X_c` is the conjugate of the reassociated `X` by the raw merges beside the identity of the two words. -/
theorem pairsRaw_eq_assoc
    (X : Matrix ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y)
      ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y) ℂ) (c : J → PositionPair F O) :
    pairsRaw F O J e X c = (rawAdjoinedMerge F O J e c ⊗ₖ (1 : Matrix (W × Y) (W × Y) ℂ))ᴴ *
      X.submatrix (Equiv.prodAssoc _ W Y).symm (Equiv.prodAssoc _ W Y).symm *
        (rawAdjoinedMerge F O J e c ⊗ₖ (1 : Matrix (W × Y) (W × Y) ℂ)) := by
  unfold pairsRaw
  rw [← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc (F.Tup (adjoinedSort F O (Fintype.card J))) W Y).symm,
    ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc (F.Tup (adjoinedSort F O (Fintype.card J))) W Y).symm,
    ← Matrix.conjTranspose_submatrix, kronecker_one_one_assoc]

/-- **`X_c` commutes with the right actions of the old frame** through the passage of a carrier of the two words, for
`X` commuting with the right actions of the frame with the pairs, the passages being natural for the raw merges
(Section 13). -/
theorem pairsRaw_passRight_commute (Pw : F.Carrier (W × Y))
    (X : Matrix ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y)
      ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y) ℂ) (c : J → PositionPair F O)
    (hnat : F.framePassage Pw (adjoinedSort F O (Fintype.card J)) *
        (rawAdjoinedMerge F O J e c ⊗ₖ (1 : Matrix (W × Y) (W × Y) ℂ)) =
      ((1 : Matrix (W × Y) (W × Y) ℂ) ⊗ₖ rawAdjoinedMerge F O J e c) * F.framePassage Pw O.sort)
    (hR : ∀ y : F.Tup (adjoinedSort F O (Fintype.card J)) → ℂ,
      X.submatrix (Equiv.prodAssoc _ W Y).symm (Equiv.prodAssoc _ W Y).symm *
          ((F.framePassage Pw (adjoinedSort F O (Fintype.card J)))ᴴ *
            ((1 : Matrix (W × Y) (W × Y) ℂ) ⊗ₖ rightMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) y) *
            F.framePassage Pw (adjoinedSort F O (Fintype.card J))) =
        ((F.framePassage Pw (adjoinedSort F O (Fintype.card J)))ᴴ *
            ((1 : Matrix (W × Y) (W × Y) ℂ) ⊗ₖ rightMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) y) *
            F.framePassage Pw (adjoinedSort F O (Fintype.card J))) *
          X.submatrix (Equiv.prodAssoc _ W Y).symm (Equiv.prodAssoc _ W Y).symm)
    (v : F.Tup O.sort → ℂ) :
    pairsRaw F O J e X c * ((F.framePassage Pw O.sort)ᴴ *
        ((1 : Matrix (W × Y) (W × Y) ℂ) ⊗ₖ rightMulM (F.frameMul O.sort) v) * F.framePassage Pw O.sort) =
      ((F.framePassage Pw O.sort)ᴴ * ((1 : Matrix (W × Y) (W × Y) ℂ) ⊗ₖ rightMulM (F.frameMul O.sort) v) *
        F.framePassage Pw O.sort) * pairsRaw F O J e X c := by
  have uo := CodeFamily.cablePass_unitary (fun i => Pw.pass (O.sort i)) (fun i => Pw.magic (O.sort i))
  have un := CodeFamily.cablePass_unitary (fun i => Pw.pass (adjoinedSort F O (Fintype.card J) i))
    (fun i => Pw.magic (adjoinedSort F O (Fintype.card J) i))
  rw [pairsRaw_eq_assoc]
  exact conj_commute_of_intertwines _ _ _
    (passRight_intertwine _ _ _ (rawAdjoinedMerge_mul_frameMul F O J e c) _ _ hnat un.2 uo.1 v)
    (passRight_intertwine_adjoint _ _ _ (rawAdjoinedMerge_adjoint_mul_frameMul F O J e c)
      (rawAdjoinedMerge_adjoint_mul_self F O J e c) _ _ hnat un.2 uo.1 v) _ (hR _)

/-- **The summand `J_c` commutes with the right actions of the old reference** on the opening of a carrier of the two
words (Lemma 15.17), for `X` commuting with the regular projection and with the right actions of the frame with the
pairs, the passages being natural for the raw merges. -/
theorem pairsSummand_openedRight (Pw : F.Carrier (W × Y))
    (X : Matrix ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y)
      ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y) ℂ) (c : J → PositionPair F O)
    (hB : (((adjoinedIota F O J e * (adjoinedIota F O J e)ᴴ) ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) * X =
      X * (((adjoinedIota F O J e * (adjoinedIota F O J e)ᴴ) ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)))
    (hnat : F.framePassage Pw (adjoinedSort F O (Fintype.card J)) *
        (rawAdjoinedMerge F O J e c ⊗ₖ (1 : Matrix (W × Y) (W × Y) ℂ)) =
      ((1 : Matrix (W × Y) (W × Y) ℂ) ⊗ₖ rawAdjoinedMerge F O J e c) * F.framePassage Pw O.sort)
    (hR : ∀ y : F.Tup (adjoinedSort F O (Fintype.card J)) → ℂ,
      X.submatrix (Equiv.prodAssoc _ W Y).symm (Equiv.prodAssoc _ W Y).symm *
          ((F.framePassage Pw (adjoinedSort F O (Fintype.card J)))ᴴ *
            ((1 : Matrix (W × Y) (W × Y) ℂ) ⊗ₖ rightMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) y) *
            F.framePassage Pw (adjoinedSort F O (Fintype.card J))) =
        ((F.framePassage Pw (adjoinedSort F O (Fintype.card J)))ᴴ *
            ((1 : Matrix (W × Y) (W × Y) ℂ) ⊗ₖ rightMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) y) *
            F.framePassage Pw (adjoinedSort F O (Fintype.card J))) *
          X.submatrix (Equiv.prodAssoc _ W Y).symm (Equiv.prodAssoc _ W Y).symm)
    (T : Matrix (Fin O.k) (Fin O.k) ℂ) :
    pairsSummand F O J e X c *
        Fine.openedRight (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass Pw O.sort O.res.ι) T =
      Fine.openedRight (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass Pw O.sort O.res.ι) T *
        pairsSummand F O J e X c := by
  rw [openedRight_compPass, pairsSummand_eq_cmp]
  exact cmp_commute_of_regular O.res.ι O.res.iso _ _ (pairsRaw_regular F O J e X hB c)
    (pairsRaw_passRight_commute F O J e Pw X c hnat hR _)

/-- **The summand `J_c` is a bimodule matrix** on the opening of a carrier of the two words
Lemmas 15.17 and 13.19, for `X` commuting with the left multiplications, the regular projection and
the right actions of the
frame with the pairs, the passages being natural for the raw merges. -/
theorem pairsSummand_isBimMat {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : Fine.CornerData O.res.refAlg V)
    (hp : V * Vᴴ ∈ O.res.refAlg) (Pw : F.Carrier (W × Y))
    (pass : Fine.PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass Pw O.sort O.res.ι) (V * Vᴴ))
    (X : Matrix ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y)
      ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y) ℂ) (c : J → PositionPair F O)
    (hL : ∀ y : F.Tup (adjoinedSort F O (Fintype.card J)) → ℂ,
      ((leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) y ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ
          (1 : Matrix Y Y ℂ)) * X =
        X * ((leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) y ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ
          (1 : Matrix Y Y ℂ)))
    (hB : (((adjoinedIota F O J e * (adjoinedIota F O J e)ᴴ) ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) * X =
      X * (((adjoinedIota F O J e * (adjoinedIota F O J e)ᴴ) ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)))
    (hnat : F.framePassage Pw (adjoinedSort F O (Fintype.card J)) *
        (rawAdjoinedMerge F O J e c ⊗ₖ (1 : Matrix (W × Y) (W × Y) ℂ)) =
      ((1 : Matrix (W × Y) (W × Y) ℂ) ⊗ₖ rawAdjoinedMerge F O J e c) * F.framePassage Pw O.sort)
    (hR : ∀ y : F.Tup (adjoinedSort F O (Fintype.card J)) → ℂ,
      X.submatrix (Equiv.prodAssoc _ W Y).symm (Equiv.prodAssoc _ W Y).symm *
          ((F.framePassage Pw (adjoinedSort F O (Fintype.card J)))ᴴ *
            ((1 : Matrix (W × Y) (W × Y) ℂ) ⊗ₖ rightMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) y) *
            F.framePassage Pw (adjoinedSort F O (Fintype.card J))) =
        ((F.framePassage Pw (adjoinedSort F O (Fintype.card J)))ᴴ *
            ((1 : Matrix (W × Y) (W × Y) ℂ) ⊗ₖ rightMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) y) *
            F.framePassage Pw (adjoinedSort F O (Fintype.card J))) *
          X.submatrix (Equiv.prodAssoc _ W Y).symm (Equiv.prodAssoc _ W Y).symm) :
    Fine.OpenedCarrierData.IsBimMat (Fine.carrierData O.res Pw hV hp pass) (Fine.carrierData O.res Pw hV hp pass)
      (pairsSummand F O J e X c) :=
  ⟨fun _ hA => leftLin_comm_regularAlg O.res.specialDaggerFrobenius (pairsSummand_leftLin F O J e X hL c) hA,
    fun T _ => pairsSummand_openedRight F O J e Pw X c hB hnat hR T⟩

end Pairs

end SymPlGH.Evaluation.Odd
