module

public import SymPlGH.Evaluation.Odd.Codes.FrobPassCompress
public import SymPlGH.Evaluation.Odd.Codes.FrameChainNewLift
public import SymPlGH.Evaluation.Frames.SlotResolutionPassage
public import SymPlGH.Core.SuccessivePassageInterchange
public import SymPlGH.Core.CarrierPassageTensorBlocks

/-!
# A base passing the old word through a carrier of the old codes (Theorem 13.16 and Lemma 13.19)

Theorem 13.16 and Lemma 13.19.

For a carrier `P` of the old codes on a base `Ω`, the base passes the old word of an opening by the inverse passages
of the old codes through `P`, one letter after the other (`oldPassOf`, `wordPassOf`). This successive passage is the
inverse of the passage of the frame through `P` (`framePassage`), read on the coordinates of the old word
(`wordPassOf_oldWord`). So its blocks commute with the decompressed range of the resolution of the opening
(`oldWordPass_block_range`, from `SlotResolution.comm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

namespace FrameChain

open CopyFrame

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (F : CodeFamily σ) (G : FrobCodeFamily τ) (M : FrobMixedCrossing F.toFrob G) {Ω : Type} [Fintype Ω]
  [DecidableEq Ω] (P : F.Carrier Ω)

/-- The inverse passages of the old codes through a carrier, the literal exchange at the new letters. -/
def oldPassOf : ∀ y : σ ⊕ τ,
    Matrix (((F.toFrob.sum G M).code y).H × Ω) (Ω × ((F.toFrob.sum G M).code y).H) ℂ
  | Sum.inl o => (P.pass o)ᴴ
  | Sum.inr _ => coordinateCodeExchange

/-- **The base passes the old word by the inverse of the passage of the frame through the carrier**, on the
coordinates of the old word. -/
theorem wordPassOf_oldWord : ∀ {N : ℕ} (s : Fin N → σ),
    FrobCodeFamily.wordPassOf (oldPassOf F G M P) (oldWord τ s) =
      reindexCarrierPassage (tupWord F G M s) (F.framePassage P s)ᴴ
  | 0, s => by
    ext ⟨a, ω⟩ ⟨ω', a'⟩
    show (coordinateCodeExchange (D := Ω) (X := Unit)) (a, ω) (ω', a') =
      star (cableBlocks (fun i => P.pass (s i)) ((tupWord F G M s) a') ((tupWord F G M s) a) ω' ω)
    simp [coordinateCodeExchange, cableBlocks, Matrix.one_apply]
    obtain ⟨⟩ := a
    obtain ⟨⟩ := a'
    simp [eq_comm]
  | N + 1, s => by
    show successiveCarrierPassage (P.pass (s 0))ᴴ
        (FrobCodeFamily.wordPassOf (oldPassOf F G M P) (oldWord τ (fun i => s i.succ))) = _
    rw [wordPassOf_oldWord (fun i => s i.succ)]
    ext ⟨⟨x0, r⟩, ω⟩ ⟨ω', ⟨x0', r'⟩⟩
    rw [successiveCarrierPassage_apply]
    show _ = star (cableBlocks (fun i => P.pass (s i)) ((tupWord F G M s) (x0', r'))
      ((tupWord F G M s) (x0, r)) ω' ω)
    rw [cableBlocks_succ, Matrix.mul_apply, star_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [star_mul']
    rfl

/-- The blocks of a passage read on new coordinates of the carrier. -/
theorem passageBlock_reindexCarrierPassage {U A B : Type} (e : B ≃ A) (p : Matrix (A × U) (U × A) ℂ) (a c : U) :
    passageBlock (reindexCarrierPassage e p) a c = (passageBlock p a c).submatrix e e :=
  rfl

/-- **The blocks of the passage of a base through the old word commute with the decompressed range of the
resolution of the opening.** -/
theorem oldWordPass_block_range {n : ℕ} {s : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution s k) (a c : Ω) :
    passageBlock (FrobCodeFamily.wordPassOf (oldPassOf F G M P) (oldWord τ s)) a c *
        (R.ι * R.ιᴴ).submatrix (tupWord F G M s) (tupWord F G M s) =
      (R.ι * R.ιᴴ).submatrix (tupWord F G M s) (tupWord F G M s) *
        passageBlock (FrobCodeFamily.wordPassOf (oldPassOf F G M P) (oldWord τ s)) a c := by
  have hP : (R.ι * R.ιᴴ)ᴴ = R.ι * R.ιᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hc := congrArg Matrix.conjTranspose (R.comm P)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hP] at hc
  have hb := (matrixCarrierNaturality_iff_block _ _ (R.ι * R.ιᴴ)).mp hc.symm a c
  rw [wordPassOf_oldWord, passageBlock_reindexCarrierPassage,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hb]

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
