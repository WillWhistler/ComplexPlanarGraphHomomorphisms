module

public import SymPlGH.Evaluation.Frames.CarrierHom
public import SymPlGH.Evaluation.Frames.SlotResolutionPassage
public import SymPlGH.Evaluation.Frames.FrameWordPassage
public import SymPlGH.Evaluation.Odd.Fine.OpenedStrandLaws

/-!
# The compressed passage through a tensor carrier, and through natural maps (Lemma 13.19)

See Lemma 13.19 (crossings extend to words by cabling: the reference passes a word letter
by letter) and Lemma 13.27 (the regular range commutes with the cables).

On a slot resolution:

* `passageBlock_compPass`: a block of the compressed passage is the compression of the blocks of
  the passage of the frame;
* `compPass_tensor`: the compressed passage through `P ⊗ Q` is the successive compressed passage
  through `P` and then `Q`: the blocks of the frame through `P ⊗ Q` are
  `Σ_H B^P_(H C) ⊗ B^Q_(A H)`, and the regular projection commutes with the cable of `Q`;
* `Carrier.Hom.compPass`: a natural map of carriers intertwines the compressed passages.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Opened
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ}
  {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)
  {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- Passages with the same blocks are equal. -/
theorem passage_ext {U W : Type} {M N : Matrix (W × U) (U × W) ℂ}
    (h : ∀ a b, passageBlock M a b = passageBlock N a b) : M = N := by
  ext ⟨y, a⟩ ⟨b, z⟩
  exact congrFun (congrFun (h a b) y) z

/-- **A block of the compressed passage is the compression of the blocks of the frame.** -/
theorem passageBlock_compPass (P : F.Carrier Y) (ι : Matrix (F.Tup sort) (Fin k) ℂ) (l' l : Fin k) :
    passageBlock (F.compPass P sort ι) l' l =
      ∑ A : F.Tup sort, ∑ C : F.Tup sort,
        (star (ι A l') * ι C l) • passageBlock (F.framePassage P sort) A C := by
  ext y z
  simp only [passageBlock, compPass, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
  conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun C _ => ?_
  ring

/-- **The blocks of the frame through a tensor carrier.** -/
theorem passageBlock_framePassage_tensor (P : F.Carrier Y) (Q : F.Carrier Z) (A C : F.Tup sort) :
    passageBlock (F.framePassage (P.tensor Q) sort) A C =
      ∑ H : F.Tup sort, passageBlock (F.framePassage P sort) H C ⊗ₖ
        passageBlock (F.framePassage Q sort) A H := by
  simp only [framePassage, passageBlock_cablePass, cableBlocks, Carrier.tensor_pass,
    passageBlock_successiveCarrierPassage]
  rw [ofFn_prod_sum (fun i h => passageBlock (P.pass (sort i)) h (C i) ⊗ₖ
    passageBlock (Q.pass (sort i)) (A i) h)]
  exact Finset.sum_congr rfl fun H _ => ofFn_prod_kronecker _ _


private alias sum_rev3 := SymPlGH.Evaluation.Odd.Fine.sum_three_rev

/-- The regular projection commutes with the blocks of the frame, in block form. -/
theorem frame_blocks_comm (Q : F.Carrier Z) (A C : F.Tup sort) :
    ∑ C' : F.Tup sort, (R.ι * R.ιᴴ) C' C • passageBlock (F.framePassage Q sort) A C' =
      ∑ A' : F.Tup sort, (R.ι * R.ιᴴ) A A' • passageBlock (F.framePassage Q sort) A' C :=
  (matrixPassNatural_iff_block _ _ _).mp (R.comm Q) A C

/-- Summing the coordinates against their conjugates gives the range projection, entrywise. -/
theorem iota_star_proj (A' : F.Tup sort) (l' : Fin k) :
    ∑ A : F.Tup sort, star (R.ι A l') * (R.ι * R.ιᴴ) A A' = star (R.ι A' l') := by
  have e : R.ιᴴ * (R.ι * R.ιᴴ) = R.ιᴴ := by rw [← Matrix.mul_assoc, R.iso, Matrix.one_mul]
  have h := congrFun (congrFun e l') A'
  rw [Matrix.mul_apply] at h
  simpa only [conjTranspose_apply] using h

/-- **The compressed passage through a tensor carrier is the successive compressed passage.** -/
theorem compPass_tensor (P : F.Carrier Y) (Q : F.Carrier Z) :
    F.compPass (P.tensor Q) sort R.ι =
      successiveCarrierPassage (F.compPass P sort R.ι) (F.compPass Q sort R.ι) := by
  apply passage_ext
  intro l' l
  ext ⟨y₁, y₂⟩ ⟨z₁, z₂⟩
  rw [passageBlock_successiveCarrierPassage, passageBlock_compPass]
  simp only [passageBlock_framePassage_tensor, passageBlock_compPass, Matrix.sum_apply,
    Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul]
  set bp : F.Tup sort → F.Tup sort → ℂ := fun H C => passageBlock (F.framePassage P sort) H C y₁ z₁
  set bq : F.Tup sort → F.Tup sort → ℂ := fun A H => passageBlock (F.framePassage Q sort) A H y₂ z₂
  have hc : ∀ A H, ∑ H', (R.ι * R.ιᴴ) H' H * bq A H' = ∑ A', (R.ι * R.ιᴴ) A A' * bq A' H := by
    intro A H
    have e := congrFun (congrFun (frame_blocks_comm R Q A H) y₂) z₂
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using e
  have hp : ∀ H' H, (R.ι * R.ιᴴ) H' H = ∑ h, R.ι H' h * star (R.ι H h) := by
    intro H' H
    simp only [Matrix.mul_apply, conjTranspose_apply]
  change ∑ A, ∑ C, star (R.ι A l') * R.ι C l * ∑ H, bp H C * bq A H =
    ∑ h, (∑ H, ∑ C, star (R.ι H h) * R.ι C l * bp H C) *
      (∑ A, ∑ H', star (R.ι A l') * R.ι H' h * bq A H')
  symm
  calc ∑ h, (∑ H, ∑ C, star (R.ι H h) * R.ι C l * bp H C) *
        (∑ A, ∑ H', star (R.ι A l') * R.ι H' h * bq A H')
      = ∑ H, ∑ C, ∑ A, R.ι C l * star (R.ι A l') * bp H C *
          ∑ H', (R.ι * R.ιᴴ) H' H * bq A H' := by
        simp only [hp]
        simp only [Finset.sum_mul]
        simp only [Finset.mul_sum]
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun H _ => ?_)
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun C _ => ?_)
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun A _ => ?_)
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun H' _ => ?_)
        refine Finset.sum_congr rfl fun h _ => ?_
        ring
    _ = ∑ H, ∑ C, ∑ A, R.ι C l * star (R.ι A l') * bp H C *
          ∑ A', (R.ι * R.ιᴴ) A A' * bq A' H := by
        simp only [hc]
    _ = ∑ H, ∑ C, ∑ A', R.ι C l * bp H C * bq A' H *
          ∑ A, star (R.ι A l') * (R.ι * R.ιᴴ) A A' := by
        refine Finset.sum_congr rfl fun H _ => Finset.sum_congr rfl fun C _ => ?_
        simp only [Finset.mul_sum]
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun A' _ =>
          Finset.sum_congr rfl fun A _ => ?_)
        ring
    _ = ∑ A, ∑ C, star (R.ι A l') * R.ι C l * ∑ H, bp H C * bq A H := by
        simp only [iota_star_proj R]
        simp only [Finset.mul_sum]
        rw [sum_rev3]
        refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun C _ =>
          Finset.sum_congr rfl fun H _ => ?_
        ring


/-- **A natural map of carriers intertwines the compressed passages.** -/
theorem Carrier.Hom.compPass {P : F.Carrier Y} {Q : F.Carrier Z} {M : Matrix Z Y ℂ}
    (h : Carrier.Hom P Q M) (l' l : Fin k) :
    passageBlock (F.compPass Q sort R.ι) l' l * M = M * passageBlock (F.compPass P sort R.ι) l' l := by
  rw [passageBlock_compPass, passageBlock_compPass, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  simp only [framePassage, passageBlock_cablePass, cableBlocks]
  exact ofFn_prod_intertwines _ _ M fun i => h (sort i) (A i) (C i)

end SymPlGH.Evaluation.Frames.CodeFamily
