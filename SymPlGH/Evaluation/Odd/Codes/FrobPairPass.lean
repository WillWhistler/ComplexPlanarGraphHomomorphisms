module

public import SymPlGH.Evaluation.Odd.Codes.FrobPointsRight
public import SymPlGH.Evaluation.Odd.Codes.FrobCarrierTensor
public import SymPlGH.Core.CarrierPassageTensorBlocks

/-!
# The passage of the regular frame through a tensor of carriers

Lemma 13.19 (for a word take successive passages; crossings extend to words by cabling: the
reference passes a word letter by letter), Lemma 13.27 (the regular range commutes with the cables).

For a family of codes of Section 13:

* the blocks of the cable of a tensor of carriers over a word of codes are the sums over the middle coordinates of the
  Kronecker products of the blocks of the two cables (`Carrier.passageBlock_cable_tensor`), and the blocks of the cable
  of the unit carrier are the identity blocks (`Carrier.passageBlock_cable_unitC`);
* in the coordinates of a resolution of the regular frame, the passage through a tensor of carriers is the successive
  passage through the two carriers (`FrameResolution.carrierPass_tensor`): the regular projection commutes with the
  cable of the second carrier (`FrameResolution.framePass_range`);
* the passage through the unit carrier is the literal exchange (`FrameResolution.carrierPass_unitC`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {X Y : Type} [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y]

/-- **The blocks of the cable of a tensor of carriers** (Lemma 13.19, successive passages): a block of the cable of
`V ⊗ V'` over a word is the sum over the middle coordinates of the Kronecker products of the blocks of the cables of
`V` and `V'`. -/
theorem Carrier.passageBlock_cable_tensor (V : F.Carrier X) (V' : F.Carrier Y) :
    ∀ (w : List σ) (A C : F.word w), passageBlock ((V.tensor V').cable w) A C =
      ∑ H : F.word w, passageBlock (V.cable w) H C ⊗ₖ passageBlock (V'.cable w) A H
  | [], A, C => by
    rw [Fintype.sum_eq_single A fun H hH => (hH (by cases H; cases A; rfl)).elim]
    ext ⟨x, y⟩ ⟨x', y'⟩
    change (1 : Matrix (X × Y) (X × Y) ℂ) (x, y) (x', y') = (1 : Matrix X X ℂ) x x' * (1 : Matrix Y Y ℂ) y y'
    rw [← one_kronecker_one, kroneckerMap_apply]
  | s :: w, (a, A), (c, C) => by
    show passageBlock (successiveCablePassage ((V.tensor V').pass s) ((V.tensor V').cable w))
        ((a, A) : (F.code s).H × F.word w) (c, C) =
      ∑ H : (F.code s).H × F.word w, passageBlock (successiveCablePassage (V.pass s) (V.cable w)) H (c, C) ⊗ₖ
        passageBlock (successiveCablePassage (V'.pass s) (V'.cable w)) (a, A) H
    rw [passageBlock_successiveCablePassage, Carrier.tensor_pass, passageBlock_successiveCarrierPassage,
      passageBlock_cable_tensor V V' w A C, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun H _ => ?_
    rw [passageBlock_successiveCablePassage, passageBlock_successiveCablePassage, mul_kronecker_mul]

/-- **The blocks of the cable of the unit carrier** are the identity blocks: every code passes `ℂ` by the literal
exchange. -/
theorem Carrier.passageBlock_cable_unitC :
    ∀ (w : List σ) (A C : F.word w), passageBlock ((Carrier.unitC F).cable w) A C = if A = C then 1 else 0
  | [], A, C => by
    have hAC : A = C := by cases A; cases C; rfl
    subst hAC
    rw [ite_eq_left_of_eq_true _ _ (eq_self A)]
    ext y z
    rfl
  | s :: w, (a, A), (c, C) => by
    show passageBlock (successiveCablePassage ((Carrier.unitC F).pass s) ((Carrier.unitC F).cable w))
        ((a, A) : (F.code s).H × F.word w) (c, C) = if ((a, A) : (F.code s).H × F.word w) = (c, C) then 1 else 0
    rw [passageBlock_successiveCablePassage, Carrier.unitC_pass, coordinateCodeExchange_block,
      passageBlock_cable_unitC w A C]
    by_cases ha : a = c <;> by_cases hA : A = C <;> simp [ha, hA]

namespace Coords

variable (C : F.Coords)

/-- The blocks of the passage of the frame through a tensor of carriers. -/
theorem framePass_tensor_block (V : F.Carrier X) (V' : F.Carrier Y) (A C' : C.frameCode.H) :
    passageBlock (C.framePass (V.tensor V')) A C' =
      ∑ H : C.frameCode.H, passageBlock (C.framePass V) H C' ⊗ₖ passageBlock (C.framePass V') A H :=
  Carrier.passageBlock_cable_tensor V V' C.frameWord A C'

/-- The blocks of the passage of the frame through the unit carrier are the identity blocks. -/
theorem framePass_unitC_block (A C' : C.frameCode.H) :
    passageBlock (C.framePass (Carrier.unitC F)) A C' = if A = C' then 1 else 0 :=
  Carrier.passageBlock_cable_unitC C.frameWord A C'

end Coords

namespace Coords.FrameResolution

variable {C : F.Coords} {k : ℕ} (R : C.FrameResolution k)

/-- A block of the passage of the regular frame is the compression of the blocks of the passage of the frame. -/
theorem passageBlock_carrierPass {Z : Type} [Fintype Z] [DecidableEq Z] (V : F.Carrier Z) (l' l : Fin k) :
    passageBlock (R.carrierPass V) l' l =
      ∑ A : C.frameCode.H, ∑ C' : C.frameCode.H, (star (R.ι A l') * R.ι C' l) • passageBlock (C.framePass V) A C' := by
  rw [carrierPass, passageBlock_passCompress, Fintype.sum_prod_type]

/-- The regular projection commutes with the blocks of the passage of the frame. -/
theorem framePass_blocks_comm {Z : Type} [Fintype Z] [DecidableEq Z] (V : F.Carrier Z) (A H : C.frameCode.H) :
    ∑ H' : C.frameCode.H, (R.ι * R.ιᴴ) H' H • passageBlock (C.framePass V) A H' =
      ∑ A' : C.frameCode.H, (R.ι * R.ιᴴ) A A' • passageBlock (C.framePass V) A' H :=
  (matrixPassNatural_iff_block _ _ _).mp (R.framePass_range V) A H

/-- Pairing the conjugate of the resolution isometry with its range projection gives back the
    conjugate isometry: `∑ A, star (ι A l') * (ι ιᴴ) A A' = star (ι A' l')`. -/
theorem iota_star_range (A' : C.frameCode.H) (l' : Fin k) :
    ∑ A : C.frameCode.H, star (R.ι A l') * (R.ι * R.ιᴴ) A A' = star (R.ι A' l') := by
  have e : R.ιᴴ * (R.ι * R.ιᴴ) = R.ιᴴ := by rw [← Matrix.mul_assoc, R.iso, Matrix.one_mul]
  have h := congrFun (congrFun e l') A'
  rw [Matrix.mul_apply] at h
  simpa only [conjTranspose_apply] using h

private alias sum_rev3 := SymPlGH.Evaluation.Odd.Fine.sum_three_rev

/-- **The passage of the regular frame through a tensor of carriers is the successive passage** (Lemma 13.19:
the reference passes a word letter by letter; Lemma 13.27: the regular range commutes with the cables). -/
theorem carrierPass_tensor (V : F.Carrier X) (V' : F.Carrier Y) :
    R.carrierPass (V.tensor V') = successiveCarrierPassage (R.carrierPass V) (R.carrierPass V') := by
  apply passage_ext_block
  intro l' l
  ext ⟨y₁, y₂⟩ ⟨z₁, z₂⟩
  rw [passageBlock_successiveCarrierPassage, passageBlock_carrierPass]
  simp only [Coords.framePass_tensor_block, passageBlock_carrierPass, Matrix.sum_apply, Matrix.smul_apply,
    kroneckerMap_apply, smul_eq_mul]
  set bp : C.frameCode.H → C.frameCode.H → ℂ := fun H C' => passageBlock (C.framePass V) H C' y₁ z₁
  set bq : C.frameCode.H → C.frameCode.H → ℂ := fun A H => passageBlock (C.framePass V') A H y₂ z₂
  have hc : ∀ A H, ∑ H', (R.ι * R.ιᴴ) H' H * bq A H' = ∑ A', (R.ι * R.ιᴴ) A A' * bq A' H := by
    intro A H
    have e := congrFun (congrFun (R.framePass_blocks_comm V' A H) y₂) z₂
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using e
  have hp : ∀ H' H, (R.ι * R.ιᴴ) H' H = ∑ h, R.ι H' h * star (R.ι H h) := by
    intro H' H
    simp only [Matrix.mul_apply, conjTranspose_apply]
  change ∑ A, ∑ C', star (R.ι A l') * R.ι C' l * ∑ H, bp H C' * bq A H =
    ∑ h, (∑ H, ∑ C', star (R.ι H h) * R.ι C' l * bp H C') *
      (∑ A, ∑ H', star (R.ι A l') * R.ι H' h * bq A H')
  symm
  calc ∑ h, (∑ H, ∑ C', star (R.ι H h) * R.ι C' l * bp H C') *
        (∑ A, ∑ H', star (R.ι A l') * R.ι H' h * bq A H')
      = ∑ H, ∑ C', ∑ A, R.ι C' l * star (R.ι A l') * bp H C' *
          ∑ H', (R.ι * R.ιᴴ) H' H * bq A H' := by
        simp only [hp]
        simp only [Finset.sum_mul]
        simp only [Finset.mul_sum]
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun H _ => ?_)
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun C' _ => ?_)
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun A _ => ?_)
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun H' _ => ?_)
        refine Finset.sum_congr rfl fun h _ => ?_
        ring
    _ = ∑ H, ∑ C', ∑ A, R.ι C' l * star (R.ι A l') * bp H C' *
          ∑ A', (R.ι * R.ιᴴ) A A' * bq A' H := by
        simp only [hc]
    _ = ∑ H, ∑ C', ∑ A', R.ι C' l * bp H C' * bq A' H *
          ∑ A, star (R.ι A l') * (R.ι * R.ιᴴ) A A' := by
        refine Finset.sum_congr rfl fun H _ => Finset.sum_congr rfl fun C' _ => ?_
        simp only [Finset.mul_sum]
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun A' _ =>
          Finset.sum_congr rfl fun A _ => ?_)
        ring
    _ = ∑ A, ∑ C', star (R.ι A l') * R.ι C' l * ∑ H, bp H C' * bq A H := by
        simp only [iota_star_range R]
        simp only [Finset.mul_sum]
        rw [sum_rev3]
        refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun C' _ =>
          Finset.sum_congr rfl fun H _ => ?_
        ring

/-- **The passage of the regular frame through the unit carrier is the literal exchange.** -/
theorem carrierPass_unitC :
    R.carrierPass (Carrier.unitC F) =
      Matrix.of fun (p : Unit × Fin k) (q : Fin k × Unit) => if p.2 = q.1 then 1 else 0 := by
  apply passage_ext_block
  intro l' l
  ext ⟨⟩ ⟨⟩
  rw [passageBlock_carrierPass]
  simp only [Coords.framePass_unitC_block, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  change ∑ A, ∑ C', star (R.ι A l') * R.ι C' l * (if A = C' then (1 : Matrix Unit Unit ℂ) else 0) () () =
    if l' = l then 1 else 0
  have e : ∀ A, ∑ C', star (R.ι A l') * R.ι C' l * (if A = C' then (1 : Matrix Unit Unit ℂ) else 0) () () =
      star (R.ι A l') * R.ι A l := by
    intro A
    rw [Finset.sum_eq_single A (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  simp only [e]
  have h := congrFun (congrFun R.iso l') l
  rw [Matrix.mul_apply] at h
  simp only [conjTranspose_apply, Matrix.one_apply] at h
  exact h

end Coords.FrameResolution

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
