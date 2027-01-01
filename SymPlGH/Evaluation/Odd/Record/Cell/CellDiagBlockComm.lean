module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellDiagTransports

/-!
# Passages keeping an opened range from block commutation (Lemma 15.17)

Lemma 15.17 (the crossings with the old codes are the old passage and its inverse),
Lemma 15.17.

A passage `C` of a code through an opened word keeps the opened range `emb Q embᴴ` of a projection `Q` of a code in it
block by block (`passageBlock C x r` commutes with `emb Q embᴴ`) exactly when its restriction to the code keeps `Q`
(`restrict_keep_of_blockComm`). So the outer codes keep the range of the sub-code of a code of the cell when the blocks
of their passages through the opened word commute with the opened range (`mixKeep_of_blockComm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Kronecker

section BlockComm

variable {O H X : Type} [Fintype O] [DecidableEq O] [Fintype H] [DecidableEq H] [Fintype X] [DecidableEq X]

/-- **Block commutation is commutation with the range beside the identity**: if every block of `C` commutes with `G`,
`(G ⊗ 1) C = C (1 ⊗ G)`. -/
theorem kron_mul_of_blockComm (C : Matrix (O × X) (X × O) ℂ) (G : Matrix O O ℂ)
    (h : ∀ x r, passageBlock C x r * G = G * passageBlock C x r) :
    (G ⊗ₖ (1 : Matrix X X ℂ)) * C = C * ((1 : Matrix X X ℂ) ⊗ₖ G) := by
  ext ⟨y, x⟩ ⟨r, z⟩
  have e := congrFun (congrFun (h x r) y) z
  simp only [Matrix.mul_apply, passageBlock] at e
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← e, Finset.sum_eq_single r (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- **The restriction of a passage keeps a projection when its blocks commute with the opened projection**: for an
isometry `emb` (`embᴴ emb = 1`) and `Qᴴ = Q`, the adjoint of the restriction `(emb ⊗ 1)ᴴ C (1 ⊗ emb)` keeps `Q`. -/
theorem restrict_keep_of_blockComm (C : Matrix (O × X) (X × O) ℂ) (emb : Matrix O H ℂ) (hemb : embᴴ * emb = 1)
    (Q : Matrix H H ℂ) (hQ : Qᴴ = Q)
    (h : ∀ x r, passageBlock C x r * (emb * Q * embᴴ) = (emb * Q * embᴴ) * passageBlock C x r) :
    ((emb ⊗ₖ (1 : Matrix X X ℂ))ᴴ * C * ((1 : Matrix X X ℂ) ⊗ₖ emb))ᴴ * (Q ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ Q) * ((emb ⊗ₖ (1 : Matrix X X ℂ))ᴴ * C * ((1 : Matrix X X ℂ) ⊗ₖ emb))ᴴ := by
  set G := emb * Q * embᴴ with hG
  have hGa : Gᴴ = G := by
    rw [hG, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hQ, Matrix.mul_assoc]
  have hC := kron_mul_of_blockComm C G h
  have hCa : Cᴴ * (G ⊗ₖ (1 : Matrix X X ℂ)) = ((1 : Matrix X X ℂ) ⊗ₖ G) * Cᴴ := by
    have e := congrArg conjTranspose hC
    simpa only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hGa] using e
  have hGe : G * emb = emb * Q := by
    rw [hG, Matrix.mul_assoc, hemb, Matrix.mul_one]
  have heG : embᴴ * G = Q * embᴴ := by
    rw [hG, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hemb, Matrix.one_mul]
  have r1 : (emb ⊗ₖ (1 : Matrix X X ℂ)) * (Q ⊗ₖ (1 : Matrix X X ℂ)) =
      (G ⊗ₖ (1 : Matrix X X ℂ)) * (emb ⊗ₖ (1 : Matrix X X ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hGe, Matrix.mul_one]
  have r2 : ((1 : Matrix X X ℂ) ⊗ₖ embᴴ) * ((1 : Matrix X X ℂ) ⊗ₖ G) =
      ((1 : Matrix X X ℂ) ⊗ₖ Q) * ((1 : Matrix X X ℂ) ⊗ₖ embᴴ) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, heG, Matrix.mul_one]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker, conjTranspose_one]
  simp only [Matrix.mul_assoc]
  rw [r1, ← Matrix.mul_assoc Cᴴ, hCa, Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix X X ℂ) ⊗ₖ embᴴ), r2]
  simp only [Matrix.mul_assoc]

end BlockComm

section OldMix

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  (S : ChargedSupportInputs D period pair)

/-- **An outer code keeps a projection of a code realized in an opened word when the blocks of its passage through
the opened word commute with the opened projection** (Lemma 15.17). -/
theorem oldMix_keep_of_blockComm (K : SymPlGH.Evaluation.Odd.Codes.FrobCode) (w : List (Fin (Charged.dLetters period)))
    (emb : Matrix (openedIdx S w) K.H ℂ) (hemb : embᴴ * emb = 1) (Q : Matrix K.H K.H ℂ) (hQ : Qᴴ = Q) (o : Bool)
    (h : ∀ x r, passageBlock (oldCable S o w) x r * (emb * Q * embᴴ) =
      (emb * Q * embᴴ) * passageBlock (oldCable S o w) x r) :
    (oldMix S K w emb o)ᴴ * (Q ⊗ₖ (1 : Matrix (S.outer.X o) (S.outer.X o) ℂ)) =
      ((1 : Matrix (S.outer.X o) (S.outer.X o) ℂ) ⊗ₖ Q) * (oldMix S K w emb o)ᴴ :=
  restrict_keep_of_blockComm (oldCable S o w) emb hemb Q hQ h

/-- The range of an isometry is self-adjoint. -/
theorem mul_conjTranspose_self_adj {H k : Type} [Fintype k] (Dm : Matrix H k ℂ) : (Dm * Dmᴴ)ᴴ = Dm * Dmᴴ := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose]

end OldMix

end SymPlGH.Evaluation.Odd.Record
