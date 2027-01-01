module

public import SymPlGH.Evaluation.Odd.Codes.FrameOldPass
public import SymPlGH.Evaluation.Odd.Record.Cell.CellOnePairRead
public import SymPlGH.Evaluation.Odd.Fine.FrameBaseChange

/-!
# A matrix opened by the slots before the last two passes a base through the old word (Lemmas 15.17 and 13.19)

Lemma 15.17 (the opening `1 ⊗ f` by the slots before the last pair), Lemma 13.19.

A base passing the old word of an opening and then a carrier passes the first old letter on its own; a matrix opened by
the first slot is the identity of that letter beside a matrix of the other slots. So a matrix opened by the slots before
the last two commutes with the blocks of this passage as soon as its matrix at the last two slots commutes with the
blocks of the passage of the base through the last two old letters and then the carrier (`pairOpened_oldWordPass`, by
induction on the slots, with `successiveCarrierPassage_hostChart_slide`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Codes.CopyFrame SymPlGH.Evaluation.Odd.Codes.FrameChain
open scoped Matrix Kronecker

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (F : CodeFamily σ) (G : FrobCodeFamily τ) (M : FrobMixedCrossing F.toFrob G) {Ω : Type} [Fintype Ω]
  [DecidableEq Ω] (P : F.Carrier Ω) {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- A frame matrix read on the coordinates of the old word. -/
abbrev oldWordMat {N : ℕ} (s : Fin N → σ) (Mt : Matrix (F.Tup s × Z) (F.Tup s × Y) ℂ) :
    Matrix ((F.toFrob.sum G M).word (oldWord τ s) × Z) ((F.toFrob.sum G M).word (oldWord τ s) × Y) ℂ :=
  Mt.submatrix (Prod.map (tupWord F G M s) id) (Prod.map (tupWord F G M s) id)

omit [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] in
/-- **A matrix opened by a first factor commutes with the blocks of a successive passage through the factor**, when
the matrix of the other factors commutes with the blocks of the passage through them. -/
theorem firstOpened_succ_block {X0 R : Type} [Fintype X0] [DecidableEq X0] [Fintype R] [DecidableEq R]
    (A0 : Matrix (X0 × Ω) (Ω × X0) ℂ) (B : Matrix (R × Ω) (Ω × R) ℂ) (CY : Matrix (Y × Ω) (Ω × Y) ℂ)
    (CZ : Matrix (Z × Ω) (Ω × Z) ℂ) (g : Matrix (R × Z) (R × Y) ℂ) (Mf : Matrix ((X0 × R) × Z) ((X0 × R) × Y) ℂ)
    (hM : ∀ x r z x' r' y, Mf ((x, r), z) ((x', r'), y) = if x = x' then g (r, z) (r', y) else 0)
    (hB : ∀ a c, passageBlock (successiveCarrierPassage B CZ) a c * g =
      g * passageBlock (successiveCarrierPassage B CY) a c) (a c : Ω) :
    passageBlock (successiveCarrierPassage (successiveCarrierPassage A0 B) CZ) a c * Mf =
      Mf * passageBlock (successiveCarrierPassage (successiveCarrierPassage A0 B) CY) a c := by
  have hMf : Mf = ((1 : Matrix X0 X0 ℂ) ⊗ₖ g).submatrix (Equiv.prodAssoc X0 R Z) (Equiv.prodAssoc X0 R Y) := by
    ext ⟨⟨x, r⟩, z⟩ ⟨⟨x', r'⟩, y⟩
    rw [hM]
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hs := successiveCarrierPassage_hostChart_slide A0 (successiveCarrierPassage B CZ) A0
    (successiveCarrierPassage B CY) (1 : Matrix X0 X0 ℂ) g (fun _ _ => by rw [Matrix.mul_one, Matrix.one_mul]) hB a c
  have hb : ∀ {A B : Type} (e : A ≃ B) (p : Matrix (B × Ω) (Ω × B) ℂ),
      passageBlock (p.submatrix (Prod.map e id) (Prod.map id e)) a c = (passageBlock p a c).submatrix e e :=
    fun _ _ => rfl
  rw [successiveCarrierPassage_assocReindex, successiveCarrierPassage_assocReindex, hMf, hb, hb,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hs]

/-- **A matrix opened by the slots before the last two commutes with the blocks of the passage of a base through the
old word and then a carrier**, as soon as its matrix at the last two slots commutes with the blocks of the passage
through the last two old letters and then the carrier. -/
theorem pairOpened_oldWordPass : ∀ {n : ℕ} (s : Fin (n + 2) → σ) {Mt : Matrix (F.Tup s × Z) (F.Tup s × Y) ℂ}
    {g : Matrix (F.Tup (Fine.lastTwo s) × Z) (F.Tup (Fine.lastTwo s) × Y) ℂ}, Fine.PairOpened s Mt g →
    ∀ (CY : Matrix (Y × Ω) (Ω × Y) ℂ) (CZ : Matrix (Z × Ω) (Ω × Z) ℂ),
    (∀ a c, passageBlock (successiveCarrierPassage
          (FrobCodeFamily.wordPassOf (oldPassOf F G M P) (oldWord τ (Fine.lastTwo s))) CZ) a c *
        oldWordMat F G M (Fine.lastTwo s) g =
      oldWordMat F G M (Fine.lastTwo s) g * passageBlock (successiveCarrierPassage
          (FrobCodeFamily.wordPassOf (oldPassOf F G M P) (oldWord τ (Fine.lastTwo s))) CY) a c) →
    ∀ a c, passageBlock (successiveCarrierPassage
          (FrobCodeFamily.wordPassOf (oldPassOf F G M P) (oldWord τ s)) CZ) a c * oldWordMat F G M s Mt =
      oldWordMat F G M s Mt * passageBlock (successiveCarrierPassage
          (FrobCodeFamily.wordPassOf (oldPassOf F G M P) (oldWord τ s)) CY) a c
  | 0, _, _, _, h, _, _, hp => by
    subst h
    exact hp
  | n + 1, s, Mt, g, ⟨g1, hf, hpo⟩, CY, CZ, hp => fun a c =>
    firstOpened_succ_block (P.pass (s 0))ᴴ
      (FrobCodeFamily.wordPassOf (oldPassOf F G M P) (oldWord τ (Fine.slotTail s))) CY CZ
      (oldWordMat F G M (Fine.slotTail s) g1) (oldWordMat F G M s Mt)
      (fun x r z x' r' y => hf x ((tupWord F G M (Fine.slotTail s)) r) z x' ((tupWord F G M (Fine.slotTail s)) r') y)
      (pairOpened_oldWordPass (Fine.slotTail s) hpo CY CZ hp) a c

end SymPlGH.Evaluation.Odd.Record
