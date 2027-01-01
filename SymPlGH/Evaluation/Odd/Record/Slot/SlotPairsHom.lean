module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentLaws
public import SymPlGH.Evaluation.Frames.CarrierHom

/-!
# Natural maps of carriers pass the pairs (Lemmas 13.19 and 15.17)

Lemma 13.19 (an opened map is a morphism when it is natural for the passages of the codes; the passage
through a word is the successive passage through its letters), Lemma 15.17.

* `slotPairsPass_hom`: **a natural map of carriers intertwines every block of the passage of `n` pairs**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames

variable {F : CodeFamily Bool} {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **A natural map of carriers intertwines the passages of the pairs**: every block of the passage of `n` pairs
through the target after the map is the map after the block through the source. -/
theorem slotPairsPass_hom {P : F.Carrier X} {Q : F.Carrier Y} {M : Matrix Y X ℂ}
    (h : CodeFamily.Carrier.Hom P Q M) :
    ∀ (n : ℕ) (a b : Fin n → F.X false × F.X true),
      passageBlock (slotPairsPass Q n) a b * M = M * passageBlock (slotPairsPass P n) a b
  | 0, a, b => by
    have hb : ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (R : F.Carrier Z),
        passageBlock (slotPairsPass R 0) a b = 1 := by
      intro Z _ _ R
      ext y z
      simp [passageBlock, slotPairsPass, Matrix.one_apply]
    rw [hb, hb, Matrix.one_mul, Matrix.mul_one]
  | n + 1, a, b => by
    have e : ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (R : F.Carrier Z),
        passageBlock (slotPairsPass R (n + 1)) a b =
          passageBlock (R.pass false) (a 0).1 (b 0).1 * passageBlock (R.pass true) (a 0).2 (b 0).2 *
            passageBlock (slotPairsPass R n) (Fin.tail a) (Fin.tail b) := by
      intro Z _ _ R
      rfl
    rw [e, e, Matrix.mul_assoc, slotPairsPass_hom h n, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ M, h true,
      ← Matrix.mul_assoc, h false]
    simp only [Matrix.mul_assoc]

end SymPlGH.Evaluation.Odd.Codes
