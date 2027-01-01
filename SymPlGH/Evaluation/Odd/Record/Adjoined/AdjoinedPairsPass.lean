module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPairDefs
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentLaws
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPairsCable

/-!
# The cell passage of the pairs (Lemmas 13.19 and 15.17)

Lemma 15.17 (the presentation of `A` over the full old power `K'`, with one old pair for every
factor that is a bundle; `K'` acts by the two outside actions; lifts at independent
slots, the other slots supplying their units), Lemma 13.19 (the product law and the opened points).

`FrameChain.SlotPairsPassMerge F`: for every carrier of the family `F` of COPY codes on two sorts, a pair passing the
carrier and then merged into `n` pairs, all passing back through the carrier, is the pairs passing back and the pair
merged into them. It holds for every `F` (`FrameChain.slot_pairs_pass_merge`): the merge of a pair passes the carrier
(`slotPairsPass_mul_merge`), and the passage of the pairs is unitary (`slotPairsPass_unitary`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open scoped Matrix Kronecker

namespace FrameChain

section PairCable

variable (F : CodeFamily Bool)

/-- **The cell passage of the pairs** (Lemmas 13.19 and 15.17): a pair passing a carrier and then merged into `n`
pairs, all passing back through the carrier, is the pairs passing back and the pair merged into them. -/
def SlotPairsPassMerge : Prop :=
  ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (Pc : F.Carrier Y) (n : ℕ) (j : Fin n),
    (slotPairsPass Pc n)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ pairMerge F n j) *
        (slotPairPass Pc ⊗ₖ (1 : Matrix (Fin n → F.X false × F.X true) (Fin n → F.X false × F.X true) ℂ)).submatrix
          (Equiv.prodAssoc Y (F.X false × F.X true) (Fin n → F.X false × F.X true)).symm
          (Equiv.prodAssoc (F.X false × F.X true) Y (Fin n → F.X false × F.X true)).symm =
      (pairMerge F n j ⊗ₖ (1 : Matrix Y Y ℂ)) *
        ((1 : Matrix (F.X false × F.X true) (F.X false × F.X true) ℂ) ⊗ₖ (slotPairsPass Pc n)ᴴ).submatrix
          (Equiv.prodAssoc (F.X false × F.X true) (Fin n → F.X false × F.X true) Y) id

/-- **The cell passage of the pairs holds** for every family of COPY codes on two sorts: the merge of a pair passes
the carrier (`slotPairsPass_mul_merge`: the product law of the frame of the pairs, the units of the other pairs
passing literally), and the passage of the pairs is unitary (`slotPairsPass_unitary`). -/
theorem slot_pairs_pass_merge : SlotPairsPassMerge F := fun Pc n j =>
  slotPairsPass_adjoint_merge Pc n j (pairMerge F n j) (fun _ _ => rfl) (slotPairsPass_unitary Pc n).1
    (slotPairsPass_unitary Pc n).2

end PairCable

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
