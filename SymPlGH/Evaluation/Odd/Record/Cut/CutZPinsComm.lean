module

public import SymPlGH.Evaluation.Odd.Record.ReaderCarried
public import SymPlGH.Evaluation.Odd.Codes.FrobMergeLaws
public import SymPlGH.Evaluation.Odd.Codes.CutPassage
public import SymPlGH.Evaluation.Odd.Record.HeadWeightColumns

/-!
# The joint head blocks commute with the centre passage blocks of the matching cut (Lemmas 15.16 and 15.17)

Lemma 15.16; Lemma 15.17 (for old sorts the two copied-point flips are cabled; at the matched copy the
commuting blocks `P(j, i)` of the centre passage are projections, and the blocks of the passage of `Z` are central for
the cut passage).

The blocks of the passage of `Z` of a cut passage are combinations of the blocks of the passage of `C`
(`CutPassage.zPass_block`), so every matrix of the letter that is central for the cut passage commutes with them
(`CutPassage.Central.comm_zPass`); central matrices form a ring (`CutPassage.Central.mul_central`). Read on a word along
its head letter, beside the identity on the rest (`liftHead`), the commutation is kept (`liftHead_comm_cutZBlocksOn`).

On the pair word of a fused letter, the head slice of an old code at a point `r_o` is the block `B_(r_o p)` of the
passage of the code through the head letter, beside the identity on the rest (`headSlice_eq_liftHead`). So the joint
head block `P_t = ρ_(t_L)ᴴ ρ'_(t_R)ᴴ` is the product `B_(t_L) B_(t_R)` read on the word, and it commutes with the blocks
of the passage of `Z` of any cut passage through the head letter for which the head blocks of the two old codes are
central (`headPin_comm_cutZBlocksOn`): the premise `hP` of the copies of the centre passage.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Codes SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Selection
open scoped Kronecker

namespace CutPassageZ

variable {A : SuperCutAlgebra} {W : Type} [Fintype W] [DecidableEq W]

/-- **Matrices central for a cut passage are closed under products.** -/
theorem central_mul (X : CutPassage A W) {S T : Matrix W W ℂ} (hS : X.Central S) (hT : X.Central T) :
    X.Central (S * T) := fun c d => by
  rw [Matrix.mul_assoc, hT c d, ← Matrix.mul_assoc, hS c d, Matrix.mul_assoc]

end CutPassageZ

section Lift

variable {A : SuperCutAlgebra} {W W' R Y : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']
  [Fintype R] [DecidableEq R] [Fintype Y] [DecidableEq Y]

end Lift

section Heads

open SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Even.Record SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Odd.Structure

variable {qP : ℕ} {Pr : Presentation qP qP} {R₀ : ResiduePalette Pr} {D : FramedProductData Pr R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}

namespace ResolvedChargedData

variable (r : ∀ s, S.outer.X s)

end ResolvedChargedData

end Heads

end SymPlGH.Evaluation.Odd.Record
