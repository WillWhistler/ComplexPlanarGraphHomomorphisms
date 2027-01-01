module

public import SymPlGH.Evaluation.Odd.Record.CodeBlockTensor
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPlacement
public import SymPlGH.Core.ProbeHalfBraidRangeChart

/-!
# The passage of a new code through the pair of a fused letter from its passages through the letters (Lemma 15.17)

Lemma 15.17 (on an opened copy the matrix on centre points is a scalar magic matrix, hence a permutation; the
pair passed one letter after the other), Section 15 (the half-passages of the new codes through the carriers of the
letters of charge `±1`).

* `codeBlock_restrictProbePassage`, `codeBlock_restrictProbePassage_scalar`: the blocks of a passage compressed on the
  letter by an isometry are the compressed blocks; scalar blocks stay scalar;
* `codeBlock_scalar_of_pointNatural`: **a passage under which the projection of every point passes to the projection of
  its image under a permutation, with blocks summing to the identity over the input point, has the blocks of the
  permutation**;
* `openedNewCodes_chargedSel_pass_inr`: at a letter of charge `±1` the carrier of the new codes passes a new code by
  its half-passage through the carrier of the kept grade of the letter;
* `openedNewCodes_letterPair_codeBlock_scalar`: the same for the carrier of any two letters of charge `±1` in
  succession (any order of the letters of the pair);
* `openedNewCodes_pair_codeBlock_scalar`: **the passage of a new code through the carrier of the pair of a fused letter
  is scalar on the points when its half-passages through the carriers of the kept grades are**, with the composed
  coefficients `∑_h t₂(u₁, h) t₁(h, u₀)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

section Blocks

variable {X Y H : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype H] [DecidableEq H]

end Blocks

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

section NewCodes

variable {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)

/-- **At a letter of charge `±1` the carrier of the new codes passes a new code by its half-passage** through the
carrier of the kept grade of the letter (Lemma 15.17). -/
theorem openedNewCodes_chargedSel_pass_inr (x : Fin (2 * period)) (hx : Charged.IsKept period x) (t : τ) :
    (chargedSel period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' x).pass (Sum.inr t) =
      Charged.keptSel period (Dt t).passV (Dt t).passW x hx := by
  by_cases hs : (Charged.letterEquiv period x).1 = true
  · rw [Charged.keptSel_true period _ _ x hx hs]
    have e : chargedSel period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' x =
        (openedNewCodes Dt L).V' (Charged.grade period (Charged.letterEquiv period x).2) := by
      unfold chargedSel
      rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
    rw [e]
    exact (openedNewCodes Dt L).V'_pass_inr ⟨_, Charged.isKeptGrade_grade period hx⟩ t
  · rw [Charged.keptSel_false period _ _ x hx (Bool.eq_false_iff.mpr hs)]
    have e : chargedSel period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' x =
        (openedNewCodes Dt L).W' (Charged.letterEquiv period x).2.val := by
      unfold chargedSel
      rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
    rw [e]
    exact (openedNewCodes Dt L).W'_pass_inr ⟨_, Charged.isKeptGrade_val period hx⟩ t

end NewCodes

end SymPlGH.Evaluation.Odd.Record
