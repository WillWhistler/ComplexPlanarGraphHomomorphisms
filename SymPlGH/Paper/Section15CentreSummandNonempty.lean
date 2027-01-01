module

public import SymPlGH.Paper.Section15CentreCutCopiesAt
public import SymPlGH.Paper.Section15CentreRefinement
public import SymPlGH.Evaluation.Odd.Fine.FlatCupClosures

/-!
# The centre of the cut of a cell has a block

The host of the carried fine strands at a corner of a refined reference is the balanced product `R ⊗ L` of two opened
letters, free over the corner: its coordinates number `|Y_L| |Y_R| τ(1)`, `τ(1) = k > 0` the size of the
orthonormal basis of the corner, and the letters have the coordinates of the fine strands. So the host has a
coordinate, its matching cut algebra is not zero, and the block units of the centre, adding up to `1`, are not none.

* `FineCut.carriedStrands_host_card`: the number of coordinates of the carried host;
* `FineCut.carriedStrands_host_nonempty`: **the carried host has a coordinate** when the letters have;
* `FineCut.centreCutHost_nonempty`: the host of the cut refined by the numbered centre has a coordinate;
* `Lemma1517Stubs.RNatCell.centreSummand_nonempty`: **the centre of the cut of a cell has a block**.

Paper: Lemma 15.17(b); Lemma 15.17; Section 15.4.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces SymPlGH.TwoSorted

attribute [local instance] StrandComponent.positionGroup

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T} {d : FineCodeData X CR CL}

namespace FineCut

section Host

variable {Y : Type} [Fintype Y] [DecidableEq Y] {m : Matrix Y (Y × Y) ℂ} {η : Matrix Y Unit ℂ}
  {r' : ℕ} {V' : Matrix Y (Fin r') ℂ} {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {hV' : CornerData (regularAlg m laws) V'} {hp' : V' * V'ᴴ ∈ regularAlg m laws}
  {Dl : Bool → OpenedLetterData laws std hV' hp'} {hk' : 0 < (cornerRefFrobenius hV').k}
  {c : FineCut d} {B : c.Bridge Dl hk'}

/-- **The coordinates of the carried host**: the balanced product of the two opened letters, the left one free over
the corner, has `|Y_L| |Y_R| k` coordinates, `k` the size of the orthonormal basis of the corner. -/
theorem carriedStrands_host_card (hB : c.Realizable B) :
    ((Fintype.card (FineCut.carriedStrands hB).host.H.bo.bim.ι : ℕ) : ℂ) =
      (Fintype.card (Dl false).Y : ℂ) * ((Fintype.card (Dl true).Y : ℂ) * ((cornerRefFrobenius hV').k : ℂ)) := by
  change ((Fintype.card (BimCat.tensorObj (FineCut.carriedStrands hB).KR.A.obj.bo
    (FineCut.carriedStrands hB).KL.A.obj.bo).bim.ι : ℕ) : ℂ) = _
  have e1 := RefBimodule.trace_balancing_of_free_left (FineCut.carriedStrands hB).KR.A.obj.bo.bim
    (FineCut.carriedStrands hB).KL.A.obj.bo.bim (cornerRefFrobenius hV') (Fintype.card (Dl false).Y : ℂ)
    (Dl false).trace_letter_left
  rw [card_tensorObj, e1]
  have e := (Dl true).card_letter
  rw [tau_one_eq_card] at e
  exact congrArg (fun z => (Fintype.card (Dl false).Y : ℂ) * z) e

/-- **The carried host has a coordinate** when the two opened letters have. -/
theorem carriedStrands_host_nonempty (hB : c.Realizable B) (hY : ∀ p, Nonempty (Dl p).Y) :
    Nonempty (FineCut.carriedStrands hB).host.H.bo.bim.ι := by
  have hne : ((Fintype.card (FineCut.carriedStrands hB).host.H.bo.bim.ι : ℕ) : ℂ) ≠ 0 := by
    rw [carriedStrands_host_card hB]
    have := hY true
    have := hY false
    exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (Nat.cast_ne_zero.mpr hk'.ne'))
  exact Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (fun h => hne (by rw [h, Nat.cast_zero])))

end Host

/-- **The host of the cut refined by the numbered centre has a coordinate**: the opened letters at the corner have
the coordinates of the fine strands. -/
theorem centreCutHost_nonempty (c : SymPlGH.Evaluation.Odd.Fine.FineCut d) :
    Nonempty ((FineCut.centreCornerAt c).centreRefinedCut
      ((FineCut.centreCornerAt c).realizable (FineCut.readersRealizable _))
      (FineCut.summandBalanced c)).Ks.host.H.bo.bim.ι :=
  carriedStrands_host_nonempty ((FineCut.centreCornerAt c).realizable (FineCut.readersRealizable _)) fun p => by
    exact Fintype.card_pos_iff.mp (lt_of_lt_of_eq (@Fintype.card_pos _ _ (by exact d.nonempty p))
      ((FineCut.centreWire c).centreLetters_Y (FineCut.centreCornerAt c).hV (FineCut.centreCornerAt c).hp
        (FineCut.centreCornerAt c).passing.pass p).symm)

end FineCut

end SymPlGH.Paper.Section15

namespace SymPlGH.Paper.Section15Steps.Lemma1517Stubs.RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Record.RNatCell SymPlGH.Paper.Section15Steps SymPlGH.Paper.Section15

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)

/-- **The summands of the grade-zero algebra at the cell are not empty**: the centre of the cut has a block. -/
theorem centreSummand_nonempty :
    Nonempty (Fin (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)).r) := by
  by_contra h
  have : IsEmpty (Fin (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)).r) := not_nonempty_iff.mp h
  obtain ⟨i⟩ := FineCut.centreCutHost_nonempty Yc.jFineCut
  have hs := (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)).sum
  rw [Finset.univ_eq_empty, Finset.sum_empty] at hs
  have e := congrFun (congrFun hs i) i
  have h1 : (1 : Matrix _ _ ℂ) i i = 1 := Matrix.one_apply_eq i
  exact zero_ne_one ((e.trans h1 : _) : (0 : ℂ) = 1)

end SymPlGH.Paper.Section15Steps.Lemma1517Stubs.RNatCell
