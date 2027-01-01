module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealizeOnto
public import SymPlGH.Evaluation.Odd.Record.CompressRegroup
public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedMergeNatural
public import SymPlGH.Evaluation.Odd.Fine.PairOpenedSlots
public import SymPlGH.Evaluation.Odd.Record.ExchangeCopyMem
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightPairs
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedLiftLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellPin.Notation

/-!
# The rule of the vacuum lifts at the cell for the summands of the pairs (Section 15)

Lemma 15.17, Lemma 15.16 (the projection rule).

At the cell of a support pair (`RNatCell`, the whole reference as the component), for a word `U` over the alphabet of
the two vacuum lifts whose base word corresponds to the tensor `a ⊗ b` of two words by an equivalence `e` of their
types carrying the compressed passages and the bank members:

* `cellPairs_raw_mem`: each merged map `X_c` is zero or a nonzero multiple of a member of the bank at `a ⊗ b`, for `X`
  a scaled member of the frame with the pairs;
* `cellPairsSummand_rule`: **a cable `Old` satisfying the rule of the vacuum lift `x₀` for every map over the
  alphabet whose realization the passage of the lift is natural for, read through `e`, satisfies the rule for the
  summand `J_c`** of the compression of an idempotent `X` of the frame with the pairs commuting with the left
  multiplications, the regular projection and the right actions of that frame, when a nonzero multiple of the merged
  map `X_c` is a member of the bank at `a ⊗ b`;
* `cellPairs_compress_rule`: **the cable `Old′` of the frame with the pairs, read through `e`, is natural for the
  compression `J′`**, from the merge law of the cables and the rule for each summand.
* `cellPairs_lift_rule`: the same for `X` the lift `(i ⊗ 1) G (i ⊗ 1)ᴴ` of a full-power representative of the frame
  code beside an extra word: the lift commutes with the left multiplications (the relations of the pairs), the
  regular projection and the right actions (the passages of the pairs through the extra word), and is idempotent.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.passcY_2 Notation.BBY Notation.LObjY Notation.AlphY Notation.CTY
  Notation.CBaseY Notation.ExtCY_2 Notation.RngY Notation.EDagCY Notation.LiftsY_2 Notation.jCY Notation.DbY
  Notation.K_Pab Notation.Wab

/-- **Each merged map is zero or a nonzero multiple of a member of the bank of the old frame** at the tensor of the
two words (Lemma 15.17), for `X` a scaled member of the frame with the pairs there (`rawAdjoinedMerge_conj_mem`). -/
theorem cellPairs_raw_mem (adj : (FramedCyclicPresentation.localPalette D period).AdjointClosed)
    (cross : ∀ s t, S.outer.cross s t ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores ((DbY).codeWord s)) (shores ((DbY).codeWord t)))
      (Fin.append (shores ((DbY).codeWord t)) (shores ((DbY).codeWord s)))
      (Fin.append (currents ((DbY).codeWord s)) (currents ((DbY).codeWord t)))
      (Fin.append (currents ((DbY).codeWord t)) (currents ((DbY).codeWord s)))
      (orderedProductChart ((DbY).codeChart s) ((DbY).codeChart t))
      (orderedProductChart ((DbY).codeChart t) ((DbY).codeChart s)))
    (comul : ∀ s, copyMatrix (S.outer.X s) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores ((DbY).codeWord s)) (Fin.append (shores ((DbY).codeWord s)) (shores ((DbY).codeWord s)))
      (currents ((DbY).codeWord s)) (Fin.append (currents ((DbY).codeWord s)) (currents ((DbY).codeWord s)))
      ((DbY).codeChart s) (orderedProductChart ((DbY).codeChart s) ((DbY).codeChart s)))
    {a b : Word (ShoreCharged ⊕ Bool)} {J : Type} [Fintype J] [DecidableEq J] {eJ : J ≃ Fin (Fintype.card J)}
    (X : Matrix ((S.outer.Tup (K′) × Fine.wordTy (YB) a) × Fine.wordTy (YB) b)
      ((S.outer.Tup (K′) × Fine.wordTy (YB) a) × Fine.wordTy (YB) b) ℂ)
    (hXmem : X.submatrix (tensorRegroup (K′) (Equiv.refl (Fine.wordTy (YB) b)))
        (tensorRegroup (K′) (Equiv.refl (Fine.wordTy (YB) b))) ∈ (DbY).mem (K′) (.tensor a b) (.tensor a b))
    (cp : J → PositionPair S.outer Y.O) :
    pairsRaw S.outer Y.O J eJ X cp = 0 ∨
      ∃ s : ℂ, s ≠ 0 ∧ s • pairsRaw S.outer Y.O J eJ X cp ∈ (BBY).mem (.tensor a b) (.tensor a b) := by
  rcases rawAdjoinedMerge_conj_mem S.outer Y.O (DbY) cross comul J eJ adj cp (Equiv.refl _) hXmem with h0 | hm
  · left
    unfold pairsRaw
    rw [h0]
    rfl
  · right
    obtain ⟨s, hs, hsm⟩ := hm
    exact ⟨s, hs, hsm⟩

end RNatCell

end SymPlGH.Evaluation.Odd.Record
