module

public import SymPlGH.Paper.Section15GramAllBases
public import SymPlGH.Paper.Section15Lemma1517PrintedFull
public import SymPlGH.Paper.Section15CountsPiecesFull

/-! The all-bases Gram clause of Step 6, at the same cell and place as the counts. -/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Assembly.OuterJoin
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Paper.Section15


open Matrix SymPlGH.Evaluation.Odd.Codes

/-- Gram statement for the slices given by all orthonormal bases. -/
def SliceGramAll {H Y : Type} [Fintype H] [DecidableEq H] [Fintype Y]
    (F : H → Matrix Y Y ℂ) (d : ℂ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (U : Matrix H ι ℂ), U * Uᴴ = 1 →
    ∃ Q, IsOrthProjection Q ∧ famGram (fun t => ∑ z, U z t • F z) = d • Q

set_option maxHeartbeats 4000000 in
/-- The Gram part of 15.17(b) and 15.69 at every cell and place. -/
theorem pieces_b_gram_all :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (_hs : 1 < s) (finite : C.HasFiniteRawType)
      (_ : D.ConjugationRoots)
      (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
      [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
      {pc : CodeFamily.Tup (shoreFamily cell.M) bundleSort → ℂ} (hpc : IsPlace cell.M bundleSort pc),
      SliceGramAll
        (placeSlice (bundlePairAct cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive
          cell.d.conjMirror hpc true)) (cell.hostDB : ℂ) := by
  intro q P Rp D s C hs finite roots pair _ _ S cell pc hpc ι _ U hU
  exact famGram_rebasis_projection
    (lemma_15_17_printed_full C hs finite roots pair S cell hpc).2.2.2.2.1 U hU

/-- The four Step 6 counts with the all-bases Gram clause. -/
theorem lemma_15_69_all_bases :
    type_of% @RNatCell.lemma_15_69_full ∧ type_of% @pieces_b_gram_all :=
  ⟨@RNatCell.lemma_15_69_full, @pieces_b_gram_all⟩

end SymPlGH.Paper.Section15Steps
