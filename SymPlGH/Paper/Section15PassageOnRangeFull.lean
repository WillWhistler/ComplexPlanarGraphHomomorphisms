module

public import SymPlGH.Paper.Section15TransferWireLemma
public import SymPlGH.Paper.Section15StepsStringPassagesProofTransferRange
public import SymPlGH.Paper.Section15StepsColumnsTransferRange
public import SymPlGH.Paper.Section15RootsPresentation
public import SymPlGH.Evaluation.Odd.Record.R.RNatCell

/-!
# Passage through the transfer wire in Lemma 15.36

The finite-power hypotheses for compression follow from the finite raw type by the
two bank transfers. Thus both transfer passages satisfy the block laws on the cut,
at the same presentation and the same cell as the other clauses of Lemma 15.36.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Paper.Section15
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section AtShore

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

include xfer roots conj keep

/-- Passage of the fine classes of rows on the range of the transfer projection. -/
theorem lemma_15_36_onRange (positive : 0 < q) (N : ℕ) (r : Fin (N + 1)) :
    PassageOnRange (Corner.transferProj M (N + 1) r) (Corner.transferPass M (N + 1) r) :=
  Corner.transferPass_onRange M (N + 1) r
    (transfer_finitePowerRays M xfer roots conj keep positive N r)

/-- Passage of the fine classes of columns on the range of the opposite transfer projection. -/
theorem lemma_15_36_columns_onRange [Nonempty pair.leftSupport] (positive : 0 < q) (N : ℕ) (r : Fin (N + 1)) :
    PassageOnRange (Corner.transferProjC M (N + 1) r) (Corner.transferPassC M (N + 1) r) :=
  Corner.transferPassC_onRange M (N + 1) r
    (transfer_finitePowerRaysC M xfer roots conj keep positive N r)

end AtShore

/-- All eight clauses for both shores and the full passage laws for the two transfer wires.
The presentation is common to every support pair, charged support datum, cell, list length and place. -/
theorem lemma_15_36_full_with_passages {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
    {period : ℕ} [NeZero period] (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType) :
    ∃ (P' : Presentation (q ^ 1) (q ^ 1)) (R' : ResiduePalette P') (D' : FramedProductData P' R')
      (C' : FramedCyclicPresentation D' period) (finite' : C'.HasFiniteRawType) (_ : D'.ConjugationRoots),
      RootsPresentationOf D C D' C' ∧
      ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D' period))
        [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
        (S : ChargedSupportInputs D' period pair) (cell : RNatCell S C' finite') (N : ℕ) (r : Fin (N + 1)),
        (type_of% (lemma_15_36_core cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive N r) ∧
          type_of% (lemma_15_36_columns cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive N r)) ∧
        PassageOnRange (Corner.transferProj cell.M (N + 1) r) (Corner.transferPass cell.M (N + 1) r) ∧
        PassageOnRange (Corner.transferProjC cell.M (N + 1) r) (Corner.transferPassC cell.M (N + 1) r) := by
  obtain ⟨P', R', D', C', roots', finite', rep⟩ := exists_rootsPresentation C finite
  exact ⟨P', R', D', C', finite', roots', rep, fun pair _ _ S cell N r =>
    ⟨⟨lemma_15_36_core cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive N r,
      lemma_15_36_columns cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive N r⟩,
      lemma_15_36_onRange cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive N r,
      lemma_15_36_columns_onRange cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive N r⟩⟩

/-- **Lemma 15.36 ((7e) The transfer wire).** The printed statement: `lemma_15_36_full_with_passages`. -/
alias lemma_15_36 := lemma_15_36_full_with_passages

end SymPlGH.Paper.Section15Steps
