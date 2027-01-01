module

public import SymPlGH.Paper.Section15HostPassageFull
public import SymPlGH.Paper.Section15RootsPresentation
public import SymPlGH.Evaluation.Odd.Record.R.RNatCell

/-!
# Lemma 15.35 at the cells

Every cyclic datum of finite type is presented, with the same weighted matrix, over a field with a conjugation and the
square roots (`exists_rootsPresentation`). At that presentation, at every support pair, every charged support datum
and every cell (its matrices of the shores, the transfer of the banks, the conjugation and the square roots), for every
number of places and every place, **Lemma 15.35** ((7d) the host) holds in full (`lemma_15_35_full_cells`): the span
`Z` is closed under the product and contains the identity, the returning string with the lists adjoined is `p𝒩 ⊗ Z`
with its product and unit, the passage `c_Z` respects the product of `Z`, has the identity transparent and reads `ĉ`
on the matrices of `Y`; the fine classes of rows pass `Z` by `c_Z` (the passage laws: unitary, the copy law and the
ones law, its entries a magic unitary), and `c_Z` and its adjoint are realisable, on the wire of the fine classes of
every fine code datum.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Paper.Section15
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- **Lemma 15.35 ((7d) the host)** at the cells, with the passage laws and the realisability of `c_Z`. -/
theorem lemma_15_35_full_cells {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
    {period : ℕ} [NeZero period] (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType) :
    ∃ (P' : Presentation (q ^ 1) (q ^ 1)) (R' : ResiduePalette P') (D' : FramedProductData P' R')
      (C' : FramedCyclicPresentation D' period) (finite' : C'.HasFiniteRawType) (_ : D'.ConjugationRoots),
      RootsPresentationOf D C D' C' ∧
      ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D' period))
        [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
        (S : ChargedSupportInputs D' period pair) (cell : RNatCell S C' finite') (k : ℕ) (r : Fin k),
        type_of% (Corner.lemma_15_35_full cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive k r) := by
  obtain ⟨P', R', D', C', roots', finite', rep⟩ := exists_rootsPresentation C finite
  exact ⟨P', R', D', C', finite', roots', rep, fun pair _ _ S cell k r =>
    Corner.lemma_15_35_full cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive k r⟩

/-- **Lemma 15.35 ((7d) The host).** The printed statement: `lemma_15_35_full_cells`. -/
alias Corner.host_algebra := lemma_15_35_full_cells

end SymPlGH.Paper.Section15Steps
