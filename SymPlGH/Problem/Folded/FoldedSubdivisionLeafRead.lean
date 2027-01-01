module

public import SymPlGH.Problem.Folded.FoldedSubdivisionCoefficients
public import SymPlGH.Complexity.Structured.OptionMap

/-!
# Read an original or subdivision coefficient leaf

The full emitted atlas count separates original leaf keys from the
added cup keys. Each cup keeps its original signed tape addresses.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_foldedSubdivisionLeafRead := natBitEncoding
abbrev W_foldedSubdivisionLeafRead := foldedSubdivisionCupWordsBits
abbrev FoldedSubdivisionLeafRead.Cup := optionBitEncoding W_foldedSubdivisionLeafRead
open FoldedSubdivisionLeafRead
abbrev FoldedSubdivisionLeafRead.Cups := listBitEncoding Cup
abbrev FoldedSubdivisionLeafRead.Catalogue := prodBitEncoding N_foldedSubdivisionLeafRead Cups
abbrev FoldedSubdivisionLeafRead.Leaf := sumBitEncoding N_foldedSubdivisionLeafRead W_foldedSubdivisionLeafRead
abbrev FoldedSubdivisionLeafRead.Reply := optionBitEncoding Leaf

/-- Read a leaf key using the fixed atlas count and the appended cup
catalogue. An unavailable cup address produces an empty option. -/
def foldedSubdivisionLeafReadProgram :
    Program ((ℕ × List (Option FoldedSubdivisionCupWords)) × ℕ) (Option (ℕ ⊕ FoldedSubdivisionCupWords))
      (prodBitEncoding Catalogue N_foldedSubdivisionLeafRead) Reply := by
  let catalogue := projectFirst Catalogue N_foldedSubdivisionLeafRead
  let key := projectSecond Catalogue N_foldedSubdivisionLeafRead
  let count := (projectFirst N_foldedSubdivisionLeafRead Cups).comp catalogue
  let cups := (projectSecond N_foldedSubdivisionLeafRead Cups).comp catalogue
  let old := lessThan.comp (key.fanout count)
  let original := (optionSome Leaf).comp ((sumInl N_foldedSubdivisionLeafRead W_foldedSubdivisionLeafRead).comp key)
  let position := subtract.comp (key.fanout count)
  let cup := (selectFramedListGetD Cup none).comp (position.fanout cups)
  let inserted := (mapOptionProgram (sumInr N_foldedSubdivisionLeafRead W_foldedSubdivisionLeafRead) (0,0)).comp cup
  exact (selectByBool Reply).comp (old.fanout (original.fanout inserted))

attribute [local irreducible] foldedSubdivisionCoefficientIndexProgram

end SymPlGH.Record
