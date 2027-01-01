module

public import SymPlGH.Problem.PersistentFoldedSubdivisionCoefficients
public import SymPlGH.Problem.Folded.FoldedIndexedCoefficientOwners
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# Match numbered folded sites with their stable owner addresses

The measured old graph enumerates its current owner sites. Auxiliary
contact and midpoint sites use numbers after that enumeration.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_foldedMeasuredOwnerNames := natBitEncoding
abbrev Sites_foldedMeasuredOwnerNames := listBitEncoding N_foldedMeasuredOwnerNames
abbrev FoldedMeasuredOwnerNames.O := optionBitEncoding N_foldedMeasuredOwnerNames
open FoldedMeasuredOwnerNames
abbrev FoldedMeasuredOwnerNames.Index := listBitEncoding O
abbrev FoldedMeasuredOwnerNames.Store := foldedOwnerRecipeStoreBits
abbrev FoldedMeasuredOwnerNames.Cup := optionBitEncoding foldedSubdivisionCupWordsBits
abbrev FoldedMeasuredOwnerNames.Catalogue := prodBitEncoding N_foldedMeasuredOwnerNames (listBitEncoding Cup)
abbrev FoldedMeasuredOwnerNames.Extended := foldedSubdivisionCoefficientIndexBits
abbrev B_foldedMeasuredOwnerNames := rationalBodyGraftInputEncoding

/-- Gather the live coefficient handles in the numbering of the old
graph used by the measured window. -/
def foldedCoefficientWindowPriorProgram :
    Program (FoldedSubdivisionCoefficientIndex × List ℕ) FoldedSubdivisionCoefficientIndex
      (prodBitEncoding Extended Sites_foldedMeasuredOwnerNames) Extended := by
  let enter := projectFirst Extended Sites_foldedMeasuredOwnerNames
  let compact := projectSecond Extended Sites_foldedMeasuredOwnerNames
  let prior := (projectFirst (prodBitEncoding Store Index) Catalogue).comp enter
  let store := (projectFirst Store Index).comp prior
  let live := (projectSecond Store Index).comp prior
  let cups := (projectSecond (prodBitEncoding Store Index) Catalogue).comp enter
  let read := (selectFramedListGetD O none).comp (swapProduct Index N_foldedMeasuredOwnerNames)
  let gathered := (retainedWordRow read).comp (live.fanout compact)
  exact (store.fanout gathered).fanout cups

/-- Retire the original owners of the measured rooted body. An
auxiliary cup site has no stable original owner to retire. -/
def foldedRetiredOwnerNamesProgram :
    Program (RationalBodyGraftInput × List ℕ) (List ℕ)
      (prodBitEncoding B_foldedMeasuredOwnerNames Sites_foldedMeasuredOwnerNames) Sites_foldedMeasuredOwnerNames := by
  let owners := measuredOwnerSitesProgram.comp (projectFirst B_foldedMeasuredOwnerNames Sites_foldedMeasuredOwnerNames)
  let numbered := projectSecond B_foldedMeasuredOwnerNames Sites_foldedMeasuredOwnerNames
  let read := (selectOptionalFramedList N_foldedMeasuredOwnerNames).comp (swapProduct Sites_foldedMeasuredOwnerNames N_foldedMeasuredOwnerNames)
  let inspected := (retainedWordRow read).comp (numbered.fanout owners)
  exact (compactOptionFramedList N_foldedMeasuredOwnerNames 0).comp inspected

/-- The stable names of the currently numbered original sites. -/
def numberedLiveOwnerNames {V : Type} {n : ℕ} (site : V ≃ Fin n) (stable : V → ℕ) : List ℕ :=
  List.ofFn (fun i => stable (site.symm i))

/-- There is one live owner name per site. -/
@[simp]
theorem numberedLiveOwnerNames_length {V : Type} {n : ℕ} (site : V ≃ Fin n) (stable : V → ℕ) :
    (numberedLiveOwnerNames site stable).length = n := List.length_ofFn

end SymPlGH.Record
