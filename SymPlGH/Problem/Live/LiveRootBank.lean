module

public import SymPlGH.Problem.Numbered.NumberedRootShoreLayout
public import SymPlGH.Problem.Numbered.NumberedRootRosterDistinct
public import SymPlGH.Problem.Numbered.NumberedLiveRootDecoders

/-!
# Read a live bank of decorated roots

The physical contours and their directory are read at the same
cut. Archived folded sectors may have removed earlier slots.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold SymPlGH.TwoSorted

/-- Every current flag has its original name and the true slots
are distinct and bound to the current fringe directory. -/
structure LiveRootBankRead {source : MapCode} {well : source.WellFormed} {step : FieldedCheckerboardStep}
    (C : FieldedCheckerboardCutRead source well step) (roots : RootRoster) (dir : RootFringeDirectory) : Prop where
  contours : LiveRootContoursRead (C.current.rotationPermutation C.plane.1) (Fin.val ∘ C.origin) roots
  aligned : dir.2.length = dir.1.length
  shore : RootRosterReadsShore dir.2 roots
  names : DecoratedRootNamesFit source.dartCount dir.1.length roots
  distinct : roots.flatten.Nodup

attribute [local irreducible] rootWordContainingPortProgram

/-- Read each exact COPY operand on the same live contour as its
named original flag. -/
theorem LiveRootBankRead.copyWord
    {source : MapCode} {well : source.WellFormed} {step : FieldedCheckerboardStep}
    {C : FieldedCheckerboardCutRead source well step} {roots : RootRoster} {dir : RootFringeDirectory}
    (bank : LiveRootBankRead C roots dir) (d : Fin C.current.dartCount)
    (site : CheckerboardSocketPair) (contact : site.1 = (C.origin d).val) :
    let flag : DecoratedRootSlot := (false,site.1)
    let selected := (rootWordContainingPortProgram physicalRootPortBits).run (flag,roots)
    ∀ id ∈ copiedRootDecoderNames selected site, ∃ word, dir.read id = some (openedLeafShore site.1,word) := by
  intro flag selected id inCopy
  obtain ⟨before,after,unique,_,_⟩ := bank.contours d
  change roots.filter (fun row => decide ((false,(C.origin d).val) ∈ row)) =
    [before ++ (false,(C.origin d).val) :: after] at unique
  rw [← contact] at unique
  obtain ⟨member,atFlag,only⟩ := root_contour_selected unique
  have read : selected = before ++ flag :: after :=
    rootWordContainingPortProgram_at physicalRootPortBits flag member atFlag only
  exact bank.shore.copyWord bank.aligned.symm (read.symm ▸ member) site (read.symm ▸ atFlag) inCopy

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)

abbrev Input_liveRootBank := FieldedNonzeroConnectedInput D.residuePalette
abbrev LiveRootBank.source (x : Input_liveRootBank D) := publicBlockFaceMap x.val.val.val.val.graph
open LiveRootBank
private abbrev trace (x : Input_liveRootBank D) := (fieldedEvenCheckerboardTraceProgram D.residuePalette).run x.val.val

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

end SymPlGH.Record
