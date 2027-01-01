module

public import SymPlGH.Problem.Folded.FoldedRationalBodyInput
public import SymPlGH.Complexity.Structured.FramedOptionCompact
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Complexity.Structured.FramedListCons
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import PlanarHom.LocalListRecode

/-!
# Read the old coefficient handles of the measured folded body

The root and the actual numbered grafts set the order of the old
inputs. An unregistered site prevents the recipe from being issued.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_foldedIndexedCoefficientOwners := natBitEncoding
abbrev L_foldedIndexedCoefficientOwners := listBitEncoding N_foldedIndexedCoefficientOwners
abbrev FoldedIndexedCoefficientOwners.O := optionBitEncoding N_foldedIndexedCoefficientOwners
open FoldedIndexedCoefficientOwners
abbrev FoldedIndexedCoefficientOwners.I := listBitEncoding O
abbrev B_foldedIndexedCoefficientOwners := rationalBodyGraftInputEncoding
abbrev Marked_foldedIndexedCoefficientOwners := markedBodyGraftInputEncoding

abbrev FoldedIndexedCoefficientOwners.Request := prodBitEncoding numberedBodyGraftSitesBits N_foldedIndexedCoefficientOwners

def numberedOwnerSitesProgram : Program (NumberedBodyGraftSitesInput × ℕ) (List ℕ) Request L_foldedIndexedCoefficientOwners :=
  let root := projectSecond numberedBodyGraftSitesBits N_foldedIndexedCoefficientOwners
  let children := ((PlanarHom.LocalListRecode.localProgram PlanarHom.Complexity.BitEncoding.nat).comp
    numberedBodyGraftSitesProgram).comp (projectFirst numberedBodyGraftSitesBits N_foldedIndexedCoefficientOwners)
  (consFramedList N_foldedIndexedCoefficientOwners).comp (root.fanout children)

/-- Recover the original site list from the marked body and the
same ordered grafts used to write the component. -/
def markedOwnerSitesProgram : Program MarkedBodyGraftInput (List ℕ) Marked_foldedIndexedCoefficientOwners L_foldedIndexedCoefficientOwners := by
  let rotations := PlanarHom.Complexity.BitEncoding.nat.list.list.toFinEncoding
  let address := prodBitEncoding N_foldedIndexedCoefficientOwners N_foldedIndexedCoefficientOwners
  let context := (projectSecond markedBodyIncidenceCode.toFinEncoding (prodBitEncoding rotations address))
  let root := (projectFirst N_foldedIndexedCoefficientOwners N_foldedIndexedCoefficientOwners).comp ((projectSecond rotations address).comp context)
  exact numberedOwnerSitesProgram.comp (foldedMarkedBodyDataProgram.fanout root)

/-- The polynomial-time program sending `body` to `body.2.2.1 :: numberedBodyGraftSitesProgram.run
    (foldedRationalBodyDataProgram.run body)`. -/
def measuredOwnerSitesProgram : Program RationalBodyGraftInput (List ℕ) B_foldedIndexedCoefficientOwners L_foldedIndexedCoefficientOwners :=
  markedOwnerSitesProgram.comp markRationalBodyGraftInputProgram

def coefficientHandleAt :
    Program (List (Option ℕ) × ℕ) (Option ℕ) (prodBitEncoding I N_foldedIndexedCoefficientOwners) O :=
  (selectFramedListGetD O none).comp (swapProduct I N_foldedIndexedCoefficientOwners)

private theorem coefficientHandleAt_run (index : List (Option ℕ)) (site : ℕ) :
    coefficientHandleAt.run (index,site) = index[site]?.getD none := rfl

def indexedCoefficientOwnersProgram {Body : Type} {bits : BitEncoding Body}
    (sites : Program Body (List ℕ) bits L_foldedIndexedCoefficientOwners) :
    Program (Body × List (Option ℕ)) (Option (List ℕ))
      (prodBitEncoding bits I) (optionBitEncoding L_foldedIndexedCoefficientOwners) := by
  let input := prodBitEncoding bits I
  let sub := sites.comp (projectFirst bits I)
  let index := projectSecond bits I
  let selected := (retainedWordRow coefficientHandleAt).comp (index.fanout sub)
  let occupied := (allBoolFramedListProgram.comp (mapFramedList (optionIsSome N_foldedIndexedCoefficientOwners))).comp selected
  let handles := (compactOptionFramedList N_foldedIndexedCoefficientOwners 0).comp selected
  let issued := (optionSome L_foldedIndexedCoefficientOwners).comp handles
  exact (selectByBool (optionBitEncoding L_foldedIndexedCoefficientOwners)).comp
    (occupied.fanout (issued.fanout (constant input (optionBitEncoding L_foldedIndexedCoefficientOwners) none)))

private theorem indexedCoefficientOwnersProgram_run {Body : Type} {bits : BitEncoding Body}
    (sites : Program Body (List ℕ) bits L_foldedIndexedCoefficientOwners) (body : Body) (index : List (Option ℕ)) :
    let handles := (sites.run body).map (fun i => index[i]?.getD none)
    (indexedCoefficientOwnersProgram sites).run (body,index) =
      if allBoolFramedListProgram.run (handles.map Option.isSome) then some (handles.filterMap id) else none := by
  intro handles
  have tag : (optionIsSome N_foldedIndexedCoefficientOwners).run = @Option.isSome ℕ := funext (optionIsSome_run N_foldedIndexedCoefficientOwners)
  simp only [indexedCoefficientOwnersProgram,Program.comp_run,Program.fanout_run,projectFirst_run,
    projectSecond_run,retainedWordRow_run,coefficientHandleAt_run,mapFramedList_run,
    compactOptionFramedList_run,optionSome_run,constant_run,selectByBool_run,tag,handles]

/-- Resolve every coefficient handle in the ordered marked-body graft. -/
def foldedMarkedIndexedCoefficientOwnersProgram :
    Program (MarkedBodyGraftInput × List (Option ℕ)) (Option (List ℕ))
      (prodBitEncoding Marked_foldedIndexedCoefficientOwners I) (optionBitEncoding L_foldedIndexedCoefficientOwners) :=
  indexedCoefficientOwnersProgram markedOwnerSitesProgram

/-- Resolve the same ordered handles from the classified rational body. -/
def foldedIndexedCoefficientOwnersProgram :
    Program (RationalBodyGraftInput × List (Option ℕ)) (Option (List ℕ))
      (prodBitEncoding B_foldedIndexedCoefficientOwners I) (optionBitEncoding L_foldedIndexedCoefficientOwners) :=
  indexedCoefficientOwnersProgram measuredOwnerSitesProgram

/-- The indexed coefficient owners are the index handles at the measured owner sites when all of
    them are present, and `none` otherwise. -/
theorem foldedIndexedCoefficientOwnersProgram_run (body : RationalBodyGraftInput) (index : List (Option ℕ)) :
    let sites := measuredOwnerSitesProgram.run body
    let handles := sites.map (fun i => index[i]?.getD none)
    foldedIndexedCoefficientOwnersProgram.run (body,index) =
      if allBoolFramedListProgram.run (handles.map Option.isSome) then some (handles.filterMap id) else none :=
  indexedCoefficientOwnersProgram_run measuredOwnerSitesProgram body index

/-- On the marked form of a rational body graft input, the marked coefficient owners program agrees
    with the unmarked coefficient owners program on the input. -/
theorem foldedMarkedIndexedCoefficientOwnersProgram_atRational (body : RationalBodyGraftInput)
    (index : List (Option ℕ)) :
    foldedMarkedIndexedCoefficientOwnersProgram.run (markRationalBodyGraftInputProgram.run body,index) =
      foldedIndexedCoefficientOwnersProgram.run (body,index) := by
  rw [foldedMarkedIndexedCoefficientOwnersProgram,indexedCoefficientOwnersProgram_run,
    foldedIndexedCoefficientOwnersProgram_run]
  rfl

end SymPlGH.Record
