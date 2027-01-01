module

public import SymPlGH.Problem.Checkerboard.CheckerboardMacroTrackContacts
public import SymPlGH.Problem.Checkerboard.CheckerboardMacroRotation
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.OptionBindWithRetained

/-!
# Refresh ranks in the original order of one affected track

A contact's rank locates it in the track traversal. Its stable site
and both directed sockets remain the same when that rank moves.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev CheckerboardMacroTrackRenumber.N := natBitEncoding
open CheckerboardMacroTrackRenumber
abbrev B_checkerboardMacroTrackRenumber := boolBitEncoding
abbrev CheckerboardMacroTrackRenumber.Names := listBitEncoding N
abbrev CheckerboardMacroTrackRenumber.Track := sumBitEncoding N N
abbrev CheckerboardMacroTrackRenumber.Choice := prodBitEncoding Track Names
abbrev CheckerboardMacroTrackRenumber.Role := checkerboardMacroSiteRoleBits
abbrev CheckerboardMacroTrackRenumber.Slot := checkerboardMacroTrackSlotBits
abbrev CheckerboardMacroTrackRenumber.Site := checkerboardMacroSiteBits
abbrev OptionalSite := optionBitEncoding Site
abbrev CheckerboardMacroTrackRenumber.Sites := listBitEncoding OptionalSite
abbrev CheckerboardMacroTrackRenumber.Ports := listBitEncoding checkerboardMacroPortBits
abbrev CheckerboardMacroTrackRenumber.Layout := checkerboardMacroPlacementBits
abbrev CheckerboardMacroTrackRenumber.Tail := prodBitEncoding (listBitEncoding (optionBitEncoding checkerboardMacroArcBits))
  (listBitEncoding checkerboardMacroAnchorBits)

/-- The same-track row is stamped at its position in the actual
new order. A contact omitted by the local edit loses its old track tag. -/
def checkerboardMacroRenumberTrackSite (track : ℕ ⊕ ℕ) (order : List ℕ)
    (i : ℕ) (site : CheckerboardMacroSite) : CheckerboardMacroSite :=
  match checkerboardMacroTrackSlot (some site) with
  | some (name,_) =>
    if name = track then
      ((if i ∈ order then some (.inr (.inr (track,order.idxOf i))) else none),site.2)
    else site
  | none => site

def readTrackProgram : Program CheckerboardMacroSite (Option (ℕ ⊕ ℕ)) Site (optionBitEncoding Track) := by
  let port := prodBitEncoding N B_checkerboardMacroTrackRenumber
  let vacant {α : Type} (encoding : BitEncoding α) := constant encoding (optionBitEncoding Track) none
  let named := (optionSome Track).comp (projectFirst Track N)
  let read := twoWaySumProgram (vacant N) (twoWaySumProgram (vacant port) named)
  let raw := (optionGetD Role (.inl 0)).comp (projectFirst (optionBitEncoding Role) Ports)
  exact read.comp raw

private theorem readTrackProgram_run (site : CheckerboardMacroSite) :
    readTrackProgram.run site = (checkerboardMacroTrackSlot (some site)).map Prod.fst := by
  rcases site with ⟨_ | (_ | (_ | _)),_⟩ <;> rfl

def renumberSiteProgram :
    Program (CheckerboardMacroSite × (ℕ × ((ℕ ⊕ ℕ) × List ℕ))) CheckerboardMacroSite
      (prodBitEncoding Site (prodBitEncoding N Choice)) Site := by
  let input := prodBitEncoding Site (prodBitEncoding N Choice)
  let site := projectFirst Site (prodBitEncoding N Choice)
  let job := projectSecond Site (prodBitEncoding N Choice)
  let index := (projectFirst N Choice).comp job
  let choice := (projectSecond N Choice).comp job
  let track := (projectFirst Track Names).comp choice
  let order := (projectSecond Track Names).comp choice
  let found := readTrackProgram.comp site
  let name := (optionGetD Track (.inl 0)).comp found
  let equalTrack := equal.comp (((firstIndexFramedList Track).comp
    (name.fanout ((singletonFramedList Track).comp track))).fanout (constant input N 0))
  let onThisTrack := andBoolProgram.comp (((optionIsSome Track).comp found).fanout equalTrack)
  let rank := (firstIndexFramedList N).comp (index.fanout order)
  let present := lessThan.comp (rank.fanout ((lengthFramedList N).comp order))
  let tag := (sumInr N (sumBitEncoding (prodBitEncoding N B_checkerboardMacroTrackRenumber) Slot)).comp
    ((sumInr (prodBitEncoding N B_checkerboardMacroTrackRenumber) Slot).comp (track.fanout rank))
  let role := optionBitEncoding Role
  let next := (selectByBool role).comp (present.fanout (((optionSome Role).comp tag).fanout (constant input role none)))
  let ports := (projectSecond role Ports).comp site
  exact (selectByBool Site).comp (onThisTrack.fanout ((next.fanout ports).fanout site))

private theorem renumberSiteProgram_run (site : CheckerboardMacroSite) (i : ℕ)
    (track : ℕ ⊕ ℕ) (order : List ℕ) :
    renumberSiteProgram.run (site,i,track,order) = checkerboardMacroRenumberTrackSite track order i site := by
  simp only [renumberSiteProgram,checkerboardMacroRenumberTrackSite,Program.comp_run,Program.fanout_run,projectFirst_run,
    projectSecond_run,readTrackProgram_run,optionIsSome_run,andBoolProgram_run,optionGetD_run,firstIndexFramedList_run,
    singletonFramedList_run,equal_run,constant_run,selectByBool_run,lessThan_run,lengthFramedList_run,
    List.idxOf_lt_length_iff,decide_eq_true_eq,optionSome_run,sumInr_run]
  rcases checkerboardMacroTrackSlot (some site) with _ | ⟨tag,position⟩
  · rfl
  · by_cases same : tag = track <;> simp [same]

def optionalRenumberProgram :
    Program (((ℕ ⊕ ℕ) × List ℕ) × (ℕ × Option CheckerboardMacroSite)) (Option CheckerboardMacroSite)
      (prodBitEncoding Choice (prodBitEncoding N OptionalSite)) OptionalSite := by
  let choice := projectFirst Choice (prodBitEncoding N OptionalSite)
  let row := projectSecond Choice (prodBitEncoding N OptionalSite)
  let index := (projectFirst N OptionalSite).comp row
  let site := (projectSecond N OptionalSite).comp row
  let client := (optionSome Site).comp renumberSiteProgram
  exact (bindOptionWithRetained client (none,[])).comp (site.fanout (index.fanout choice))

private theorem optionalRenumberProgram_run (track : ℕ ⊕ ℕ) (order : List ℕ) (i : ℕ)
    (site : Option CheckerboardMacroSite) :
    optionalRenumberProgram.run ((track,order),i,site) = site.map (checkerboardMacroRenumberTrackSite track order i) := by
  cases site <;> simp [optionalRenumberProgram,renumberSiteProgram_run]

/-- Refresh only the affected track roles. This operation changes
no named socket, live owner key, arc or ambient anchor. -/
def checkerboardMacroTrackRenumberProgram :
    Program (CheckerboardMacroPlacement × ((ℕ ⊕ ℕ) × List ℕ)) CheckerboardMacroPlacement
      (prodBitEncoding Layout Choice) Layout := by
  let old := projectFirst Layout Choice
  let choice := projectSecond Layout Choice
  let sites := (projectFirst Sites Tail).comp old
  let rows := (indexedRetainedWordRow optionalRenumberProgram).comp (choice.fanout sites)
  exact rows.fanout ((projectSecond Sites Tail).comp old)

/-- Renumbering a track applies `checkerboardMacroRenumberTrackSite track order i` to every site of
    row `i` of the layout and keeps the second component. -/
theorem checkerboardMacroTrackRenumberProgram_run (old : CheckerboardMacroPlacement)
    (track : ℕ ⊕ ℕ) (order : List ℕ) :
    checkerboardMacroTrackRenumberProgram.run (old,track,order) =
      (old.1.mapIdx (fun i row => row.map (checkerboardMacroRenumberTrackSite track order i)),old.2) := by
  simp only [checkerboardMacroTrackRenumberProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    indexedRetainedWordRow_run,optionalRenumberProgram_run]

end SymPlGH.Record
