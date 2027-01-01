module

public import SymPlGH.Problem.Numbered.NumberedBodyOwnerSites
public import SymPlGH.Problem.GatheredCurrentSlotProgram
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListCons
public import SymPlGH.Complexity.Structured.OptionMapWithRetained
public import PlanarHom.LocalListRecode

/-!
# Read the occupied vacuum sources of the original folded body

The measured root and grafts order the old owner sites. Each owner
contributes its surviving right and left vacua at their original
addresses, with the fixed bank key after their physical transport.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn PlanarityLRRealization

/-- Each slot stores its original source address and its current bank
number at the exposed old-only cut. -/
abbrev FoldedOwnerVacuumRow := Option (ℕ × ℕ) × Option (ℕ × ℕ)

/-- The owner site, original occupied source and current bank key. -/
abbrev FoldedVacuumSource := ℕ × (ℕ × CurrentBanks.PrintedSlot)

abbrev N_foldedInteriorVacuumRoster := natBitEncoding
abbrev FoldedInteriorVacuumRoster.Pair := prodBitEncoding N_foldedInteriorVacuumRoster N_foldedInteriorVacuumRoster
open FoldedInteriorVacuumRoster
abbrev FoldedInteriorVacuumRoster.Maybe := optionBitEncoding Pair
abbrev Row_foldedInteriorVacuumRoster := prodBitEncoding Maybe Maybe
abbrev FoldedInteriorVacuumRoster.Directory := listBitEncoding Row_foldedInteriorVacuumRoster
abbrev FoldedInteriorVacuumRoster.Source := prodBitEncoding N_foldedInteriorVacuumRoster CurrentBanks.printedSlotBits
abbrev FoldedInteriorVacuumRoster.Named := prodBitEncoding N_foldedInteriorVacuumRoster Source
private abbrev Names := listBitEncoding N_foldedInteriorVacuumRoster
abbrev FoldedInteriorVacuumRoster.Input := prodBitEncoding (prodBitEncoding numberedBodyGraftSitesBits N_foldedInteriorVacuumRoster) Directory

/-- The bit encoding of `FoldedOwnerVacuumRow`. -/
abbrev foldedOwnerVacuumRowBits : BitEncoding FoldedOwnerVacuumRow := Row_foldedInteriorVacuumRoster

/-- The bit encoding of `FoldedVacuumSource`. -/
abbrev foldedVacuumSourceBits : BitEncoding FoldedVacuumSource := Named

/-- The input of the vacuum roster. -/
abbrev FoldedInteriorVacuumInput := (NumberedBodyGraftSitesInput × ℕ) × List FoldedOwnerVacuumRow

/-- The bit encoding of `FoldedInteriorVacuumInput`. -/
abbrev foldedInteriorVacuumInputBits : BitEncoding FoldedInteriorVacuumInput := Input

def occupiedPortProgram (side : Bool) :
    Program (Option (ℕ × ℕ)) (List (ℕ × CurrentBanks.PrintedSlot)) Maybe (listBitEncoding Source) := by
  let key := (constant Pair boolBitEncoding side).fanout
    (optionSome N_foldedInteriorVacuumRoster |>.comp (projectSecond N_foldedInteriorVacuumRoster N_foldedInteriorVacuumRoster))
  let single := (singletonFramedList Source).comp ((projectFirst N_foldedInteriorVacuumRoster N_foldedInteriorVacuumRoster).fanout key)
  exact (optionGetD (listBitEncoding Source) []).comp (mapOptionProgram single (0,0))

def rowSourcesProgram :
    Program (List FoldedOwnerVacuumRow × ℕ) (List FoldedVacuumSource)
      (prodBitEncoding Directory N_foldedInteriorVacuumRoster) (listBitEncoding Named) := by
  let site := projectSecond Directory N_foldedInteriorVacuumRoster
  let directory := projectFirst Directory N_foldedInteriorVacuumRoster
  let row := (selectFramedListGetD Row_foldedInteriorVacuumRoster (none,none)).comp (site.fanout directory)
  let right := (occupiedPortProgram true).comp ((projectFirst Maybe Maybe).comp row)
  let left := (occupiedPortProgram false).comp ((projectSecond Maybe Maybe).comp row)
  let paired := (appendFramedList Source).comp (right.fanout left)
  exact (retainedWordRow (Program.identity Named)).comp (site.fanout paired)

/-- Use the actual measured edit list to find the old owners and
print the occupied sources in that order. -/
def foldedInteriorVacuumRosterProgram :
    Program FoldedInteriorVacuumInput (List FoldedVacuumSource)
      foldedInteriorVacuumInputBits (listBitEncoding foldedVacuumSourceBits) := by
  let request := projectFirst (prodBitEncoding numberedBodyGraftSitesBits N_foldedInteriorVacuumRoster) Directory
  let grafts := (PlanarHom.LocalListRecode.localProgram PlanarHom.Complexity.BitEncoding.nat).comp
    numberedBodyGraftSitesProgram
  let root := (projectSecond numberedBodyGraftSitesBits N_foldedInteriorVacuumRoster).comp request
  let history := grafts.comp ((projectFirst numberedBodyGraftSitesBits N_foldedInteriorVacuumRoster).comp request)
  let owners := (consFramedList N_foldedInteriorVacuumRoster).comp (root.fanout history)
  let labels := (retainedWordRow rowSourcesProgram).comp
    ((projectSecond (prodBitEncoding numberedBodyGraftSitesBits N_foldedInteriorVacuumRoster) Directory).fanout owners)
  exact (flattenFramedList Named).comp labels

/-- The ordered label list used to normalize the old body,
with the original source addresses retained in its accompanying roster. -/
abbrev OccupiedOwnerVacua (Right Left : Type) := Option (ℕ × Right) × Option (ℕ × Left)

/-- The row of occupied owner vacua. -/
def OccupiedOwnerVacua.row {Right Left : Type} {nr nl : ℕ}
    (right : Right ≃ Fin nr) (left : Left ≃ Fin nl) (vacua : OccupiedOwnerVacua Right Left) :
    FoldedOwnerVacuumRow :=
  (vacua.1.map (fun p => (p.1,(right p.2).val)),vacua.2.map (fun p => (p.1,(left p.2).val)))

/-- Each occupied slot keeps its attached source number. -/
def OccupiedOwnerVacua.slots {Right Left : Type} (vacua : OccupiedOwnerVacua Right Left) :
    List (ℕ × (Option Right ⊕ Option Left)) :=
  vacua.1.elim [] (fun p => [(p.1,.inl (some p.2))]) ++
    vacua.2.elim [] (fun p => [(p.1,.inr (some p.2))])

variable {V E : Type} {G : MultiGraph V E} [DecidableEq E]
  {D : PlaneDrawing G} {U : V → Set Plane} {W : E → Set Plane}
  {plate : ∀ v, ExactDrawingVertexDisk D v (U v)} {strip : ∀ e, ExactDrawingEdgeStrip plate e (W e)}
  {number : E ↪ ℕ} {rotation : RotationRows G} {T : SelectedSubgraph G}
  {word final : List (Dart E)} {edits : List BodyEdit}

end SymPlGH.Record
