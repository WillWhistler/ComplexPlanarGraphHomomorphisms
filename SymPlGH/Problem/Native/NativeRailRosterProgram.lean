module

public import SymPlGH.Problem.Native.NativeRailTemplateProgram
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion

/-!
# Allocate native coupon vertices in roster order

Every template supplies its original marked graph and its shared
sockets. The private counts are bounded by that template's unary
shore sizes. The allocated ranges begin after the shared vertices
and advance by the literal private counts at each occurrence.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeRailPiece

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_nativeRailRosterProgram := natBitEncoding
abbrev U_nativeRailRosterProgram := unaryNatBitEncoding
abbrev NativeRailRosterProgram.Pair := prodBitEncoding N_nativeRailRosterProgram N_nativeRailRosterProgram
open NativeRailRosterProgram
abbrev NativeRailRosterProgram.Counts := prodBitEncoding U_nativeRailRosterProgram U_nativeRailRosterProgram
abbrev NativeRailRosterProgram.Sockets := listBitEncoding templateSocketBits
abbrev NativeRailRosterProgram.Positions := listBitEncoding N_nativeRailRosterProgram
abbrev NativeRailRosterProgram.SocketRows := prodBitEncoding Sockets (prodBitEncoding Positions Sockets)
abbrev CountsRows := listBitEncoding Counts
private abbrev Units := listBitEncoding unitBitEncoding

variable {l r : ℕ} (P : Presentation l r)

/-- A literal marked template, its physical ports and their
logical shared addresses, before assigning private addresses. -/
abbrev TemplateOccurrence :=
  FieldedInput P × (List TemplateSocket × (List ℕ × List TemplateSocket))

/-- The bit encoding of `TemplateOccurrence P`. -/
abbrev templateOccurrenceBits : BitEncoding (TemplateOccurrence P) :=
  prodBitEncoding (fieldedInputBits P) SocketRows

/-- The bit encoding of template rosters. -/
abbrev templateRosterBits := prodBitEncoding Counts (listBitEncoding (templateOccurrenceBits P))

namespace TemplateOccurrence

variable {P}

/-- The address request of a template occurrence. -/
def request (entry : TemplateOccurrence P) (starts : ℕ × ℕ) : TemplateAddresses :=
  (entry.2,starts)

/-- The number of shared vertices of an occurrence on a shore. -/
def capacity (entry : TemplateOccurrence P) (right : Bool) : ℕ :=
  if right then entry.1.graph.val.rightVertices else entry.1.graph.val.leftVertices

/-- The number of private vertices of an occurrence on a shore. -/
def privateCount (entry : TemplateOccurrence P) (right : Bool) : ℕ :=
  ((entry.request (0,0)).privateVertices right (entry.capacity right)).length

/-- The private count of an entry is at most its capacity. -/
theorem privateCount_le (entry : TemplateOccurrence P) (right : Bool) :
    entry.privateCount right ≤ entry.capacity right := by
  simpa only [privateCount,TemplateAddresses.privateVertices,List.length_range] using
    List.length_filter_le
      (fun v => !decide ((entry.request (0,0)).1.1.idxOf (right,v) < (entry.request (0,0)).1.1.length))
      (List.range (entry.capacity right))

/-- The number of private vertices of a template occurrence's request equals its private count on
    that side. -/
theorem privateVertices_request (entry : TemplateOccurrence P) (starts : ℕ × ℕ) (right : Bool) :
    ((entry.request starts).privateVertices right (entry.capacity right)).length =
      entry.privateCount right := rfl

end TemplateOccurrence

/-- Start of the private block following the first `i` coupons. -/
def rosterPrivateStart (shore : Bool) (shared : ℕ) (entries : List (TemplateOccurrence P)) (i : ℕ) : ℕ :=
  shared + ((entries.take i).map (fun entry => entry.privateCount shore)).sum

/-- The two starts used at this literal position in the roster. -/
def rosterStarts (shared : ℕ × ℕ) (entries : List (TemplateOccurrence P)) (i : ℕ) : ℕ × ℕ :=
  (rosterPrivateStart P false shared.1 entries i,rosterPrivateStart P true shared.2 entries i)

/-- The layout records every occurrence of the supplied templates. -/
def templateRosterLayout (shared : ℕ × ℕ) (entries : List (TemplateOccurrence P)) : NativeRailPlacement :=
  (rosterStarts P shared entries entries.length,
    entries.mapIdx fun i entry =>
      ((templateSerializer P).run (entry.1,entry.request (rosterStarts P shared entries i))).2)

def localCountsProgram : Program (TemplateOccurrence P) (ℕ × ℕ) (templateOccurrenceBits P) Counts :=
  let input := templateOccurrenceBits P
  let source := projectFirst (fieldedInputBits P) SocketRows
  let request := (projectSecond (fieldedInputBits P) SocketRows).fanout (constant input Pair (0,0))
  let serialized := (templateSerializer P).comp (source.fanout request)
  let measured := (projectFirst Pair nativeRailPieceBits).comp serialized
  let graph := PlaneInput.publicToNumericProgram.comp ((fieldedGraphProgram P).comp source)
  let left := boundedBinaryToUnary.comp
    (((projectFirst N_nativeRailRosterProgram N_nativeRailRosterProgram).comp measured).fanout (GraphCode.leftCountProgram.comp graph))
  let right := boundedBinaryToUnary.comp
    (((projectSecond N_nativeRailRosterProgram N_nativeRailRosterProgram).comp measured).fanout (GraphCode.rightCountProgram.comp graph))
  left.fanout right

private theorem localCountsProgram_run (entry : TemplateOccurrence P) :
    (localCountsProgram P).run entry = (entry.privateCount false,entry.privateCount true) := by
  rcases entry with ⟨source,word⟩
  simp only [localCountsProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    constant_run,templateSerializer_run,GraphCode.leftCountProgram_run,GraphCode.rightCountProgram_run]
  let entry : TemplateOccurrence P := (source,word)
  change (boundedBinaryToUnary.run (entry.privateCount false,entry.capacity false),
    boundedBinaryToUnary.run (entry.privateCount true,entry.capacity true)) = _
  rw [boundedBinaryToUnary_run_of_le _ _ (entry.privateCount_le false),
    boundedBinaryToUnary_run_of_le _ _ (entry.privateCount_le true)]

def NativeRailRosterProgram.sumUnary : Program (List ℕ) ℕ (listBitEncoding U_nativeRailRosterProgram) U_nativeRailRosterProgram :=
  (framedListLengthUnary unitBitEncoding).comp
    ((flattenFramedList unitBitEncoding).comp (mapFramedList unaryMarkers))

private theorem sumUnary_run (values : List ℕ) : sumUnary.run values = values.sum := by
  simp [sumUnary,unaryMarkers,List.length_flatten,List.map_map,Function.comp_def]

def totalCountsProgram : Program (List (ℕ × ℕ)) (ℕ × ℕ) CountsRows Counts :=
  (sumUnary.comp (mapFramedList (projectFirst U_nativeRailRosterProgram U_nativeRailRosterProgram))).fanout
    (sumUnary.comp (mapFramedList (projectSecond U_nativeRailRosterProgram U_nativeRailRosterProgram)))

private theorem totalCountsProgram_run (counts : List (ℕ × ℕ)) :
    totalCountsProgram.run counts = ((counts.map Prod.fst).sum,(counts.map Prod.snd).sum) := by
  simp only [totalCountsProgram,Program.fanout_run,Program.comp_run,sumUnary_run,mapFramedList_run]
  rfl

def finalHeader : Program ((ℕ × ℕ) × List (ℕ × ℕ)) (ℕ × ℕ)
    (prodBitEncoding Counts CountsRows) Counts :=
  let declared := projectFirst Counts CountsRows
  let additions := totalCountsProgram.comp (projectSecond Counts CountsRows)
  let left := projectFirst U_nativeRailRosterProgram U_nativeRailRosterProgram
  let right := projectSecond U_nativeRailRosterProgram U_nativeRailRosterProgram
  (addUnary.comp ((left.comp declared).fanout (left.comp additions))).fanout
    (addUnary.comp ((right.comp declared).fanout (right.comp additions)))

private theorem finalHeader_run (shared : ℕ × ℕ) (counts : List (ℕ × ℕ)) :
    finalHeader.run (shared,counts) =
      (shared.1+(counts.map Prod.fst).sum,shared.2+(counts.map Prod.snd).sum) := by
  simp only [finalHeader,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    totalCountsProgram_run,addUnary_run]

abbrev NativeRailRosterProgram.Context := prodBitEncoding Counts CountsRows

def writeTemplateAtIndex :
    Program (((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × TemplateOccurrence P)) NativeRailPiece
      (prodBitEncoding Context (prodBitEncoding N_nativeRailRosterProgram (templateOccurrenceBits P))) nativeRailPieceBits :=
  let indexBits := prodBitEncoding N_nativeRailRosterProgram (templateOccurrenceBits P)
  let context := projectFirst Context indexBits
  let indexed := projectSecond Context indexBits
  let index := (projectFirst N_nativeRailRosterProgram (templateOccurrenceBits P)).comp indexed
  let entry := (projectSecond N_nativeRailRosterProgram (templateOccurrenceBits P)).comp indexed
  let before := (takeFramedList Counts).comp (index.fanout ((projectSecond Counts CountsRows).comp context))
  let starts := finalHeader.comp (((projectFirst Counts CountsRows).comp context).fanout before)
  let binary := unaryToBinary.parallel unaryToBinary
  let request := ((projectSecond (fieldedInputBits P) SocketRows).comp entry).fanout (binary.comp starts)
  let source := (projectFirst (fieldedInputBits P) SocketRows).comp entry
  (projectSecond Pair nativeRailPieceBits).comp ((templateSerializer P).comp (source.fanout request))

private theorem writeTemplateAtIndex_run (shared : ℕ × ℕ) (counts : List (ℕ × ℕ))
    (i : ℕ) (entry : TemplateOccurrence P) :
    (writeTemplateAtIndex P).run ((shared,counts),(i,entry)) =
      ((templateSerializer P).run (entry.1,entry.request (finalHeader.run (shared,counts.take i)))).2 := by
  simp only [writeTemplateAtIndex,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    takeFramedList_run]
  have binary (value : ℕ × ℕ) : (unaryToBinary.parallel unaryToBinary).run value = value := by
    rcases value with ⟨left,right⟩
    simp only [Program.parallel_run,unaryToBinary_run]
  rw [binary]
  rfl

/-- Allocate a whole supplied roster in polynomial time, starting
at the two shared shore counts. No separate private count is trusted. -/
def templateRosterProgram :
    Program ((ℕ × ℕ) × List (TemplateOccurrence P)) NativeRailPlacement (templateRosterBits P) nativeRailPlacementBits :=
  let rows := listBitEncoding (templateOccurrenceBits P)
  let source := projectSecond Counts rows
  let context := (projectFirst Counts rows).fanout ((mapFramedList (localCountsProgram P)).comp source)
  (finalHeader.comp context).fanout ((indexedRetainedWordRow (writeTemplateAtIndex P)).comp (context.fanout source))

private theorem header_isPrefix (shared : ℕ × ℕ) (entries : List (TemplateOccurrence P)) (i : ℕ) :
    finalHeader.run (shared,
      (entries.map (fun entry => (entry.privateCount false,entry.privateCount true))).take i) =
        rosterStarts P shared entries i := by
  rw [finalHeader_run,← List.map_take,List.map_map,List.map_map]
  rfl

attribute [local irreducible] localCountsProgram writeTemplateAtIndex finalHeader templateSerializer

/-- The roster program allocates the native coupons. -/
theorem templateRosterProgram_run (shared : ℕ × ℕ) (entries : List (TemplateOccurrence P)) :
    (templateRosterProgram P).run (shared,entries) = templateRosterLayout P shared entries := by
  let counts := entries.map (fun entry => (entry.privateCount false,entry.privateCount true))
  have measured : entries.map (localCountsProgram P).run = counts := by
    exact List.map_congr_left (fun entry _ => localCountsProgram_run P entry)
  have output : (templateRosterProgram P).run (shared,entries) =
      (finalHeader.run (shared,entries.map (localCountsProgram P).run),
        entries.mapIdx fun i entry => (writeTemplateAtIndex P).run ((shared,entries.map (localCountsProgram P).run),(i,entry))) := by
    simp only [templateRosterProgram,Program.comp_run,Program.fanout_run,indexedRetainedWordRow_run,
      projectFirst_run,projectSecond_run,mapFramedList_run]
  rw [output,measured]
  apply Prod.ext
  · change finalHeader.run (shared,counts) = rosterStarts P shared entries entries.length
    have full : counts.take entries.length = counts := by simp [counts,← List.map_take]
    exact (congrArg (fun row => finalHeader.run (shared,row)) full).symm.trans
      (header_isPrefix P shared entries entries.length)
  · change entries.mapIdx _ = entries.mapIdx _
    apply congrArg (fun write => entries.mapIdx write)
    funext i entry
    rw [writeTemplateAtIndex_run]
    exact congrArg (fun starts => ((templateSerializer P).run (entry.1,entry.request starts)).2)
      (header_isPrefix P shared entries i)

end SymPlGH.TwoSorted.NativeRailPiece
