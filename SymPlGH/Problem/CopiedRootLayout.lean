module

public import SymPlGH.Problem.Live.LiveHostSlotDirectory
public import SymPlGH.Complexity.Structured.FramedListFilter

/-!
# Read the original COPY ports around a removed root

The marked corner chooses the start of the root contour. Each
decoder address reads its original shore, word and ordered strips.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_copiedRootLayout := natBitEncoding
abbrev B_copiedRootLayout := boolBitEncoding
abbrev CopiedRootLayout.Names := listBitEncoding N_copiedRootLayout
open CopiedRootLayout
abbrev CopiedRootLayout.Strips := prodBitEncoding Names (listBitEncoding Names)
abbrev CopiedRootLayout.Stored := prodBitEncoding rootFringeDirectoryBits Strips
abbrev CopiedRootLayout.Root := listBitEncoding physicalRootPortBits
abbrev CopiedRootLayout.Socket := checkerboardSocketPairBits
abbrev CopiedRootLayout.Cut := prodBitEncoding Root Socket
abbrev Input_copiedRootLayout := prodBitEncoding Stored (prodBitEncoding Cut Names)
abbrev CopiedRootLayout.Port := prodBitEncoding archivedHostFringeBits Names
abbrev Output_copiedRootLayout := archivedHostLocalSlotBits

def copiedRootPortLayoutProgram :
    Program ((RootFringeDirectory × (List ℕ × List (List ℕ))) × ℕ) ArchivedHostLocalPort
      (prodBitEncoding Stored N_copiedRootLayout) Port := by
  let context := projectFirst Stored N_copiedRootLayout
  let id := projectSecond Stored N_copiedRootLayout
  let roots := (projectFirst rootFringeDirectoryBits Strips).comp context
  let read := rootFringeOccurrenceProgram.comp (id.fanout roots)
  let value := (optionGetD (prodBitEncoding B_copiedRootLayout N_copiedRootLayout) (false,0)).comp read
  let strips := (firstValueForKey N_copiedRootLayout Names []).comp (id.fanout
    ((projectSecond rootFringeDirectoryBits Strips).comp context))
  exact (id.fanout value).fanout strips

private theorem copiedRootPortLayoutProgram_run (storage : RootFringeDirectory) (strips : List ℕ × List (List ℕ))
    (id : ℕ) :
    copiedRootPortLayoutProgram.run ((storage,strips),id) =
      ((id,(storage.read id).getD (false,0)),strips.2[strips.1.idxOf id]?.getD []) := by
  rcases strips with ⟨names,paths⟩
  simp only [copiedRootPortLayoutProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    optionGetD_run,rootFringeOccurrenceProgram_run,firstValueForKey_run]

/-- The program reading the COPY ports around a removed root. -/
def copiedRootLayoutProgram :
    Program ((RootFringeDirectory × (List ℕ × List (List ℕ))) ×
      ((List DecoratedRootSlot × CheckerboardSocketPair) × List ℕ)) ArchivedHostLocalSlot Input_copiedRootLayout Output_copiedRootLayout := by
  let contour := projectSecond Stored (prodBitEncoding Cut Names)
  let cut := (projectFirst Cut Names).comp contour
  let root := (projectFirst Root Socket).comp cut
  let number := projectFirst N_copiedRootLayout (prodBitEncoding physicalRootPortBits physicalRootPortBits)
  let anchor := ((constant Socket B_copiedRootLayout false).fanout number).comp ((projectSecond Root Socket).comp cut)
  let opened := (degreeTwoPhysicalVisitsProgram physicalRootPortBits).comp (root.fanout anchor)
  let decoders := (filterFramedList (projectFirst B_copiedRootLayout N_copiedRootLayout)).comp opened
  let addresses := (mapFramedList (projectSecond B_copiedRootLayout N_copiedRootLayout)).comp decoders
  let entries := (retainedWordRow copiedRootPortLayoutProgram).comp
    ((projectFirst Stored (prodBitEncoding Cut Names)).fanout addresses)
  let outer := (projectSecond Cut Names).comp contour
  exact (sumInl (prodBitEncoding (listBitEncoding Port) Names)
    (prodBitEncoding (sumBitEncoding archivedHostFringeBits N_copiedRootLayout) Names)).comp (entries.fanout outer)

/-- The root layout program reads the COPY ports around a root. -/
theorem copiedRootLayoutProgram_reads (storage : HostOccurrenceStorage) (root : List DecoratedRootSlot)
    (site : CheckerboardSocketPair) (ports : List (SavedRootCopyPort storage)) (outer : List ℕ)
    (order : ports.map (fun p => p.fringe.1) =
      (((degreeTwoPhysicalVisitsProgram physicalRootPortBits).run (root,(false,site.1))).filter Prod.fst).map Prod.snd)
    (directory : List ℕ × List (List ℕ))
    (strips : ∀ p ∈ ports, directory.2[directory.1.idxOf p.fringe.1]?.getD [] = p.strips) :
    copiedRootLayoutProgram.run ((storage.1,directory),(root,site),outer) =
      .inl (ports.map (fun p => (p.fringe,p.strips)),outer) := by
  have flags : (projectFirst B_copiedRootLayout N_copiedRootLayout).run = (Prod.fst : DecoratedRootSlot → Bool) := rfl
  have ids : (projectSecond B_copiedRootLayout N_copiedRootLayout).run = (Prod.snd : DecoratedRootSlot → ℕ) := rfl
  simp only [copiedRootLayoutProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    constant_run,filterFramedList_run,mapFramedList_run,flags,ids,retainedWordRow_run,sumInl_run,← order,List.map_map]
  congr 2
  apply List.map_congr_left
  intro p used
  rw [Function.comp_apply,copiedRootPortLayoutProgram_run,p.read,Option.getD_some,strips p used]


end SymPlGH.Record
