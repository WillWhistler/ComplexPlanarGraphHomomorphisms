module

public import SymPlGH.Source.Numeric.NumericRationalSegmentCrossing
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.FramedOptionCompact

/-!
# Paid census of the old and new segment contacts

Each input segment carries its original trace and segment addresses.
The result keeps both addresses and the two strict rational clocks.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity.Structured

/-- The address of a segment in the sweep: a wire and a position. -/
abbrev SweepSegmentAddress := ℕ × ℕ
/-- A segment with its address. -/
abbrev RationalNamedSweepSegment := SweepSegmentAddress × RationalSweptSegment
/-- A contact between two addressed segments, with its crossing record. -/
abbrev RationalNamedSweepContact := (SweepSegmentAddress × SweepSegmentAddress) × RationalSweptCrossing

/-- The bit encoding of segment addresses. -/
abbrev sweepSegmentAddressEncoding := prodBitEncoding natBitEncoding natBitEncoding
/-- The bit encoding of addressed segments. -/
abbrev rationalNamedSweepSegmentEncoding := prodBitEncoding sweepSegmentAddressEncoding rationalSweptSegmentEncoding
/-- The bit encoding of contacts. -/
abbrev rationalNamedSweepContactEncoding :=
  prodBitEncoding (prodBitEncoding sweepSegmentAddressEncoding sweepSegmentAddressEncoding) rationalSweptCrossingEncoding

abbrev NumericRationalSweptContacts.Addr := sweepSegmentAddressEncoding
open NumericRationalSweptContacts
abbrev NumericRationalSweptContacts.Seg := rationalSweptSegmentEncoding
abbrev NumericRationalSweptContacts.Raw := rationalSweptCrossingEncoding
abbrev NumericRationalSweptContacts.Named := rationalNamedSweepSegmentEncoding
abbrev NumericRationalSweptContacts.Contact := rationalNamedSweepContactEncoding
abbrev NumericRationalSweptContacts.NamedRow := listBitEncoding Named
abbrev NumericRationalSweptContacts.Pair := prodBitEncoding Named Named

/-- Compare one literal pair while retaining its two original addresses. -/
def rationalNamedSweepContact (p q : RationalNamedSweepSegment) : Option RationalNamedSweepContact :=
  (rationalSegmentCrossing p.2 q.2).map (fun clocks => ((p.1,q.1),clocks))

noncomputable def rationalNamedSweepContactProgram :
    Program (RationalNamedSweepSegment × RationalNamedSweepSegment) (Option RationalNamedSweepContact)
      Pair (optionBitEncoding Contact) := by
  let p := projectFirst Named Named
  let q := projectSecond Named Named
  let read := projectFirst Addr Seg
  let segment := projectSecond Addr Seg
  let crossing := rationalSegmentCrossingProgram.comp ((segment.comp p).fanout (segment.comp q))
  let names := (read.comp p).fanout (read.comp q)
  let output := optionBitEncoding Contact
  let success := (optionSome Contact).comp (names.fanout ((optionGetD Raw (0,0,false)).comp crossing))
  exact (selectByBool output).comp (((optionIsSome Raw).comp crossing).fanout
    (success.fanout (constant Pair output none)))

@[simp] theorem rationalNamedSweepContactProgram_run (p q : RationalNamedSweepSegment) :
    rationalNamedSweepContactProgram.run (p,q) = rationalNamedSweepContact p q := by
  cases exactRead : rationalSegmentCrossing p.2 q.2 <;>
    simp [rationalNamedSweepContactProgram,rationalNamedSweepContact,exactRead]

/-- Keep each successful pair in the order of the two supplied input rows. -/
def rationalNamedSweepContacts (old rim : List RationalNamedSweepSegment) : List RationalNamedSweepContact :=
  (old.flatMap fun p => rim.map (fun q => (p,q))).filterMap (fun pair => rationalNamedSweepContact pair.1 pair.2)

/-- Enumerate the physical Cartesian list, test each pair, and compact
just the successful contacts. -/
noncomputable def rationalNamedSweepContactsProgram :
    Program (List RationalNamedSweepSegment × List RationalNamedSweepSegment) (List RationalNamedSweepContact)
      (prodBitEncoding NamedRow NamedRow) (listBitEncoding Contact) :=
  (compactOptionFramedList Contact (((0,0),(0,0)),(0,0,false))).comp
    ((mapFramedList rationalNamedSweepContactProgram).comp (cartesianFramedList Named Named))

/-- The program computes the named sweep contacts. -/
@[simp] theorem rationalNamedSweepContactsProgram_run (old rim : List RationalNamedSweepSegment) :
    rationalNamedSweepContactsProgram.run (old,rim) = rationalNamedSweepContacts old rim := by
  simp only [rationalNamedSweepContactsProgram,rationalNamedSweepContacts,Program.comp_run,
    compactOptionFramedList_run,mapFramedList_run,cartesianFramedList_run,List.filterMap_map]
  apply congrArg (fun f => List.filterMap f _)
  funext pair
  exact rationalNamedSweepContactProgram_run pair.1 pair.2

end SymPlGH.Source
