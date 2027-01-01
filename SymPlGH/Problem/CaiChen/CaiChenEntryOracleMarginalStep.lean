module

public import SymPlGH.Problem.CaiChen.CaiChenEntryOracleRecurrence
public import SymPlGH.Problem.Planar.PlanarHomAnswerWriter
public import SymPlGH.Statement.FieldListSumProgram
public import SymPlGH.Complexity.Structured.Option
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Costed pivot queries on an exact record

A zero row sends no query. A present packet sends its one
selected continuation, with the source payload preserved.
Recovery multiplies the returned value by the sum of the
provided normalized row.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Problem.CaiChen

open SymPlGH SymPlGH.Complexity.Structured PlanarCounting.Statement

variable {Context : Type} {d : ℕ}
variable (F : ExactFieldPresentation) (contextBits : BitEncoding Context) (fallback : Fin d)

/-- The bit encoding of `EntryRowPacket F.K d`. -/
abbrev entryRowPacketBits (F : ExactFieldPresentation) (d : ℕ) : BitEncoding (EntryRowPacket F.K d) :=
  optionBitEncoding (prodBitEncoding (finBitEncoding d) (listBitEncoding F.toValueCodecPresentation.bitEncoding))

variable (packet : Program (RecordEntryQuery Context d) (EntryRowPacket F.K d)
  (recordEntryQueryBits contextBits) (entryRowPacketBits F d))

local notation "Q" => recordEntryQueryBits (d := d) contextBits
local notation "E" => F.toValueCodecPresentation.bitEncoding
local notation "L" => listBitEncoding E
local notation "D" => finBitEncoding d
local notation "Pair" => prodBitEncoding D L

variable (lower : Program (RecordEntryQuery Context d) F.K
  (recordEntryQueryBits contextBits) F.toValueCodecPresentation.bitEncoding)

end SymPlGH.Problem.CaiChen
