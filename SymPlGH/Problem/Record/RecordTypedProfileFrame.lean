module

public import SymPlGH.Problem.Checkerboard.CheckerboardTerminalTypedEntry
public import SymPlGH.Problem.Record.RecordProductFrame
public import SymPlGH.Complexity.Structured.MalTsevFullFrameProgram
public import SymPlGH.Complexity.Structured.RetainedFramedFilter

/-!
# A small frame for the exact printed anchor sorts

The original typed positions each supply a fixed finite domain.
Keep one allowed base tuple and its single-coordinate variants.
Filtering by the same profile guard removes disallowed rows.
-/

@[expose] public section

noncomputable section
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured
open scoped Classical

variable {LabelSort : Type} [Fintype LabelSort] [DecidableEq LabelSort]
  {d : ℕ} (sortBits : BitEncoding LabelSort) (sortOf : Fin d → LabelSort) (fallback : Fin d)

local notation "Profile" => listBitEncoding (optionBitEncoding sortBits)
local notation "F" => finBitEncoding d
local notation "Row" => listBitEncoding (F)
local notation "Rows" => listBitEncoding (Row)
local notation "Key" => prodBitEncoding natBitEncoding (F)
local notation "Markers" => listBitEncoding unitBitEncoding

private def allowable (sortOf : Fin d → LabelSort) (slot : Option LabelSort) (tag : Fin d) : Prop :=
  ∀ code, slot = some code → sortOf tag = code

private def defaultTag (sortOf : Fin d → LabelSort) (fallback : Fin d) (slot : Option LabelSort) : Fin d :=
  if h : ∃ tag, allowable sortOf slot tag then Classical.choose h else fallback

private def profileMarkers :
    Program (List (Option LabelSort)) (List Unit) Profile Markers :=
  mapFramedList (constant (optionBitEncoding sortBits) unitBitEncoding ())

private def candidatesProgram : Program (List (Option LabelSort)) (List (List (Fin d))) Profile Rows := by
  let base := mapFramedList (ofFiniteDomain (optionBitEncoding sortBits) (F) (defaultTag sortOf fallback))
  let keys := (malTsevWitnessPhysicalKeysProgram d).comp (profileMarkers sortBits)
  let one := (setFramedList (F)).comp (swapProduct Row Key)
  let variants := (retainedWordRow one).comp (base.fanout keys)
  exact (appendFramedList Row).comp (((singletonFramedList Row).comp base).fanout variants)

end SymPlGH.Record
