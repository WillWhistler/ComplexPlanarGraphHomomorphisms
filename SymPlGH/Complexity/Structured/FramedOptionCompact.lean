module

public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.Option
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Compact a framed row of optional values

The option constructor bit selects an empty or singleton framed list.
Mapping that operation and flattening preserves the order of every
present entry. A fixed default is used only in the unreachable absent
branch of the singleton candidate.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Turn one optional encoded value into zero or one framed entries. -/
noncomputable def optionToFramedList
    {α : Type} (encoding : BitEncoding α) (default : α) :
    Program (Option α) (List α)
      (optionBitEncoding encoding) (listBitEncoding encoding) := by
  let E := optionBitEncoding encoding
  let L := listBitEncoding encoding
  let present : Program (Option α) (List α) E L :=
    (singletonFramedList encoding).comp
      (optionGetD encoding default)
  let absent : Program (Option α) (List α) E L :=
    constant E L []
  exact (selectByBool L).comp
    ((optionIsSome encoding).fanout (present.fanout absent))

/-- The program sends an optional value to the list of its present value. -/
@[simp] theorem optionToFramedList_run
    {α : Type} (encoding : BitEncoding α) (default : α)
    (value : Option α) :
    (optionToFramedList encoding default).run value =
      value.toList := by
  cases value <;> simp [optionToFramedList]

/-- Remove absent entries from a physically framed optional row. -/
noncomputable def compactOptionFramedList
    {α : Type} (encoding : BitEncoding α) (default : α) :
    Program (List (Option α)) (List α)
      (listBitEncoding (optionBitEncoding encoding))
      (listBitEncoding encoding) :=
  (flattenFramedList encoding).comp
    (mapFramedList (optionToFramedList encoding default))

/-- The program keeps the present values of a list of options, in order. -/
@[simp] theorem compactOptionFramedList_run
    {α : Type} (encoding : BitEncoding α) (default : α)
    (values : List (Option α)) :
    (compactOptionFramedList encoding default).run values =
      values.filterMap id := by
  simp only [compactOptionFramedList, Program.comp_run,
    flattenFramedList_run, mapFramedList_run]
  induction values with
  | nil => rfl
  | cons value rest ih =>
      cases value <;> simp [ih]

end SymPlGH.Complexity.Structured
