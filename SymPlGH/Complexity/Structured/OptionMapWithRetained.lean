module

public import SymPlGH.Complexity.Structured.OptionMap

/-!
# Costed optional map with one retained payload

The option tag is read physically. A present value and a retained
input are sent to a supplied structured client, while an absent
value remains absent. The retained input is part of the source word
and is never hidden inside an unbounded semantic lookup.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Map a costed client over an optional value while retaining a
second physical input. Return the original value with the result. -/
noncomputable def mapOptionWithRetained
    {Entry Retained Result : Type}
    {entryEncoding : BitEncoding Entry}
    {retainedEncoding : BitEncoding Retained}
    {resultEncoding : BitEncoding Result}
    (client : Program (Entry × Retained) Result
      (prodBitEncoding entryEncoding retainedEncoding)
      resultEncoding)
    (default : Entry) :
    Program (Option Entry × Retained)
      (Option (Entry × Result))
      (prodBitEncoding
        (optionBitEncoding entryEncoding) retainedEncoding)
      (optionBitEncoding
        (prodBitEncoding entryEncoding resultEncoding)) := by
  let I := prodBitEncoding
    (optionBitEncoding entryEncoding) retainedEncoding
  let pairEncoding := prodBitEncoding entryEncoding resultEncoding
  let O := optionBitEncoding pairEncoding
  let optional : Program _ (Option Entry) I
      (optionBitEncoding entryEncoding) :=
    projectFirst (optionBitEncoding entryEncoding)
      retainedEncoding
  let retained : Program _ Retained I retainedEncoding :=
    projectSecond (optionBitEncoding entryEncoding)
      retainedEncoding
  let entry : Program _ Entry I entryEncoding :=
    (optionGetD entryEncoding default).comp optional
  let result : Program _ Result I resultEncoding :=
    client.comp (entry.fanout retained)
  let pair : Program _ (Entry × Result) I pairEncoding :=
    entry.fanout result
  let present : Program _ (Option (Entry × Result)) I O :=
    (optionSome pairEncoding).comp pair
  let absent : Program _ (Option (Entry × Result)) I O :=
    constant I O none
  let flag : Program _ Bool I boolBitEncoding :=
    (optionIsSome entryEncoding).comp optional
  exact (selectByBool O).comp
    (flag.fanout (present.fanout absent))

/-- The program pairs a present value with the client's output on it and the retained input, and
    keeps `none` as `none`. -/
@[simp] theorem mapOptionWithRetained_run
    {Entry Retained Result : Type}
    {entryEncoding : BitEncoding Entry}
    {retainedEncoding : BitEncoding Retained}
    {resultEncoding : BitEncoding Result}
    (client : Program (Entry × Retained) Result
      (prodBitEncoding entryEncoding retainedEncoding)
      resultEncoding)
    (default : Entry)
    (entry : Option Entry) (retained : Retained) :
    (mapOptionWithRetained client default).run
        (entry, retained) =
      entry.map fun value =>
        (value, client.run (value, retained)) := by
  cases entry <;> simp [mapOptionWithRetained]

end SymPlGH.Complexity.Structured
