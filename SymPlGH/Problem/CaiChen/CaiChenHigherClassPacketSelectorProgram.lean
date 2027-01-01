module

public import SymPlGH.Problem.CaiChen.CaiChenHigherClassMembershipProgram
public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalClassSweepProgram
public import SymPlGH.Problem.Nonplanar.NonplanarCSPNormalizedRowPacket
public import SymPlGH.Complexity.Structured.FramedListOptionalLookup
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Normalized packet from completed physical higher classes

The input contains a query prefix and the already printed tagged
class entries. Each class frame is scanned physically; the first
matching entry supplies a physical representative row. The fixed
presentation normalizes that row. No marginal scalar is queried.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

noncomputable abbrev SelectorInputEncoding
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding
    (listBitEncoding (finBitEncoding d))
    (listBitEncoding (splitLocalClassEntryEncoding P))

/-- Test membership in the tagged entry's physical class frame. -/
noncomputable def higherClassEntryMatchProgram
    {d : ℕ} (P : Presentation d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      (List (Fin d) × SplitLocalClassEntry P) Bool
      (prodBitEncoding
        (listBitEncoding (finBitEncoding d))
        (splitLocalClassEntryEncoding P))
      boolBitEncoding := by
  let D := finBitEncoding d
  let A := listBitEncoding D
  let V := listBitEncoding P.bitEncoding
  let State := splitLocalClassStateEncoding d
  let Entry := splitLocalClassEntryEncoding P
  let In := prodBitEncoding A Entry
  let target : Program _ _ In A := projectFirst A Entry
  let entry : Program _ _ In Entry := projectSecond A Entry
  let payload : Program _ _ In (prodBitEncoding V State) :=
    (projectSecond D (prodBitEncoding V State)).comp entry
  let state : Program _ _ In State :=
    (projectSecond V State).comp payload
  exact (higherClassMembershipProgram d default operation).comp
    (state.fanout target)

/-- The entry match program tests membership of the target in the entry class. -/
@[simp] theorem higherClassEntryMatchProgram_run
    {d : ℕ} (P : Presentation d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (target : List (Fin d))
    (entry : SplitLocalClassEntry P) :
    (higherClassEntryMatchProgram P default operation).run
      (target, entry) =
    (higherClassMembershipProgram d default operation).run
      (entry.2.2, target) := by
  rfl

/-- Scan all supplied tags using their physical class frames. -/
noncomputable def higherClassEntryFlagsProgram
    {d : ℕ} (P : Presentation d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      (List (Fin d) × List (SplitLocalClassEntry P))
      (List Bool)
      (SelectorInputEncoding P)
      (listBitEncoding boolBitEncoding) :=
  retainedWordRow
    (higherClassEntryMatchProgram P default operation)

/-- The entry flags program computes the flags of the higher class entries. -/
@[simp] theorem higherClassEntryFlagsProgram_run
    {d : ℕ} (P : Presentation d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (target : List (Fin d))
    (entries : List (SplitLocalClassEntry P)) :
    (higherClassEntryFlagsProgram P default operation).run
      (target, entries) =
    entries.map (fun entry =>
      (higherClassMembershipProgram d default operation).run
        (entry.2.2, target)) := by
  simp [higherClassEntryFlagsProgram]

/-- Choose the first matching tag, or `none` when every frame scan
returns false. -/
noncomputable def higherClassFirstMatchingEntryProgram
    {d : ℕ} (P : Presentation d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      (List (Fin d) × List (SplitLocalClassEntry P))
      (Option (SplitLocalClassEntry P))
      (SelectorInputEncoding P)
      (optionBitEncoding
        (splitLocalClassEntryEncoding P)) := by
  let A := listBitEncoding (finBitEncoding d)
  let Entry := splitLocalClassEntryEncoding P
  let Entries := listBitEncoding Entry
  let In := SelectorInputEncoding P
  let flags := higherClassEntryFlagsProgram P default operation
  let entries : Program _ _ In Entries :=
    projectSecond A Entries
  let truth : Program _ Bool In boolBitEncoding :=
    constant In boolBitEncoding true
  exact (firstOptionalValueForExistingKey
    boolBitEncoding Entry).comp
      (truth.fanout (flags.fanout entries))

/-- The first matching entry program finds the first matching entry. -/
@[simp] theorem higherClassFirstMatchingEntryProgram_run
    {d : ℕ} (P : Presentation d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (target : List (Fin d))
    (entries : List (SplitLocalClassEntry P)) :
    let flags := (higherClassEntryFlagsProgram P default
      operation).run (target, entries)
    (higherClassFirstMatchingEntryProgram P default
      operation).run (target, entries) =
      (firstOptionalValueForExistingKey boolBitEncoding
        (splitLocalClassEntryEncoding P)).run
          (true, (flags, entries)) := by
  rfl

/-- Normalize the first matching physical representative. The
default representative is a zero row, so an absent match produces
the absent packet. -/
noncomputable def higherClassNormalizedPacketSelectorProgram
    {d : ℕ} (P : Presentation d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      (List (Fin d) × List (SplitLocalClassEntry P))
      (Option (Fin d × List P.K))
      (SelectorInputEncoding P)
      (optionBitEncoding
        (prodBitEncoding (finBitEncoding d)
          (listBitEncoding P.bitEncoding))) := by
  let D := finBitEncoding d
  let V := listBitEncoding P.bitEncoding
  let State := splitLocalClassStateEncoding d
  let Entry := splitLocalClassEntryEncoding P
  let selected :=
    higherClassFirstMatchingEntryProgram P default operation
  let raw : Program _ _ (SelectorInputEncoding P) Entry :=
    (optionGetD Entry
      (default, (List.replicate d 0, ([], [])))).comp
        selected
  let payload : Program _ _ (SelectorInputEncoding P)
      (prodBitEncoding V State) :=
    (projectSecond D (prodBitEncoding V State)).comp raw
  let row : Program _ _ (SelectorInputEncoding P) V :=
    (projectFirst V State).comp payload
  exact (normalizedFieldRowPacketProgram P default).comp row

/-- The packet selector returns the normalized field-row packet of the first completed higher-class
    entry matching the target, or of the default entry when none matches. -/
@[simp] theorem higherClassNormalizedPacketSelectorProgram_run
    {d : ℕ} (P : Presentation d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (target : List (Fin d))
    (entries : List (SplitLocalClassEntry P)) :
    (higherClassNormalizedPacketSelectorProgram P default
      operation).run (target, entries) =
      (normalizedFieldRowPacketProgram P default).run
        (((higherClassFirstMatchingEntryProgram P default
          operation).run (target, entries)).getD
            (default, (List.replicate d 0, ([], [])))).2.1 := by
  rfl

end SymPlGH.Problem.CaiChen
