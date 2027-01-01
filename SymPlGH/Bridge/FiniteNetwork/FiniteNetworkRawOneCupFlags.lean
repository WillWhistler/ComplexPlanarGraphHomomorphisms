module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialOneCupConstructors
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkCupPooledWitnessFlagsProgram
public import SymPlGH.Complexity.Structured.OptionMap

/-!
# Mass-one flags from the direct cup answer

The direct one-cup program and the exact pooled-coordinate scanner
are both source-paid. This module composes them on a physical raw
source and identifies the flags with native local mass one. The
result does not infer that any row is forced without an additional
mathematical hypothesis.
-/

@[expose] public section

namespace SymPlGH.Bridge

set_option maxRecDepth 2048

open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev Raw_finiteNetworkRawOneCupFlags := finiteNetworkFlagRawInputEncoding
abbrev QL_finiteNetworkRawOneCupFlags := listBitEncoding ratBitEncoding
abbrev OQ := optionBitEncoding QL_finiteNetworkRawOneCupFlags
abbrev N_finiteNetworkRawOneCupFlags := natBitEncoding
abbrev FiniteNetworkRawOneCupFlags.LN := listBitEncoding N_finiteNetworkRawOneCupFlags
open FiniteNetworkRawOneCupFlags
abbrev Row_finiteNetworkRawOneCupFlags := prodBitEncoding N_finiteNetworkRawOneCupFlags LN
abbrev FiniteNetworkRawOneCupFlags.TaggedRow := prodBitEncoding Row_finiteNetworkRawOneCupFlags boolBitEncoding
abbrev FiniteNetworkRawOneCupFlags.Flags := listBitEncoding TaggedRow
abbrev OF := optionBitEncoding Flags
abbrev FiniteNetworkRawOneCupFlags.Carrier := prodBitEncoding Raw_finiteNetworkRawOneCupFlags OQ

/-- Read every raw tuple row once from the one-cup answer. A missing
cup answer stays absent; a present answer is scanned in source row
order, with a missing coordinate interpreted as zero. -/
noncomputable def finiteNetworkRawOneCupFlagsProgram :
    Program FiniteNetworkFlagRawInput
      (Option (List ((ℕ × List ℕ) × Bool))) Raw_finiteNetworkRawOneCupFlags OF := by
  let raw : Program _ FiniteNetworkFlagRawInput Raw_finiteNetworkRawOneCupFlags Raw_finiteNetworkRawOneCupFlags :=
    Program.identity Raw_finiteNetworkRawOneCupFlags
  let cup : Program _ (Option (List ℚ)) Raw_finiteNetworkRawOneCupFlags OQ :=
    finiteNetworkFlagRawCheckedOneCupProgram
  let retainedRaw : Program _ FiniteNetworkFlagRawInput Carrier Raw_finiteNetworkRawOneCupFlags :=
    projectFirst Raw_finiteNetworkRawOneCupFlags OQ
  let answer : Program _ (Option (List ℚ)) Carrier OQ :=
    projectSecond Raw_finiteNetworkRawOneCupFlags OQ
  let present : Program _ Bool Carrier boolBitEncoding :=
    (optionIsSome QL_finiteNetworkRawOneCupFlags).comp answer
  let witness : Program _ (List ℚ) Carrier QL_finiteNetworkRawOneCupFlags :=
    (optionGetD QL_finiteNetworkRawOneCupFlags []).comp answer
  let scanned : Program _ (List ((ℕ × List ℕ) × Bool)) Carrier Flags :=
    finiteNetworkPooledWitnessFlagsProgram.comp
      (retainedRaw.fanout witness)
  let accepted : Program _ (Option (List ((ℕ × List ℕ) × Bool)))
      Carrier OF := (optionSome Flags).comp scanned
  let absent : Program _ (Option (List ((ℕ × List ℕ) × Bool)))
      Carrier OF := constant Carrier OF none
  exact ((selectByBool OF).comp
    (present.fanout (accepted.fanout absent))).comp
      (raw.fanout cup)

/-- The one-cup flags program reads the flags of the one-cup solution. -/
@[simp] theorem finiteNetworkRawOneCupFlagsProgram_run
    (raw : FiniteNetworkFlagRawInput) :
    finiteNetworkRawOneCupFlagsProgram.run raw =
      (finiteNetworkFlagRawCheckedOneCupProgram.run raw).map
        (fun witness =>
          finiteNetworkPooledWitnessFlagsProgram.run (raw, witness)) := by
  simp [finiteNetworkRawOneCupFlagsProgram]
  cases finiteNetworkFlagRawCheckedOneCupProgram.run raw <;> simp

/-- On a fixed exact palette table, the official input alone pays
for the domain writer, direct cup call, and mass-one flag scan. -/
noncomputable def finiteNetworkFixedPaletteOneCupFlagsProgram
    {d : ℕ} (P : SymPlGH.Statement.Presentation d)
    (tables : FiniteNetworkPaletteDomains) :
    Program (SymPlGH.Statement.PlaneInput P)
      (Option (List ((ℕ × List ℕ) × Bool)))
      (planeInputBitEncoding P) OF :=
  finiteNetworkRawOneCupFlagsProgram.comp
    (finiteNetworkReducedDomainsRawProgram.comp
      (finiteNetworkFixedPaletteDomainsProgram P tables))

/-- The official fixed-table scan is exactly the raw direct scan on
its source-paid flattened tuple table. -/
@[simp] theorem finiteNetworkFixedPaletteOneCupFlagsProgram_run
    {d : ℕ} (P : SymPlGH.Statement.Presentation d)
    (tables : FiniteNetworkPaletteDomains)
    (input : SymPlGH.Statement.PlaneInput P) :
    (finiteNetworkFixedPaletteOneCupFlagsProgram P tables).run input =
      finiteNetworkRawOneCupFlagsProgram.run
        (finiteNetworkReducedDomainsRaw
          ((finiteNetworkFixedPaletteDomainsProgram P tables).run input)) := by
  simp only [finiteNetworkFixedPaletteOneCupFlagsProgram,
    Program.comp_run, finiteNetworkReducedDomainsRawProgram_run]

end SymPlGH.Bridge
