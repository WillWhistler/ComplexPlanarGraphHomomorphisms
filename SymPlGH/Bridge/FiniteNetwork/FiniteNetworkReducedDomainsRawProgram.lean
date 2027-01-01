module

public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawCheckedCupDispatchFinite
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Physical per-occurrence reduced domains

An encoded closed network shape is followed by a physical global
label-marker frame and one framed list of reduced local label-tuples
per occurrence vertex. The compiler enumerates occurrence positions,
prefixes each local tuple with that position, then flattens the rows
into the input expected by the checked flag cup machine. No face
identification or topological assertion enters this conversion.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_finiteNetworkReducedDomainsRawProgram := natBitEncoding
abbrev FiniteNetworkReducedDomainsRawProgram.LN := listBitEncoding N_finiteNetworkReducedDomainsRawProgram
open FiniteNetworkReducedDomainsRawProgram
abbrev FiniteNetworkReducedDomainsRawProgram.LLN := listBitEncoding LN
abbrev FiniteNetworkReducedDomainsRawProgram.LLLN := listBitEncoding LLN
abbrev U_finiteNetworkReducedDomainsRawProgram := listBitEncoding unitBitEncoding
abbrev IndexedDomain := prodBitEncoding N_finiteNetworkReducedDomainsRawProgram LLN
abbrev FiniteNetworkReducedDomainsRawProgram.RawRow := prodBitEncoding N_finiteNetworkReducedDomainsRawProgram LN
abbrev RawRows := listBitEncoding RawRow
abbrev FiniteNetworkReducedDomainsRawProgram.SourceTail := prodBitEncoding U_finiteNetworkReducedDomainsRawProgram LLLN

/-- A physically encoded pure network shape and its reduced domains.
The outer domain list is intended to be indexed by occurrence vertex;
its exact length is a checked source condition. -/
abbrev FiniteNetworkReducedDomainsInput :=
  ShapeCode × (List Unit × List (List (List ℕ)))

/-- The bit encoding of `FiniteNetworkReducedDomainsInput`, as pairs of
    `ShapeCode.rawBackedBitEncoding` and `SourceTail`. -/
abbrev finiteNetworkReducedDomainsInputEncoding :
    BitEncoding FiniteNetworkReducedDomainsInput :=
  prodBitEncoding ShapeCode.rawBackedBitEncoding SourceTail

/-- The literal, order-preserving flat tuple table: occurrence
indices ascend and each vertex retains its supplied tuple order. -/
def finiteNetworkReducedDomainsRaw
    (source : FiniteNetworkReducedDomainsInput) :
    FiniteNetworkFlagRawInput :=
  (source.1,
    (source.2.1,
      (source.2.2.mapIdx fun vertex tuples =>
        tuples.map fun labels => (vertex, labels)).flatten))

/-- Prefix every tuple in one occurrence block by its physical
zero-based occurrence index. -/
noncomputable def finiteNetworkReducedDomainBlockProgram :
    Program (ℕ × List (List ℕ)) (List (ℕ × List ℕ))
      IndexedDomain RawRows :=
  retainedWordRow (Program.identity RawRow)

/-- The domain block program pairs each tuple with its vertex. -/
@[simp] theorem finiteNetworkReducedDomainBlockProgram_run
    (vertex : ℕ) (tuples : List (List ℕ)) :
    finiteNetworkReducedDomainBlockProgram.run (vertex, tuples) =
      tuples.map (fun labels => (vertex, labels)) := rfl

/-- Source-paid conversion from per-occurrence reduced-domain frames
to the complete raw input of the checked flag cup dispatcher. -/
noncomputable def finiteNetworkReducedDomainsRawProgram :
    Program FiniteNetworkReducedDomainsInput FiniteNetworkFlagRawInput
      finiteNetworkReducedDomainsInputEncoding
      finiteNetworkFlagRawInputEncoding := by
  let shape : Program _ ShapeCode
      finiteNetworkReducedDomainsInputEncoding
      ShapeCode.rawBackedBitEncoding :=
    projectFirst ShapeCode.rawBackedBitEncoding SourceTail
  let tail : Program _ (List Unit × List (List (List ℕ)))
      finiteNetworkReducedDomainsInputEncoding SourceTail :=
    projectSecond ShapeCode.rawBackedBitEncoding SourceTail
  let markers : Program _ (List Unit)
      finiteNetworkReducedDomainsInputEncoding U_finiteNetworkReducedDomainsRawProgram :=
    (projectFirst U_finiteNetworkReducedDomainsRawProgram LLLN).comp tail
  let domains : Program _ (List (List (List ℕ)))
      finiteNetworkReducedDomainsInputEncoding LLLN :=
    (projectSecond U_finiteNetworkReducedDomainsRawProgram LLLN).comp tail
  let indexed : Program _ (List (ℕ × List (List ℕ)))
      finiteNetworkReducedDomainsInputEncoding
      (listBitEncoding IndexedDomain) :=
    (enumerateFramedList LLN).comp domains
  let blocks : Program _ (List (List (ℕ × List ℕ)))
      finiteNetworkReducedDomainsInputEncoding
      (listBitEncoding RawRows) :=
    (mapFramedList finiteNetworkReducedDomainBlockProgram).comp indexed
  let rows : Program _ (List (ℕ × List ℕ))
      finiteNetworkReducedDomainsInputEncoding RawRows :=
    (flattenFramedList RawRow).comp blocks
  exact shape.fanout (markers.fanout rows)

/-- The reduced domains program computes the reduced domains. -/
@[simp] theorem finiteNetworkReducedDomainsRawProgram_run
    (source : FiniteNetworkReducedDomainsInput) :
    finiteNetworkReducedDomainsRawProgram.run source =
      finiteNetworkReducedDomainsRaw source := by
  simp only [finiteNetworkReducedDomainsRawProgram,
    Program.fanout_run, Program.comp_run,
    projectFirst_run, projectSecond_run,
    flattenFramedList_run, mapFramedList_run,
    enumerateFramedList_run]
  simp only [finiteNetworkReducedDomainsRaw,
    List.mapIdx_eq_ofFn, List.map_ofFn]
  congr 1

/-- Validate the printed flat raw source against the exact closed
shape, row and label-dependent loop conditions. -/
noncomputable def finiteNetworkReducedDomainsCheckProgram :
    Program FiniteNetworkReducedDomainsInput Bool
      finiteNetworkReducedDomainsInputEncoding boolBitEncoding :=
  finiteNetworkFlagRawCommonCheckProgram.comp
    finiteNetworkReducedDomainsRawProgram

/-- The reduced domains check program checks the reduced domains. -/
@[simp] theorem finiteNetworkReducedDomainsCheckProgram_run
    (source : FiniteNetworkReducedDomainsInput) :
    finiteNetworkReducedDomainsCheckProgram.run source =
      finiteNetworkFlagRawCommonCheckProgram.run
        (finiteNetworkReducedDomainsRaw source) := by
  simp [finiteNetworkReducedDomainsCheckProgram]

/-- Compose the physical per-occurrence row compiler with the
raw cup solver. -/
noncomputable def finiteNetworkReducedDomainsCupProgram :
    Program FiniteNetworkReducedDomainsInput (Option (List ℚ))
      finiteNetworkReducedDomainsInputEncoding
      (optionBitEncoding (listBitEncoding ratBitEncoding)) :=
  finiteNetworkFlagRawCheckedCupDispatchProgram.comp
    finiteNetworkReducedDomainsRawProgram

/-- The reduced domains cup program computes the cup data. -/
@[simp] theorem finiteNetworkReducedDomainsCupProgram_run
    (source : FiniteNetworkReducedDomainsInput) :
    finiteNetworkReducedDomainsCupProgram.run source =
      finiteNetworkFlagRawCheckedCupDispatchProgram.run
        (finiteNetworkReducedDomainsRaw source) := by
  simp [finiteNetworkReducedDomainsCupProgram]

end SymPlGH.Bridge
