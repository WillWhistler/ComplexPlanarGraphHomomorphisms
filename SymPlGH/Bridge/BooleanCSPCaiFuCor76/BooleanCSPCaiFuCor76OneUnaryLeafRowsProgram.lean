module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryLeafSitesProgram
public import SymPlGH.Complexity.Structured.VariableLabelGroupedOccurrences
public import SymPlGH.Complexity.Structured.FramedList

/-!
# Paid variable rows for repeated fourth-root unary leaves

For each old variable occurrence edge, the printer scans the public
indexed site list, selects the leaf indices attached to that edge,
reverses their order to match repeated marker insertion at one corner,
and emits `old :: newLeaves`. Two retained-word hosts apply this to
all ports and all variable rows.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

abbrev N_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram := natBitEncoding
abbrev L_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram := listBitEncoding N_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram
abbrev BooleanCSPCaiFuCor76OneUnaryLeafRowsProgram.LL := listBitEncoding L_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram
open BooleanCSPCaiFuCor76OneUnaryLeafRowsProgram
abbrev E_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram := prodBitEncoding N_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram N_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram
abbrev LE_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram := listBitEncoding E_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram
abbrev R_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram := prodBitEncoding N_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram LE_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram
abbrev I_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram := prodBitEncoding R_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram N_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram
abbrev Source_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram :=
  prodBitEncoding RawInstance.complexityBitEncoding rawCodeBitEncoding

/-- Print the old edge followed by all fresh leaf IDs at that old site.
The reverse is required because successive attachments at the same old
dart insert newest first in the local cyclic order. -/
noncomputable def caiFuCor76PowerLeafPortProgram :
    Program ((ℕ × List (ℕ × ℕ)) × ℕ) (List ℕ) I_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram L_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram := by
  let retained : Program _ (ℕ × List (ℕ × ℕ)) I_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram R_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram :=
    projectFirst R_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram N_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram
  let old : Program _ ℕ I_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram N_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram := projectSecond R_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram N_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram
  let edgeCount : Program _ ℕ I_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram N_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram :=
    (projectFirst N_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram LE_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram).comp retained
  let indexed : Program _ (List (ℕ × ℕ)) I_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram LE_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram :=
    (projectSecond N_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram LE_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram).comp retained
  let filtered := variableLabelOccurrenceBlockProgram.comp
    (indexed.fanout old)
  let indices := (mapFramedList (projectFirst N_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram N_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram)).comp filtered
  let descending := (reverseFramedList N_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram).comp indices
  let fresh := (retainedWordRow add).comp
    (edgeCount.fanout descending)
  let previous := (singletonFramedList N_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram).comp old
  exact (appendFramedList N_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram).comp (previous.fanout fresh)

/-- The power leaf port program lists the new leaf edges attached to an old edge. -/
@[simp] theorem caiFuCor76PowerLeafPortProgram_run
    (edgeCount : ℕ) (indexed : List (ℕ × ℕ))
    (old : ℕ) :
    caiFuCor76PowerLeafPortProgram.run
        ((edgeCount, indexed), old) =
      old :: ((indexed.filter fun pair => decide (old = pair.2)).map
        Prod.fst).reverse.map (fun index => edgeCount + index) := by
  simp [caiFuCor76PowerLeafPortProgram,
    List.map_map, Function.comp_def]

/-- Reuse the indexed site list for every old edge in one variable row. -/
noncomputable def caiFuCor76PowerLeafRowProgram :
    Program ((ℕ × List (ℕ × ℕ)) × List ℕ) (List ℕ)
      (prodBitEncoding R_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram L_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram) L_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram :=
  (flattenFramedList N_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram).comp
    (retainedWordRow caiFuCor76PowerLeafPortProgram)

/-- The power leaf row program extends each edge of a row by its new leaf edges. -/
@[simp] theorem caiFuCor76PowerLeafRowProgram_run
    (edgeCount : ℕ) (indexed : List (ℕ × ℕ))
    (row : List ℕ) :
    caiFuCor76PowerLeafRowProgram.run
        ((edgeCount, indexed), row) =
      row.flatMap fun old =>
        old :: ((indexed.filter fun pair => decide (old = pair.2)).map
          Prod.fst).reverse.map (fun index => edgeCount + index) := by
  simp [caiFuCor76PowerLeafRowProgram, List.flatMap_def]

/-- Reuse the same public site list for every variable rotation row. -/
noncomputable def caiFuCor76PowerLeafRowsProgram :
    Program ((ℕ × List (ℕ × ℕ)) × List (List ℕ))
      (List (List ℕ)) (prodBitEncoding R_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram LL) LL :=
  retainedWordRow caiFuCor76PowerLeafRowProgram

/-- The power leaf rows program extends each row by the new leaf edges. -/
@[simp] theorem caiFuCor76PowerLeafRowsProgram_run
    (edgeCount : ℕ) (indexed : List (ℕ × ℕ))
    (rows : List (List ℕ)) :
    caiFuCor76PowerLeafRowsProgram.run
        ((edgeCount, indexed), rows) =
      rows.map fun row => row.flatMap fun old =>
        old :: ((indexed.filter fun pair => decide (old = pair.2)).map
          Prod.fst).reverse.map (fun index => edgeCount + index) := by
  simp [caiFuCor76PowerLeafRowsProgram]

/-- A single standard-TM2 program prints the rewritten numeric CSP
and every enlarged variable rotation row from the public encoded
source. This remains total on malformed input pairs. -/
def caiFuCor76PowerPrintedRows
    (edgeCount : ℕ) (sites : List ℕ)
    (rows : List (List ℕ)) : List (List ℕ) :=
  let indexed := sites.mapIdx fun index site => (index, site)
  rows.map fun row => row.flatMap fun old =>
    old :: (((indexed.filter fun pair => decide (old = pair.2)).map
      Prod.fst).reverse.map fun index => edgeCount + index)

/-- The program printing the physical base incidence of an instance with its fourth-root unary
    leaves. -/
noncomputable def caiFuCor76PowerPhysicalPairProgram :
    Program (RawInstance × RawCode)
      PhysicalBooleanCSPBaseIncidence Source_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram
      physicalBooleanCSPBaseIncidenceBitEncoding := by
  let code : Program _ RawInstance Source_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram
      RawInstance.complexityBitEncoding :=
    projectFirst RawInstance.complexityBitEncoding rawCodeBitEncoding
  let base : Program _ RawCode Source_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram rawCodeBitEncoding :=
    projectSecond RawInstance.complexityBitEncoding rawCodeBitEncoding
  let rewritten := caiFuCor76OneUnaryRawRewriteProgram.comp code
  let count := rawCodeEdgeCountProgram.comp base
  let sites := caiFuCor76PowerLeafSitesProgram
  let indexed := (enumerateFramedList N_booleanCSPCaiFuCor76OneUnaryLeafRowsProgram).comp sites
  let retained := count.fanout indexed
  let rows := rawIncidenceVariableRowsProgram.comp base
  let newRows := caiFuCor76PowerLeafRowsProgram.comp
    (retained.fanout rows)
  exact rewritten.fanout newRows

/-- The power physical pair program computes the one-unary rewrite together with the leaf code. -/
@[simp] theorem caiFuCor76PowerPhysicalPairProgram_run
    (code : RawInstance) (base : RawCode) :
    caiFuCor76PowerPhysicalPairProgram.run (code, base) =
      (caiFuCor76OneUnaryRawRewrite code,
        caiFuCor76PowerPrintedRows base.edgeCount
          (caiFuCor76PowerLeafSitesProgram.run (code, base))
          (base.left.map fun row => row.ports.map Fin.val)) := by
  simp [caiFuCor76PowerPhysicalPairProgram,
    caiFuCor76PowerPrintedRows]

end SymPlGH.Bridge
