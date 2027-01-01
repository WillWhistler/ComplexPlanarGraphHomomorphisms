module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76LeafRowsProgram
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPairChordPhysicalWriter

/-!
# Costed physical incidence writer for Cai–Fu Corollary 7.6

The standard-TM2 writer prints both the physically ordered numeric
CSP rows and the doubled variable rotation rows. The base
incidence printer then serializes their complete raw map word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

private abbrev N := natBitEncoding
private abbrev L := listBitEncoding N
private abbrev LL := listBitEncoding L
abbrev BooleanCSPCaiFuCor76PhysicalWriter.SourceBits :=
  prodBitEncoding RawInstance.complexityBitEncoding rawCodeBitEncoding
open BooleanCSPCaiFuCor76PhysicalWriter

/-- Print the target numeric CSP together with its complete ordered
variable rotations, using only the physical source word. -/
noncomputable def caiFuCor76PhysicalPairProgram
    (choice : Fin 3 → Fin 4) :
    Program (RawInstance × RawCode)
      PhysicalBooleanCSPBaseIncidence SourceBits
      physicalBooleanCSPBaseIncidenceBitEncoding := by
  let source : Program _ RawInstance SourceBits
      RawInstance.complexityBitEncoding :=
    projectFirst RawInstance.complexityBitEncoding rawCodeBitEncoding
  let code : Program _ RawCode SourceBits rawCodeBitEncoding :=
    projectSecond RawInstance.complexityBitEncoding rawCodeBitEncoding
  let rewritten := (caiFuCor76PhysicalRawRewriteProgram choice).comp source
  let count := rawCodeEdgeCountProgram.comp code
  let rows := rawIncidenceVariableRowsProgram.comp code
  let targetRows := caiFuCor76LeafRowsProgram.comp (count.fanout rows)
  exact rewritten.fanout targetRows

/-- The physical pair program writes the physical rewrite and its leaf geometry. -/
@[simp] theorem caiFuCor76PhysicalPairProgram_run
    (choice : Fin 3 → Fin 4) (code : RawInstance)
    (raw : RawCode) :
    (caiFuCor76PhysicalPairProgram choice).run (code, raw) =
      (caiFuCor76PhysicalRawRewrite choice code,
        (caiFuCor76LeafGeometryCode raw).left.map
          (fun row => row.ports.map Fin.val)) := by
  simp only [caiFuCor76PhysicalPairProgram, Program.fanout_run,
    Program.comp_run, projectFirst_run, projectSecond_run,
    rawCodeEdgeCountProgram_run, rawIncidenceVariableRowsProgram_run]
  rw [caiFuCor76PhysicalRawRewriteProgram_run,
    caiFuCor76LeafRowsProgram_exact]

private theorem splitLengths_flatten_map_length_cor76
    {α : Type*} (rows : List (List α)) :
    (rows.map List.length).splitLengths rows.flatten = rows := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
      simp only [List.map_cons, List.flatten_cons,
        List.splitLengths_cons]
      simp [ih]

/-- The paid physical pair printer produces the exact numeric
representation of the explicit enlarged incidence code. This
identity is the byte-level bridge used to transport the TM2 to the
typed `RawCode` output encoding. -/
theorem caiFuCor76PhysicalNumericProgram_exact
    (P : Presentation 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76ExceptionalLanguage (K := P.K)))
    (choice : Fin 3 → Fin 4) :
    physicalBooleanCSPBaseNumericProgram.run
      ((caiFuCor76PhysicalPairProgram choice).run input.val) =
        (caiFuCor76LeafCodeForSource input.val).toNumeric := by
  let raw := input.val.2
  let target := caiFuCor76LeafCodeForSource input.val
  let printed := caiFuCor76PhysicalRawRewrite choice input.val.1
  let leftRows := target.left.map
    (fun row => row.ports.map Fin.val)
  let rightRows := target.right.map
    (fun row => row.ports.map Fin.val)
  have hmajor := caiFuCor76LeafCode_sourceRightMajor
    P input (fun _ => 0)
  change (sidePorts target.right).map Fin.val =
    List.range target.edgeCount at hmajor
  have hflat : rightRows.flatten = List.range target.edgeCount := by
    simpa [rightRows, sidePorts, List.flatMap_def,
      List.map_flatten, List.map_map, Function.comp_def] using hmajor
  have harities := caiFuCor76LeafCode_sourceRightPortLengths
    P input choice (fun _ => 0)
  change target.right.map (fun row => row.ports.length) =
    printed.constraints.map (fun item => item.scope.length) at harities
  have hcount : printed.scopeEntryCount = target.edgeCount := by
    rw [RawInstance.scopeEntryCount, ← harities]
    calc
      _ = (rightRows.map List.length).sum := by
        simp [rightRows, List.map_map, Function.comp_def]
      _ = rightRows.flatten.length := by simp
      _ = target.edgeCount := by rw [hflat]; simp
  have hsplit :
      (printed.constraints.map (fun item => item.scope.length)).splitLengths
        (List.range printed.scopeEntryCount) = rightRows := by
    calc
      _ = (rightRows.map List.length).splitLengths
          rightRows.flatten := by
            rw [hcount, ← hflat, ← harities]
            simp [rightRows, List.map_map, Function.comp_def]
      _ = rightRows := splitLengths_flatten_map_length_cor76 rightRows
  have hzero := caiFuCor76LeafCodeForSource_zeroLabels P input
  have hleftNumeric : target.left.map Row.toNumeric =
      leftRows.map (fun ports => (0, ports)) := by
    simp only [leftRows, List.map_map]
    apply List.map_congr_left
    intro row hrow
    simp [Row.toNumeric, hzero.1 row hrow]
  have hrightNumeric : target.right.map Row.toNumeric =
      rightRows.map (fun ports => (0, ports)) := by
    simp only [rightRows, List.map_map]
    apply List.map_congr_left
    intro row hrow
    simp [Row.toNumeric, hzero.2 row hrow]
  rw [caiFuCor76PhysicalPairProgram_run,
    physicalBooleanCSPBaseNumericProgram_run]
  change (printed.scopeEntryCount,
      (leftRows.map (fun ports => (0, ports)),
        ((printed.constraints.map (fun item => item.scope.length)).splitLengths
          (List.range printed.scopeEntryCount)).map
            (fun ports => (0, ports)))) = target.toNumeric
  rw [hsplit, hcount]
  change (target.edgeCount,
      (leftRows.map (fun ports => (0, ports)),
        rightRows.map (fun ports => (0, ports)))) =
    (target.edgeCount,
      (target.left.map Row.toNumeric,
        target.right.map Row.toNumeric))
  rw [hleftNumeric, hrightNumeric]

end SymPlGH.Bridge
