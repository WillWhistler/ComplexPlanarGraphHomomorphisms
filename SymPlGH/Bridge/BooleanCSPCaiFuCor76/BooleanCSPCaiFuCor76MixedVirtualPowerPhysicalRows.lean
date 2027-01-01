module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76MixedVirtualPowerLeafSitesProgram
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryLeafRowsProgram

/-!
# Source-paid physical rows for the mixed virtual unary power rewrite

The numeric right rows and repeated-leaf variable rotations are
printed by one fixed standard-TM2 program. Its output has the exact
typed left-row geometry, including repeated insertions at one site.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_booleanCSPCaiFuCor76MixedVirtualPowerPhysicalRows := natBitEncoding
abbrev Source_booleanCSPCaiFuCor76MixedVirtualPowerPhysicalRows :=
  prodBitEncoding RawInstance.complexityBitEncoding rawCodeBitEncoding

/-- A generic printed old edge and descending new-leaf block equals
the typed repeated-marker row fragment. -/
private theorem caiFuCor76MixedPowerPrintedPort_exact
    (base : RawCode) (sites : List (Fin base.edgeCount))
    (old : Fin base.edgeCount) :
    (old.val :: (((((sites.map Fin.val).mapIdx fun index site =>
        (index, site)).filter fun pair => decide (old.val = pair.2)).map
        Prod.fst).reverse.map fun index => base.edgeCount + index)) =
      ((caiFuCor76PowerOldEdge base sites.length old ::
        caiFuCor76PowerLeavesAt base sites old).map Fin.val) := by
  have hmap :
      (sites.map Fin.val).mapIdx (fun index site => (index, site)) =
        sites.mapIdx (fun index site => (index, site.val)) := by
    simp [List.mapIdx_eq_zipIdx_map, List.zipIdx_map,
      List.map_map, Function.comp_def]
  rw [hmap, List.mapIdx_eq_ofFn, List.ofFn_eq_map]
  simp [caiFuCor76PowerLeavesAt, caiFuCor76PowerOldEdge,
    caiFuCor76PowerNewEdge, List.map_reverse, List.filter_reverse,
    List.filter_map, List.map_map, Function.comp_def,
    Bool.beq_eq_decide_eq, Fin.ext_iff, eq_comm]

/-- All source-paid variable rows equal the explicit enlarged typed
incidence rows. -/
theorem caiFuCor76MixedPowerPrintedRows_exact
    (baseCount : ℕ) (code : RawInstance) (base : RawCode) :
    caiFuCor76PowerPrintedRows base.edgeCount
        ((caiFuCor76MixedPowerLeafSites baseCount code base).map Fin.val)
        (base.left.map fun row => row.ports.map Fin.val) =
      (caiFuCor76MixedPowerLeafCode baseCount code base).left.map
        (fun row => row.ports.map Fin.val) := by
  simp only [caiFuCor76PowerPrintedRows,
    caiFuCor76MixedPowerLeafCode, List.map_map]
  apply List.map_congr_left
  intro row hrow
  simp only [Function.comp_def, caiFuCor76PowerLeafLeftRow,
    List.map_flatMap, List.flatMap_map]
  apply List.flatMap_congr
  intro edge hedge
  exact caiFuCor76MixedPowerPrintedPort_exact base
    (caiFuCor76MixedPowerLeafSites baseCount code base) edge

/-- One paid program prints both the mixed numeric CSP rewrite and the
physical enlarged variable rotation rows. -/
noncomputable def caiFuCor76MixedPowerPhysicalPairProgram
    (baseCount namedUnaryLabel : ℕ) :
    Program (RawInstance × RawCode)
      PhysicalBooleanCSPBaseIncidence Source_booleanCSPCaiFuCor76MixedVirtualPowerPhysicalRows
      physicalBooleanCSPBaseIncidenceBitEncoding := by
  let code : Program _ RawInstance Source_booleanCSPCaiFuCor76MixedVirtualPowerPhysicalRows
      RawInstance.complexityBitEncoding :=
    projectFirst RawInstance.complexityBitEncoding rawCodeBitEncoding
  let base : Program _ RawCode Source_booleanCSPCaiFuCor76MixedVirtualPowerPhysicalRows rawCodeBitEncoding :=
    projectSecond RawInstance.complexityBitEncoding rawCodeBitEncoding
  let rewritten := (caiFuCor76MixedVirtualPowerRewriteProgram
    baseCount namedUnaryLabel).comp code
  let count := rawCodeEdgeCountProgram.comp base
  let sites := caiFuCor76MixedPowerLeafSitesProgram baseCount
  let indexed := (enumerateFramedList N_booleanCSPCaiFuCor76MixedVirtualPowerPhysicalRows).comp sites
  let retained := count.fanout indexed
  let rows := rawIncidenceVariableRowsProgram.comp base
  let newRows := caiFuCor76PowerLeafRowsProgram.comp
    (retained.fanout rows)
  exact rewritten.fanout newRows

/-- The physical pair program writes the mixed virtual power rewrite and its geometry. -/
@[simp] theorem caiFuCor76MixedPowerPhysicalPairProgram_run
    (baseCount namedUnaryLabel : ℕ)
    (code : RawInstance) (base : RawCode) :
    (caiFuCor76MixedPowerPhysicalPairProgram
      baseCount namedUnaryLabel).run (code, base) =
      (caiFuCor76MixedVirtualPowerRewrite
        baseCount namedUnaryLabel code,
        caiFuCor76PowerPrintedRows base.edgeCount
          ((caiFuCor76MixedPowerLeafSitesProgram baseCount).run
            (code, base))
          (base.left.map fun row => row.ports.map Fin.val)) := by
  simp [caiFuCor76MixedPowerPhysicalPairProgram,
    caiFuCor76PowerPrintedRows]

/-- On the certified virtual mixed source, the paid pair printer's
variable rotations are exactly the typed enlarged RawCode rows. -/
theorem caiFuCor76MixedPowerPhysicalPairProgram_sourceExact
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (namedUnaryLabel : ℕ)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList
        (caiFuCor76MixedVirtualPresentation P table ω).palette.right)) :
    (caiFuCor76MixedPowerPhysicalPairProgram
      P.palette.right.length namedUnaryLabel).run input.val =
      (caiFuCor76MixedVirtualPowerRewrite
        P.palette.right.length namedUnaryLabel input.val.1,
        (caiFuCor76MixedPowerLeafCode P.palette.right.length
          input.val.1 input.val.2).left.map
          (fun row => row.ports.map Fin.val)) := by
  rw [caiFuCor76MixedPowerPhysicalPairProgram_run,
    caiFuCor76MixedPowerLeafSitesProgram_sourceExact
      P table ω input,
    caiFuCor76MixedPowerPrintedRows_exact]

end SymPlGH.Bridge
