module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedSelectedRawRowsProgram
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryLeafRowsProgram

/-!
# Paid physical rows for selective exceptional leaves

The source TM2 scans the fixed-label numeric rows and physical right
rows to find exactly the exceptional incidence edges. It prints the
selective numeric CSP and the enlarged ordered left rotations.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_booleanCSPCaiFuMixedSelectedPhysicalPairProgram := natBitEncoding
private abbrev L := listBitEncoding N_booleanCSPCaiFuMixedSelectedPhysicalPairProgram
private abbrev LL := listBitEncoding L
private abbrev E := prodBitEncoding N_booleanCSPCaiFuMixedSelectedPhysicalPairProgram N_booleanCSPCaiFuMixedSelectedPhysicalPairProgram
private abbrev LE := listBitEncoding E
abbrev Source_booleanCSPCaiFuMixedSelectedPhysicalPairProgram :=
  prodBitEncoding RawInstance.complexityBitEncoding rawCodeBitEncoding

private theorem caiFuMixedSelectedPrintedPort_exact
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

/-- The generic power-leaf row printer agrees with the actual
selected-site left rows, including repeated numeric variables. -/
theorem caiFuMixedSelectedPowerPrintedRows_exact
    (code : RawInstance) (base : RawCode)
    (exceptionalLabel : ℕ) :
    caiFuCor76PowerPrintedRows base.edgeCount
        ((caiFuMixedSelectedLeafSites code base
          exceptionalLabel).map Fin.val)
        (base.left.map fun row => row.ports.map Fin.val) =
      (caiFuMixedSelectedLeafCode code base
        exceptionalLabel).left.map
        (fun row => row.ports.map Fin.val) := by
  simp only [caiFuCor76PowerPrintedRows,
    caiFuMixedSelectedLeafCode, List.map_map]
  apply List.map_congr_left
  intro row hrow
  simp only [Function.comp_def, caiFuCor76PowerLeafLeftRow,
    List.map_flatMap, List.flatMap_map]
  apply List.flatMap_congr
  intro edge hedge
  exact caiFuMixedSelectedPrintedPort_exact base
    (caiFuMixedSelectedLeafSites code base exceptionalLabel) edge

/-- The complete physical pair writer is a standard TM2 on the fixed
raw numeric/RawCode source encoding. -/
noncomputable def caiFuMixedSelectedPhysicalPairProgram
    (exceptionalLabel replacementLabel : ℕ)
    (unaryLabels : Fin 3 → ℕ) :
    Program (RawInstance × RawCode)
      PhysicalBooleanCSPBaseIncidence Source_booleanCSPCaiFuMixedSelectedPhysicalPairProgram
      physicalBooleanCSPBaseIncidenceBitEncoding := by
  let code : Program _ RawInstance Source_booleanCSPCaiFuMixedSelectedPhysicalPairProgram
      RawInstance.complexityBitEncoding :=
    projectFirst RawInstance.complexityBitEncoding rawCodeBitEncoding
  let base : Program _ RawCode Source_booleanCSPCaiFuMixedSelectedPhysicalPairProgram rawCodeBitEncoding :=
    projectSecond RawInstance.complexityBitEncoding rawCodeBitEncoding
  let rewritten :=
    (caiFuMixedSelectedRawRewriteProgram exceptionalLabel
      replacementLabel unaryLabels).comp code
  let count := rawCodeEdgeCountProgram.comp base
  let sites := caiFuMixedSelectedLeafSitesProgram exceptionalLabel
  let indexed := (enumerateFramedList N_booleanCSPCaiFuMixedSelectedPhysicalPairProgram).comp sites
  let retained := count.fanout indexed
  let rows := rawIncidenceVariableRowsProgram.comp base
  let newRows := caiFuCor76PowerLeafRowsProgram.comp
    (retained.fanout rows)
  exact rewritten.fanout newRows

/-- The selected physical pair program writes the selected raw rewrite and its geometry. -/
@[simp] theorem caiFuMixedSelectedPhysicalPairProgram_run
    (exceptionalLabel replacementLabel : ℕ)
    (unaryLabels : Fin 3 → ℕ)
    (code : RawInstance) (base : RawCode) :
    (caiFuMixedSelectedPhysicalPairProgram exceptionalLabel
      replacementLabel unaryLabels).run (code, base) =
      (caiFuMixedSelectedRawRewrite exceptionalLabel
          replacementLabel unaryLabels code,
        caiFuCor76PowerPrintedRows base.edgeCount
          ((caiFuMixedSelectedLeafSitesProgram
            exceptionalLabel).run (code, base))
          (base.left.map fun row => row.ports.map Fin.val)) := by
  simp [caiFuMixedSelectedPhysicalPairProgram,
    caiFuCor76PowerPrintedRows]

/-- On any certified mixed source, the paid pair writer returns the
literal selective numeric rows and RawCode variable rotations. -/
theorem caiFuMixedSelectedPhysicalPairProgram_sourceExact
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (replacementLabel : ℕ) (unaryLabels : Fin 3 → ℕ) :
    (caiFuMixedSelectedPhysicalPairProgram P.palette.right.length
      replacementLabel unaryLabels).run input.val =
      (caiFuMixedSelectedRawRewrite P.palette.right.length
          replacementLabel unaryLabels input.val.1,
        (caiFuMixedSelectedLeafCode input.val.1 input.val.2
          P.palette.right.length).left.map
          (fun row => row.ports.map Fin.val)) := by
  rw [caiFuMixedSelectedPhysicalPairProgram_run,
    caiFuMixedSelectedLeafSitesProgram_sourceExact
      P table input,
    caiFuMixedSelectedPowerPrintedRows_exact]

/-- The paid numeric physical printer prints precisely the numeric
view of the explicit certified planar RawCode. -/
theorem caiFuMixedSelectedPhysicalNumericProgram_exact
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (replacementLabel : ℕ) (unaryLabels : Fin 3 → ℕ) :
    physicalBooleanCSPBaseNumericProgram.run
      ((caiFuMixedSelectedPhysicalPairProgram P.palette.right.length
        replacementLabel unaryLabels).run input.val) =
      (caiFuMixedSelectedLeafCode input.val.1 input.val.2
        P.palette.right.length).toNumeric := by
  rw [caiFuMixedSelectedPhysicalPairProgram_sourceExact
    P table input replacementLabel unaryLabels]
  exact caiFuMixedSelectedPhysicalNumeric_exact
    P table input replacementLabel unaryLabels

end SymPlGH.Bridge
