module

public import SymPlGH.Problem.BlackFace.BlackFacePublicSiteRows
public import SymPlGH.Problem.BlackFace.BlackFaceNegativeRoster
public import SymPlGH.Problem.BlackFace.BlackFaceSiteFlagProgram
public import SymPlGH.Problem.BlackFace.BlackFacePublicCheckerboard

/-!
# Public source writer for the exterior's site rows

The original graph supplies its rotations and checkerboard, and
each original vertex then prints its consecutive exterior arms
and black leaves. Marks stay at their literal vertices and do
not change these rows or their old dart addresses.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured SymPlGH.Medial
open PlanarCounting.Statement SymPlGH.TwoSorted

abbrev N_blackFacePublicExteriorSites := natBitEncoding
abbrev B_blackFacePublicExteriorSites := boolBitEncoding
private abbrev Row := listBitEncoding N_blackFacePublicExteriorSites
private abbrev Bits := listBitEncoding B_blackFacePublicExteriorSites
abbrev BlackFacePublicExteriorSites.SiteRows := listBitEncoding (listBitEncoding exteriorSiteFlagBits)
open BlackFacePublicExteriorSites

/-- The marked and ordinary writers use exactly the public graph's
literal edge occurrence order for the computed rotation tables. -/
def publicExteriorMapTablesProgram :
    Program PlaneGraphInput (List ℕ × List ℕ)
      SymPlGH.GHStatement.publicInputBits.toFinEncoding checkerboardMapBits :=
  arithmeticTablesProgram.comp
    (SymPlGH.GHStatement.publicMixedCode_fp.toLocalProgram _ (fun _ => rfl))

/-- The map tables program computes the numeric tables of the public exterior map. -/
theorem publicExteriorMapTablesProgram_exact (input : PlaneGraphInput) :
    publicExteriorMapTablesProgram.run input = numericCheckerboardTables (publicBoundaryDiscMap input) := by
  change arithmeticTablesProgram.run input.val.toPlanarHomMixedCode = _
  simpa only [SymPlGH.Problem.Potts.rawPottsTables,
    publicBoundaryDiscMap,GraphCode.computedMap,numericCheckerboardTables,
    SymPlGH.Algorithm.Pfaffian.numericSuccessorTable] using
    arithmeticTablesProgram_run_map input.val.toPlanarHomMixedCode
      (input.val.toPlanarHomMixedCode_valid (Classical.choose input.property))

/-- Compact signed edges and exact dense checkerboard bits. -/
def numberedExteriorSiteDataProgram :
    Program (List ℕ × List ℕ) ExteriorSiteData checkerboardMapBits exteriorSiteDataBits :=
  let dense := (projectSecond B_blackFacePublicExteriorSites checkerboardDartRowBits).comp numberedCheckerboardDartRowsProgram
  let bits := (mapFramedList (projectSecond N_blackFacePublicExteriorSites B_blackFacePublicExteriorSites)).comp dense
  numberedCheckerboardNegativeRosterProgram.fanout bits

/-- The site data program computes the numbered site data of the exterior. -/
theorem numberedExteriorSiteDataProgram_exact (map : MapCode) :
    numberedExteriorSiteDataProgram.run (numericCheckerboardTables map) =
      (numberedCheckerboardNegativeRosterProgram.run (numericCheckerboardTables map),
        List.ofFn (computedCheckerboardBit map)) := by
  simp only [numberedExteriorSiteDataProgram,Program.fanout_run,Program.comp_run,
    numberedCheckerboardDartRowsProgram_exact,mapFramedList_run,projectSecond_run,List.map_ofFn]
  rfl

/-- Print the physically numbered flags and their old tags by
scanning the original public cyclic site rows. -/
def publicExteriorSiteRowsProgram :
    Program PlaneGraphInput (List (List ExteriorSiteFlag))
      SymPlGH.GHStatement.publicInputBits.toFinEncoding SiteRows :=
  checkerboardExteriorSiteRowsProgram.comp
    ((numberedExteriorSiteDataProgram.comp publicExteriorMapTablesProgram).fanout publicSiteDartRowsProgram)

private theorem publicExteriorSiteRowsProgram_run (input : PlaneGraphInput) :
    publicExteriorSiteRowsProgram.run input =
      checkerboardExteriorSiteRowsProgram.run
        (numberedExteriorSiteDataProgram.run (publicExteriorMapTablesProgram.run input),
          publicSiteDartRowsProgram.run input) := rfl

/-- The site rows program computes the site rows of the public exterior. -/
theorem publicExteriorSiteRowsProgram_exact (input : PlaneGraphInput) :
    let data := numberedExteriorSiteDataProgram.run (numericCheckerboardTables (publicBoundaryDiscMap input))
    publicExteriorSiteRowsProgram.run input =
      List.ofFn (fun v : Fin input.val.vertices =>
        (publicSiteDartRow input v).flatMap (fun d => checkerboardExteriorSiteFlagsAt data d.val)) := by
  intro data
  rw [publicExteriorSiteRowsProgram_run,publicExteriorMapTablesProgram_exact,
    publicSiteDartRowsProgram_exact,checkerboardExteriorSiteRowsProgram_run,List.map_ofFn]
  apply congrArg List.ofFn
  funext v
  simp only [Function.comp_apply,List.flatMap_map]
  rfl

/-- Same ordered site writer at the user-supplied marked source. -/
def fieldedExteriorSiteRowsProgram {l r : ℕ} (P : Presentation l r) :
    Program (FieldedInput P) (List (List ExteriorSiteFlag)) (fieldedInputBits P) SiteRows :=
  publicExteriorSiteRowsProgram.comp
    ((Program.ofPolytime publicInputBits SymPlGH.GHStatement.publicInputBits.toFinEncoding
      PlaneInput.toOrdinaryInput PlaneInput.toOrdinaryBitized_polytime).comp (fieldedGraphProgram P))

/-- The fielded exterior site rows program computes the public exterior site rows of the ordinary
    input of the graph. -/
theorem fieldedExteriorSiteRowsProgram_exact {l r : ℕ} (P : Presentation l r) (input : FieldedInput P) :
    (fieldedExteriorSiteRowsProgram P).run input =
      publicExteriorSiteRowsProgram.run input.graph.toOrdinaryInput := rfl

end SymPlGH.Record
