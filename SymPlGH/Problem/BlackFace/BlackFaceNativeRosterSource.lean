module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeSocketRosterRead
public import SymPlGH.Problem.BlackFace.BlackFaceNativeTemplateBands

/-!
# Compute the shared prefix of the checkerboard roster

The compact negative-edge frames pay for one address on each
shore. Every old edge contributes the two left addresses at
its unique black dart. Private allocation starts at these sizes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.TwoSorted.NativeRailPiece

variable {l r : ℕ} (P : Presentation l r)

abbrev N_blackFaceNativeRosterSource := natBitEncoding
abbrev U_blackFaceNativeRosterSource := unaryNatBitEncoding
abbrev Counts_blackFaceNativeRosterSource := prodBitEncoding U_blackFaceNativeRosterSource U_blackFaceNativeRosterSource
abbrev BlackFaceNativeRosterSource.Sites := listBitEncoding checkerboardSiteSocketControlBits
open BlackFaceNativeRosterSource
abbrev BlackFaceNativeRosterSource.Pairs := listBitEncoding checkerboardSocketPairBits
abbrev BlackFaceNativeRosterSource.Faces := prodBitEncoding Pairs (listBitEncoding Pairs)
abbrev BlackFaceNativeRosterSource.Suffix := prodBitEncoding Pairs Faces

/-- Count shared vertices directly from the seeded public source
and the paid signed rows, including every original edge occurrence. -/
def checkerboardSharedShoreCountsProgram :
    Program (SeededCheckerboardInput P) (ℕ × ℕ) (seededCheckerboardInputBits P) Counts_blackFaceNativeRosterSource :=
  let original := (projectFirst (fieldedInputBits P) N_blackFaceNativeRosterSource).restrictInput (predicate := HasCheckerboardSeed P)
  let graph := PlaneInput.publicToNumericProgram.comp ((fieldedGraphProgram P).comp original)
  let edges := (framedListLengthUnary (prodBitEncoding N_blackFaceNativeRosterSource N_blackFaceNativeRosterSource)).comp (GraphCode.edgeRowsProgram.comp graph)
  let suffix := (projectSecond (prodBitEncoding Sites Sites) Suffix).comp (seededCheckerboardSocketRosterProgram P)
  let negative := (framedListLengthUnary checkerboardSocketPairBits).comp ((projectFirst Pairs Faces).comp suffix)
  let matrix := addUnary.comp (edges.fanout edges)
  (addUnary.comp (negative.fanout matrix)).fanout negative

/-- Running `checkerboardSharedShoreCountsProgram` on `input` returns `(checkerboardLeftRailCount
    input.source.graph,checkerboardRightRailCount input.source.graph)`. -/
theorem checkerboardSharedShoreCountsProgram_run (input : SeededCheckerboardInput P) :
    (checkerboardSharedShoreCountsProgram P).run input =
      (checkerboardLeftRailCount input.source.graph,checkerboardRightRailCount input.source.graph) := by
  simp only [checkerboardSharedShoreCountsProgram,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,framedListLengthUnary_run,GraphCode.edgeRowsProgram_run,addUnary_run]
  rw [seededCheckerboardSocketRoster_signed,List.length_ofFn]
  let n := (publicNegativeRoster input.source.graph).length
  let edges := input.source.graph.val.edges.length
  change (n+(edges+edges),n) = (n+edges*2,n)
  exact Prod.ext (by omega) rfl

/-- Place the supplied literal checkerboard templates after
computing the initial shared shore counts from the public input. -/
def checkerboardPreparedNativeRosterProgram :
    Program (SeededCheckerboardInput P × CheckerboardNativeTemplateBands P) NativeRailPlacement
      (prodBitEncoding (seededCheckerboardInputBits P) (checkerboardNativeTemplateBandsBits P)) nativeRailPlacementBits :=
  let source := projectFirst (seededCheckerboardInputBits P) (checkerboardNativeTemplateBandsBits P)
  let bands := projectSecond (seededCheckerboardInputBits P) (checkerboardNativeTemplateBandsBits P)
  (checkerboardNativeTemplateRosterProgram P).comp (((checkerboardSharedShoreCountsProgram P).comp source).fanout bands)

/-- The prepared native roster program returns the template roster layout of the native templates
    with the left and right rail counts of the graph. -/
theorem checkerboardPreparedNativeRosterProgram_run (input : SeededCheckerboardInput P)
    (bands : CheckerboardNativeTemplateBands P) :
    (checkerboardPreparedNativeRosterProgram P).run (input,bands) =
      templateRosterLayout P
        (checkerboardLeftRailCount input.source.graph,checkerboardRightRailCount input.source.graph)
        (checkerboardNativeTemplates P bands) := by
  simp only [checkerboardPreparedNativeRosterProgram,Program.comp_run,Program.fanout_run,projectFirst_run,
    projectSecond_run,checkerboardNativeTemplateRosterProgram_run,checkerboardSharedShoreCountsProgram_run]

end SymPlGH.Record
