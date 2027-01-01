module

public import SymPlGH.Problem.Folded.FoldedRegionRecipeData
public import SymPlGH.Problem.Rational.RationalRimBodyAssembly
public import SymPlGH.Complexity.Structured.FramedListDedupByKey
public import PlanarHom.LocalListRecode
public import PlanarHom.SourceListRecode
public import SymPlGH.Problem.Numbered.NumberedFirstAppearancePeel

/-!
# Select all original components of a measured folded region

An open component starts at its first inward lead. A closed component
starts at the original site printed by the scalar-component scan.
Both computations use the same measured incidence.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH SymPlGH.Complexity.Structured
open PlanarHom PlanarHom.Complexity PairProjectionMachines

abbrev FoldedRegionComponentRoots.T := PlanarHom.Complexity.BitEncoding.nat
open FoldedRegionComponentRoots
abbrev FoldedRegionComponentRoots.Pair := T.prod T
abbrev FoldedRegionComponentRoots.Tails := Pair.list
abbrev FoldedRegionComponentRoots.Seed := T.prod Pair
abbrev FoldedRegionComponentRoots.Seeds := Seed.list
abbrev FoldedRegionComponentRoots.Src := markedBodyIncidenceCode.prod Tails
abbrev FoldedRegionComponentRoots.Rim := rationalRimBodyInputEncoding
abbrev FoldedRegionComponentRoots.Marked := markedBodyIncidenceCode.toFinEncoding
abbrev FoldedRegionComponentRoots.Sides := listBitEncoding boolBitEncoding
abbrev MarkedTails := prodBitEncoding Marked Tails.toFinEncoding
abbrev LocalSeeds := listBitEncoding Seed.toFinEncoding
abbrev FoldedRegionComponentRoots.Closed := T.list.toFinEncoding
abbrev FoldedRegionComponentRoots.Edits := (T.prod (T.prod T.list)).list.toFinEncoding

/-- The bit encoding of `RationalRimBodyInput × List (ℕ × ℕ)`, as pairs of `Rim` and
    `Tails.toFinEncoding`. -/
abbrev foldedRegionRimBits : SymPlGH.BitEncoding (RationalRimBodyInput × List (ℕ × ℕ)) :=
  prodBitEncoding Rim Tails.toFinEncoding

/-- The half-edge marks, site-side column and actual ordered inward
dart/tail row of a single cut. -/
abbrev FoldedRegionRimRows := MarkedBodyIncidence × (List Bool × List (ℕ × ℕ))

/-- The bit encoding of `FoldedRegionRimRows`. -/
abbrev foldedRegionRimRowsBits : SymPlGH.BitEncoding FoldedRegionRimRows :=
  prodBitEncoding Marked (prodBitEncoding Sides Tails.toFinEncoding)

/-- Extract exactly the finite rows used by the shared region compiler. -/
def foldedRegionRimRowsProgram :
    Program (RationalRimBodyInput × List (ℕ × ℕ)) FoldedRegionRimRows
      foldedRegionRimBits foldedRegionRimRowsBits :=
  let chart := projectFirst Rim Tails.toFinEncoding
  (rationalRimBodyIncidenceProgram.comp chart).fanout
    ((rationalRimBodySiteSidesProgram.comp chart).fanout (projectSecond Rim Tails.toFinEncoding))

/-- The rim rows program selects the original components of the folded region. -/
theorem foldedRegionRimRowsProgram_run (rim : RationalRimBodyInput) (tails : List (ℕ × ℕ)) :
    foldedRegionRimRowsProgram.run (rim,tails) =
      (rationalRimBodyIncidenceProgram.run rim,rationalRimBodySiteSidesProgram.run rim,tails) := rfl

/-- The selected key, original root and original directed anchor
are read on each literal inward lead. -/
def foldedRegionKeyedRoots (input : MarkedBodyIncidence × List (ℕ × ℕ)) :
    List FoldedRegionComponentRoot :=
  let parts := GraphComponentCode.parts (numberedBodyIncidenceCode (selectMarkedBodyIncidence input.1))
  input.2.map (fun lead => (numberedBodyComponentKey (parts,lead.2),lead.2,lead.1))

theorem fp_foldedRegionKeyedRoots : FP Src Seeds foldedRegionKeyedRoots := by
  let parts := (fp_fst markedBodyIncidenceCode Tails).comp
    (fp_selectMarkedBodyIncidence.comp (fp_numberedBodyIncidenceCode.comp GraphComponentMachines.fp_parts))
  let context := T.list.list
  let entry := fp_snd context Pair
  let root := entry.comp (fp_snd T T)
  let anchor := entry.comp (fp_fst T T)
  let key := ((fp_fst context Pair).pair root).comp fp_numberedBodyComponentKey
  exact (parts.pair (fp_snd markedBodyIncidenceCode Tails)).comp
    (ListContextMachines.fp_mapWithContext context Pair Seed _ (key.pair (root.pair anchor)))

def foldedRegionKeyedRootsFromMarksProgram :
    Program (MarkedBodyIncidence × List (ℕ × ℕ)) (List FoldedRegionComponentRoot)
      MarkedTails LocalSeeds := by
  let first := projectFirst Marked Tails.toFinEncoding
  let second := projectSecond Marked Tails.toFinEncoding
  have firstFP := (FP.ofLocalProgram first).transportOutput (ec := markedBodyIncidenceCode) (fun _ => rfl)
  have secondFP := (FP.ofLocalProgram second).transportOutput (ec := Tails) (fun _ => rfl)
  let produce := ((firstFP.pair secondFP).comp fp_foldedRegionKeyedRoots).toLocalProgram
    Seeds.toFinEncoding (fun _ => rfl)
  exact (PlanarHom.LocalListRecode.localProgram Seed).comp produce

private theorem foldedRegionKeyedRootsFromMarksProgram_run
    (marks : MarkedBodyIncidence) (tails : List (ℕ × ℕ)) :
    foldedRegionKeyedRootsFromMarksProgram.run (marks,tails) = foldedRegionKeyedRoots (marks,tails) :=
  PlanarHom.LocalListRecode.localProgram_run Seed _

def foldedRegionKeyedRootsProgram :
    Program (RationalRimBodyInput × List (ℕ × ℕ)) (List FoldedRegionComponentRoot)
      foldedRegionRimBits LocalSeeds :=
  foldedRegionKeyedRootsFromMarksProgram.comp
    ((rationalRimBodyIncidenceProgram.comp (projectFirst Rim Tails.toFinEncoding)).fanout
      (projectSecond Rim Tails.toFinEncoding))

private theorem foldedRegionKeyedRootsProgram_run (rim : RationalRimBodyInput) (tails : List (ℕ × ℕ)) :
    foldedRegionKeyedRootsProgram.run (rim,tails) =
      foldedRegionKeyedRoots (rationalRimBodyIncidenceProgram.run rim,tails) :=
  foldedRegionKeyedRootsFromMarksProgram_run _ _

def FoldedRegionComponentRoots.rootKey : Program FoldedRegionComponentRoot ℕ foldedRegionComponentRootBits natBitEncoding := by
  let fp := fp_fst T Pair
  exact Program.ofPolytime _ _ Prod.fst (fp.transportOutput (fun _ => rfl))

/-- Retain the first actual inward lead of each open component. -/
def foldedRegionOpenRootsProgram :
    Program (RationalRimBodyInput × List (ℕ × ℕ)) (List FoldedRegionComponentRoot)
      foldedRegionRimBits LocalSeeds :=
  (dedupFramedListByKey foldedRegionComponentRootBits natBitEncoding rootKey).comp foldedRegionKeyedRootsProgram

/-- Read the keys in their original printed order. -/
def printedRootKeys : Program (List FoldedRegionComponentRoot) (List ℕ) LocalSeeds T.list.toFinEncoding :=
  let key : Program FoldedRegionComponentRoot ℕ foldedRegionComponentRootBits T.toFinEncoding :=
    (fp_fst T Pair).toLocalProgram T.toFinEncoding (fun _ => rfl)
  (PlanarHom.SourceListRecode.program T).comp (mapFramedList key)

private theorem printedRootKeys_run (rows : List FoldedRegionComponentRoot) :
    printedRootKeys.run rows = rows.map Prod.fst := by
  simp only [printedRootKeys,Program.comp_run,PlanarHom.SourceListRecode.program_run,mapFramedList_run]
  rfl

def firstAppearanceScheduleProgram {A : Type} {bits : SymPlGH.BitEncoding A}
    (keyed opened : Program A (List FoldedRegionComponentRoot) bits LocalSeeds) :
    Program A (List BodyEdit) bits Edits := by
  let all := printedRootKeys.comp keyed
  let kept := printedRootKeys.comp opened
  have allSource := (FP.ofLocalProgram all).transportOutput (ec := T.list) (fun _ => rfl)
  have keptSource := (FP.ofLocalProgram kept).transportOutput (ec := T.list) (fun _ => rfl)
  exact ((allSource.pair keptSource).comp fp_firstAppearanceComponentPeel).toLocalProgram Edits (fun _ => rfl)

/-- Compute edits from the original numbered ranks and the
first-root scan, with the component-plan encoding. -/
def foldedRegionFirstAppearanceScheduleProgram :
    Program (RationalRimBodyInput × List (ℕ × ℕ)) (List BodyEdit) foldedRegionRimBits Edits :=
  firstAppearanceScheduleProgram foldedRegionKeyedRootsProgram foldedRegionOpenRootsProgram

/-- The first-appearance schedule is the first-appearance component peel of the keyed roots against
    the open roots. -/
theorem foldedRegionFirstAppearanceScheduleProgram_run (rim : RationalRimBodyInput) (tails : List (ℕ × ℕ)) :
    foldedRegionFirstAppearanceScheduleProgram.run (rim,tails) =
      firstAppearanceComponentPeel
        ((foldedRegionKeyedRoots (rationalRimBodyIncidenceProgram.run rim,tails)).map Prod.fst,
          (foldedRegionOpenRootsProgram.run (rim,tails)).map Prod.fst) := by
  change firstAppearanceComponentPeel
    (printedRootKeys.run (foldedRegionKeyedRootsProgram.run (rim,tails)),
     printedRootKeys.run (foldedRegionOpenRootsProgram.run (rim,tails))) = _
  simp only [printedRootKeys_run,foldedRegionKeyedRootsProgram_run]

/-- The open roots, scalar roots and nested insertion schedule are
all selected on the same costed rational body data. -/
def foldedRegionComponentRootsProgram :
    Program (RationalRimBodyInput × List (ℕ × ℕ))
      (List FoldedRegionComponentRoot × (List ℕ × List BodyEdit)) foldedRegionRimBits
      (prodBitEncoding LocalSeeds (prodBitEncoding Closed Edits)) :=
  foldedRegionOpenRootsProgram.fanout
    (rationalRimBodyClosedComponentsProgram.fanout foldedRegionFirstAppearanceScheduleProgram)

/-- The region component roots are the open roots, the closed rim body components, and the
    first-appearance schedule of the rim and tails. -/
theorem foldedRegionComponentRootsProgram_run (rim : RationalRimBodyInput) (tails : List (ℕ × ℕ)) :
    foldedRegionComponentRootsProgram.run (rim,tails) =
      (foldedRegionOpenRootsProgram.run (rim,tails),rationalRimBodyClosedComponentsProgram.run (rim,tails),
        foldedRegionFirstAppearanceScheduleProgram.run (rim,tails)) := rfl

def foldedRegionOpenRootsFromMarksProgram :
    Program (MarkedBodyIncidence × List (ℕ × ℕ)) (List FoldedRegionComponentRoot)
      MarkedTails LocalSeeds :=
  (dedupFramedListByKey foldedRegionComponentRootBits natBitEncoding rootKey).comp
    foldedRegionKeyedRootsFromMarksProgram

/-- Select the same component roots and ordered cap insertions directly
from the original finite rim rows. -/
def foldedRegionComponentRootsFromRowsProgram :
    Program FoldedRegionRimRows (List FoldedRegionComponentRoot × (List ℕ × List BodyEdit))
      foldedRegionRimRowsBits (prodBitEncoding LocalSeeds (prodBitEncoding Closed Edits)) := by
  let rest := prodBitEncoding Sides Tails.toFinEncoding
  let marks := (projectFirst Marked rest).fanout
    ((projectSecond Sides Tails.toFinEncoding).comp (projectSecond Marked rest))
  let schedule := firstAppearanceScheduleProgram foldedRegionKeyedRootsFromMarksProgram
    foldedRegionOpenRootsFromMarksProgram
  exact (foldedRegionOpenRootsFromMarksProgram.comp marks).fanout
    (markedClosedBodyComponentsProgram.fanout (schedule.comp marks))

/-- Computing the component roots from the rim rows of a rational rim body gives the component
    roots of that body. -/
theorem foldedRegionComponentRootsFromRowsProgram_atRational
    (rim : RationalRimBodyInput) (tails : List (ℕ × ℕ)) :
    foldedRegionComponentRootsFromRowsProgram.run (foldedRegionRimRowsProgram.run (rim,tails)) =
      foldedRegionComponentRootsProgram.run (rim,tails) := by
  have opened : foldedRegionOpenRootsFromMarksProgram.run (rationalRimBodyIncidenceProgram.run rim,tails) =
      foldedRegionOpenRootsProgram.run (rim,tails) := rfl
  simp only [foldedRegionRimRowsProgram_run,foldedRegionComponentRootsFromRowsProgram,Program.fanout_run,
    Program.comp_run,projectFirst_run,projectSecond_run,foldedRegionComponentRootsProgram_run,opened,
    markedClosedBodyComponentsProgram_run,rationalRimBodyClosedComponentsProgram_run]
  have schedule :
      (firstAppearanceScheduleProgram foldedRegionKeyedRootsFromMarksProgram
        foldedRegionOpenRootsFromMarksProgram).run (rationalRimBodyIncidenceProgram.run rim,tails) =
        foldedRegionFirstAppearanceScheduleProgram.run (rim,tails) := by
    rw [foldedRegionFirstAppearanceScheduleProgram_run]
    change firstAppearanceComponentPeel
      (printedRootKeys.run (foldedRegionKeyedRootsFromMarksProgram.run _),
        printedRootKeys.run (foldedRegionOpenRootsFromMarksProgram.run _)) = _
    simp only [printedRootKeys_run,foldedRegionKeyedRootsFromMarksProgram_run,opened]
  rw [schedule]

end SymPlGH
