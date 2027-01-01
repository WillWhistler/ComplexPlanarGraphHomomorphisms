module

public import SymPlGH.Problem.Folded.FoldedRegionComponentRoots
public import SymPlGH.Problem.Folded.FoldedIndexedCoefficientOwners

/-!
# Compile each component of a measured folded body

The original incidence, rotations and compact coefficient index are
shared by the rooted component reads. The result retains each original
anchor and the actual graft history of that component.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured
open PlanarHom PlanarHom.Complexity PairProjectionMachines

abbrev N_foldedRegionComponentReferences := natBitEncoding
abbrev Src_foldedRegionComponentReferences := PlanarHom.Complexity.BitEncoding.nat
abbrev FoldedRegionComponentReferences.SL := Src_foldedRegionComponentReferences.list
open FoldedRegionComponentReferences
abbrev SRot := SL.list
abbrev Edits_foldedRegionComponentReferences := (Src_foldedRegionComponentReferences.prod (Src_foldedRegionComponentReferences.prod SL)).list
abbrev Row_foldedRegionComponentReferences := listBitEncoding N_foldedRegionComponentReferences
abbrev FoldedRegionComponentReferences.Index := listBitEncoding (optionBitEncoding N_foldedRegionComponentReferences)
abbrev FoldedRegionComponentReferences.Rotations := SRot.toFinEncoding
abbrev Rim_foldedRegionComponentReferences := rationalRimBodyInputEncoding
abbrev FoldedRegionComponentReferences.Roots := foldedRegionComponentRootBits
abbrev RootRow := listBitEncoding Roots
abbrev GraftTrace := (SL.prod Edits_foldedRegionComponentReferences).toFinEncoding
abbrev ContextRows := prodBitEncoding Rotations Index
abbrev GraftAt := prodBitEncoding Rotations (prodBitEncoding N_foldedRegionComponentReferences N_foldedRegionComponentReferences)
abbrev RootPlan := prodBitEncoding RootRow (prodBitEncoding SL.toFinEncoding Edits_foldedRegionComponentReferences.toFinEncoding)

/-- The context of a region component. -/
abbrev FoldedRegionComponentContext :=
  RationalRimBodyInput × (List (List ℕ) × List (Option ℕ))

/-- A component read: its root and references. -/
abbrev FoldedRegionComponentRead :=
  FoldedRegionComponentRoot × ((List ℕ × List BodyEdit) × (List ℕ × Option (List ℕ)))

/-- The input of the region owner. -/
abbrev FoldedRegionOwnerInput :=
  (RationalRimBodyInput × List (ℕ × ℕ)) × (List (List ℕ) × List (Option ℕ))

/-- The plan of the region owner. -/
abbrev FoldedRegionOwnerPlan :=
  List FoldedRegionComponentRead × (List FoldedRegionComponentRead × List BodyEdit)

/-- The bit encoding of `FoldedRegionComponentContext`. -/
abbrev foldedRegionComponentContextBits : SymPlGH.BitEncoding FoldedRegionComponentContext :=
  prodBitEncoding Rim_foldedRegionComponentReferences (prodBitEncoding Rotations Index)

/-- The bit encoding of `FoldedRegionComponentRead`. -/
abbrev foldedRegionComponentReadBits : SymPlGH.BitEncoding FoldedRegionComponentRead :=
  prodBitEncoding Roots (prodBitEncoding (SL.prod Edits_foldedRegionComponentReferences).toFinEncoding
    (prodBitEncoding Row_foldedRegionComponentReferences (optionBitEncoding Row_foldedRegionComponentReferences)))

/-- The bit encoding of `FoldedRegionOwnerInput`. -/
abbrev foldedRegionOwnerInputBits : SymPlGH.BitEncoding FoldedRegionOwnerInput :=
  prodBitEncoding foldedRegionRimBits (prodBitEncoding Rotations Index)

/-- The bit encoding of `FoldedRegionOwnerPlan`. -/
abbrev foldedRegionOwnerPlanBits : SymPlGH.BitEncoding FoldedRegionOwnerPlan :=
  prodBitEncoding (listBitEncoding foldedRegionComponentReadBits)
    (prodBitEncoding (listBitEncoding foldedRegionComponentReadBits) Edits_foldedRegionComponentReferences.toFinEncoding)

/-- A leaf uses the genuine original rotation and selected anchor. -/
def foldedRegionComponentBody (context : FoldedRegionComponentContext) (root : FoldedRegionComponentRoot) :
    RationalBodyGraftInput :=
  (context.1,context.2.1,root.2)

def readFoldedComponentStartProgram :
    Program FoldedRegionComponentRoot (ℕ × ℕ) Roots (prodBitEncoding N_foldedRegionComponentReferences N_foldedRegionComponentReferences) := by
  let pair := fp_snd Src_foldedRegionComponentReferences (Src_foldedRegionComponentReferences.prod Src_foldedRegionComponentReferences)
  let anchor := (pair.comp (fp_snd Src_foldedRegionComponentReferences Src_foldedRegionComponentReferences)).toLocalProgram N_foldedRegionComponentReferences (fun _ => rfl)
  let name := (pair.comp (fp_fst Src_foldedRegionComponentReferences Src_foldedRegionComponentReferences)).toLocalProgram N_foldedRegionComponentReferences (fun _ => rfl)
  exact name.fanout anchor

private theorem readFoldedComponentStartProgram_run (root : FoldedRegionComponentRoot) :
    readFoldedComponentStartProgram.run root = root.2 := rfl

def componentReadProgram {W : Type} {window : SymPlGH.BitEncoding W}
    (grafts : Program (W × (List (List ℕ) × (ℕ × ℕ))) (List ℕ × List BodyEdit)
      (prodBitEncoding window GraftAt) GraftTrace)
    (sites : Program (W × (List (List ℕ) × (ℕ × ℕ))) (List ℕ) (prodBitEncoding window GraftAt) Row_foldedRegionComponentReferences)
    (handles : Program ((W × (List (List ℕ) × (ℕ × ℕ))) × List (Option ℕ)) (Option (List ℕ))
      (prodBitEncoding (prodBitEncoding window GraftAt) Index) (optionBitEncoding Row_foldedRegionComponentReferences)) :
    Program ((W × (List (List ℕ) × List (Option ℕ))) × FoldedRegionComponentRoot)
      FoldedRegionComponentRead (prodBitEncoding (prodBitEncoding window ContextRows) Roots)
      foldedRegionComponentReadBits := by
  let context := projectFirst (prodBitEncoding window ContextRows) Roots
  let chosen := projectSecond (prodBitEncoding window ContextRows) Roots
  let rim := (projectFirst window ContextRows).comp context
  let after := (projectSecond window ContextRows).comp context
  let rows := (projectFirst Rotations Index).comp after
  let read := (projectSecond Rotations Index).comp after
  let readRoot := readFoldedComponentStartProgram.comp chosen
  let body := rim.fanout (rows.fanout readRoot)
  exact chosen.fanout ((grafts.comp body).fanout ((sites.comp body).fanout
    (handles.comp (body.fanout read))))

/-- Compile the original grafts and resolve their old coefficients
on the shared measured temporary index. -/
def foldedRegionComponentReadProgram :
    Program (FoldedRegionComponentContext × FoldedRegionComponentRoot) FoldedRegionComponentRead
      (prodBitEncoding foldedRegionComponentContextBits Roots) foldedRegionComponentReadBits :=
  componentReadProgram rationalRimBodyGraftsProgram measuredOwnerSitesProgram foldedIndexedCoefficientOwnersProgram

/-- Reading a region component returns the root, the rim body grafts, the measured owner sites, and
    the indexed coefficient owners of its component body. -/
theorem foldedRegionComponentReadProgram_run (context : FoldedRegionComponentContext)
    (root : FoldedRegionComponentRoot) :
    let body := foldedRegionComponentBody context root
    foldedRegionComponentReadProgram.run (context,root) = (root,rationalRimBodyGraftsProgram.run body,
      measuredOwnerSitesProgram.run body,foldedIndexedCoefficientOwnersProgram.run (body,context.2.2)) := by
  simp only [foldedRegionComponentReadProgram,componentReadProgram,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,readFoldedComponentStartProgram_run,foldedRegionComponentBody]

abbrev Marked_foldedRegionComponentReferences := markedBodyIncidenceCode.toFinEncoding

def componentReadFromMarksProgram :
    Program ((MarkedBodyIncidence × (List (List ℕ) × List (Option ℕ))) × FoldedRegionComponentRoot)
      FoldedRegionComponentRead (prodBitEncoding (prodBitEncoding Marked_foldedRegionComponentReferences ContextRows) Roots)
      foldedRegionComponentReadBits :=
  componentReadProgram markedBodyGraftsProgram markedOwnerSitesProgram foldedMarkedIndexedCoefficientOwnersProgram

set_option maxHeartbeats 1400000 in
private theorem componentReadFromMarksProgram_atRational (context : FoldedRegionComponentContext)
    (root : FoldedRegionComponentRoot) :
    componentReadFromMarksProgram.run ((rationalRimBodyIncidenceProgram.run context.1,context.2),root) =
      foldedRegionComponentReadProgram.run (context,root) := by
  rw [foldedRegionComponentReadProgram_run]
  simp only [componentReadFromMarksProgram,componentReadProgram,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,readFoldedComponentStartProgram_run,foldedRegionComponentBody]
  exact congrArg (fun handles =>
    (root,rationalRimBodyGraftsProgram.run (context.1,context.2.1,root.2),
      measuredOwnerSitesProgram.run (context.1,context.2.1,root.2),handles))
    (foldedMarkedIndexedCoefficientOwnersProgram_atRational (context.1,context.2.1,root.2) context.2.2)

def closedComponentRootProgram :
    Program (List (List ℕ) × ℕ) FoldedRegionComponentRoot (prodBitEncoding Rotations Src_foldedRegionComponentReferences.toFinEncoding) Roots := by
  let first := projectFirst Rotations Src_foldedRegionComponentReferences.toFinEncoding
  let last := projectSecond Rotations Src_foldedRegionComponentReferences.toFinEncoding
  have rows := (FP.ofLocalProgram first).transportOutput (ec := SRot) (fun _ => rfl)
  have site := (FP.ofLocalProgram last).transportOutput (ec := Src_foldedRegionComponentReferences) (fun _ => rfl)
  have row := (rows.pair site).comp (PlanarHom.FisherCodeMachines.fp_getD SL [])
  have anchor := row.comp (ListDecompositionMachines.fp_headD Src_foldedRegionComponentReferences 0)
  exact (site.pair (site.pair anchor)).toLocalProgram Roots (fun _ => rfl)

private theorem closedComponentRootProgram_run (rows : List (List ℕ)) (site : ℕ) :
    closedComponentRootProgram.run (rows,site) = (site,site,(rows.getD site []).headD 0) := rfl

def ownerPlanProgram {W Region : Type}
    {window : SymPlGH.BitEncoding W} {regionBits : SymPlGH.BitEncoding Region}
    (rim : Program Region W regionBits window)
    (roots : Program Region (List FoldedRegionComponentRoot × (List ℕ × List BodyEdit)) regionBits RootPlan)
    (read : Program ((W × (List (List ℕ) × List (Option ℕ))) × FoldedRegionComponentRoot)
      FoldedRegionComponentRead (prodBitEncoding (prodBitEncoding window ContextRows) Roots)
      foldedRegionComponentReadBits) :
    Program (Region × (List (List ℕ) × List (Option ℕ))) FoldedRegionOwnerPlan
      (prodBitEncoding regionBits ContextRows) foldedRegionOwnerPlanBits := by
  let region := projectFirst regionBits ContextRows
  let rows := projectSecond regionBits ContextRows
  let context := (rim.comp region).fanout rows
  let layout := roots.comp region
  let openRoots := (projectFirst RootRow (prodBitEncoding SL.toFinEncoding Edits_foldedRegionComponentReferences.toFinEncoding)).comp layout
  let after := (projectSecond RootRow (prodBitEncoding SL.toFinEncoding Edits_foldedRegionComponentReferences.toFinEncoding)).comp layout
  let keys := (PlanarHom.LocalListRecode.localProgram Src_foldedRegionComponentReferences).comp
    ((projectFirst SL.toFinEncoding Edits_foldedRegionComponentReferences.toFinEncoding).comp after)
  let archive := (projectFirst Rotations Index).comp rows
  let closedRoots := (retainedWordRow closedComponentRootProgram).comp (archive.fanout keys)
  let opened := (retainedWordRow read).comp (context.fanout openRoots)
  let closed := (retainedWordRow read).comp (context.fanout closedRoots)
  let edits := (projectSecond SL.toFinEncoding Edits_foldedRegionComponentReferences.toFinEncoding).comp after
  exact opened.fanout (closed.fanout edits)

private theorem ownerPlanProgram_run {W Region : Type}
    {window : SymPlGH.BitEncoding W} {regionBits : SymPlGH.BitEncoding Region}
    (rim : Program Region W regionBits window)
    (roots : Program Region (List FoldedRegionComponentRoot × (List ℕ × List BodyEdit)) regionBits RootPlan)
    (read : Program ((W × (List (List ℕ) × List (Option ℕ))) × FoldedRegionComponentRoot)
      FoldedRegionComponentRead (prodBitEncoding (prodBitEncoding window ContextRows) Roots)
      foldedRegionComponentReadBits)
    (input : Region × (List (List ℕ) × List (Option ℕ))) :
    let layout := roots.run input.1
    let records := fun r => read.run ((rim.run input.1,input.2),r)
    (ownerPlanProgram rim roots read).run input = (layout.1.map records,
      layout.2.1.map (fun i => records (i,i,(input.2.1.getD i []).headD 0)),layout.2.2) := by
  simp only [ownerPlanProgram,Program.comp_run,Program.fanout_run,projectFirst_run,
    projectSecond_run,retainedWordRow_run,PlanarHom.LocalListRecode.localProgram_run,
    closedComponentRootProgram_run,List.map_map,Function.comp_def]

/-- Compile each rooted component and the exact insertion schedule of
the measured rational cut. -/
def foldedRegionOwnerPlanProgram :
    Program FoldedRegionOwnerInput FoldedRegionOwnerPlan foldedRegionOwnerInputBits foldedRegionOwnerPlanBits :=
  ownerPlanProgram (projectFirst Rim_foldedRegionComponentReferences (Src_foldedRegionComponentReferences.prod Src_foldedRegionComponentReferences).list.toFinEncoding)
    foldedRegionComponentRootsProgram foldedRegionComponentReadProgram

/-- The owner plan program reads each component of the folded body in its shared context. -/
theorem foldedRegionOwnerPlanProgram_run (input : FoldedRegionOwnerInput) :
    let layout := foldedRegionComponentRootsProgram.run input.1
    let context : FoldedRegionComponentContext := (input.1.1,input.2)
    let records := fun r => foldedRegionComponentReadProgram.run (context,r)
    foldedRegionOwnerPlanProgram.run input = (layout.1.map records,
      layout.2.1.map (fun i => records (i,i,(input.2.1.getD i []).headD 0)),layout.2.2) :=
  ownerPlanProgram_run _ _ _ input

/-- The input of the region owner rows. -/
abbrev FoldedRegionOwnerRowsInput :=
  FoldedRegionRimRows × (List (List ℕ) × List (Option ℕ))

/-- The bit encoding of `FoldedRegionOwnerRowsInput`, as pairs of `foldedRegionRimRowsBits` and
    `ContextRows`. -/
abbrev foldedRegionOwnerRowsInputBits : SymPlGH.BitEncoding FoldedRegionOwnerRowsInput :=
  prodBitEncoding foldedRegionRimRowsBits ContextRows

/-- Compile the original rooted components and the insertion schedule
from numbered cut rows and the current coefficient index. -/
def foldedRegionOwnerPlanFromRowsProgram :
    Program FoldedRegionOwnerRowsInput FoldedRegionOwnerPlan
      foldedRegionOwnerRowsInputBits foldedRegionOwnerPlanBits :=
  ownerPlanProgram (projectFirst Marked_foldedRegionComponentReferences (prodBitEncoding (listBitEncoding boolBitEncoding)
    (Src_foldedRegionComponentReferences.prod Src_foldedRegionComponentReferences).list.toFinEncoding)) foldedRegionComponentRootsFromRowsProgram componentReadFromMarksProgram

/-- The owner plan computed from the rim rows of the input agrees with the owner plan program on
    the input. -/
theorem foldedRegionOwnerPlanFromRowsProgram_atRational (input : FoldedRegionOwnerInput) :
    foldedRegionOwnerPlanFromRowsProgram.run (foldedRegionRimRowsProgram.run input.1,input.2) =
      foldedRegionOwnerPlanProgram.run input := by
  rcases input with ⟨⟨rim,tails⟩,rotations,index⟩
  rw [foldedRegionOwnerPlanFromRowsProgram,ownerPlanProgram_run,foldedRegionOwnerPlanProgram_run]
  dsimp only
  rw [foldedRegionComponentRootsFromRowsProgram_atRational]
  simp only [foldedRegionRimRowsProgram_run,projectFirst_run]
  have reads (root : FoldedRegionComponentRoot) := componentReadFromMarksProgram_atRational
    (rim,rotations,index) root
  simp only [reads]

end SymPlGH.Record
