module

public import SymPlGH.Problem.BlackFace.BlackFaceSiteScaleRows
public import SymPlGH.Problem.BlackFace.BlackFacePrintedArmWord
public import SymPlGH.Problem.BlackFace.BlackFaceScaleArithmetic
public import SymPlGH.Problem.BlackFace.BlackFaceNativeMarkedSiteRead
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListEnumerate

/-!
# Costed site scales from the printed marked rows

The original arm word supplies one power token per arm. Its tail
supplies the indexed split factors. The marked root is read once
even at a nullary site, with no split and no arm factor there.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Bridge SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.TwoSorted.MarkedRectangularOperator

abbrev N_blackFaceSiteScaleWriter := natBitEncoding
abbrev B_blackFaceSiteScaleWriter := boolBitEncoding
abbrev U_blackFaceSiteScaleWriter := listBitEncoding unitBitEncoding
abbrev W_blackFaceSiteScaleWriter := checkerboardMarkWordBits
abbrev BlackFaceSiteScaleWriter.S := checkerboardSiteRowBits
open BlackFaceSiteScaleWriter
abbrev C_blackFaceSiteScaleWriter := checkerboardSiteControlBits
abbrev BlackFaceSiteScaleWriter.V {d : ℕ} (F : SymPlGH.Statement.Presentation d) := valueBitEncoding F

/-- The number and word used by the supplied native root chart,
one scale for each actual split, and the two per-arm factors. -/
structure CheckerboardLocalScaleMenu {d : ℕ} (F : SymPlGH.Statement.Presentation d) where
  root : Program (ℕ × List ℕ) F.K (prodBitEncoding N_blackFaceSiteScaleWriter W_blackFaceSiteScaleWriter) (V F)
  split : Program ℕ F.K N_blackFaceSiteScaleWriter (V F)
  unitScale : F.K
  armScale : F.K

def keepArm : Program ExteriorSiteFlag Bool exteriorSiteFlagBits B_blackFaceSiteScaleWriter :=
  (ofFiniteDomain B_blackFaceSiteScaleWriter B_blackFaceSiteScaleWriter Bool.not).comp ((projectFirst B_blackFaceSiteScaleWriter N_blackFaceSiteScaleWriter).comp (projectSecond N_blackFaceSiteScaleWriter (prodBitEncoding B_blackFaceSiteScaleWriter N_blackFaceSiteScaleWriter)))

def armMarkers : Program (List ExteriorSiteFlag) (List Unit) S U_blackFaceSiteScaleWriter :=
  (mapFramedList (constant exteriorSiteFlagBits unitBitEncoding ())).comp (filterFramedList keepArm)

private theorem armMarkers_run (row : List ExteriorSiteFlag) :
    armMarkers.run row = List.replicate (checkerboardArmWord row).length () := by
  simp only [armMarkers,Program.comp_run,mapFramedList_run,filterFramedList_run]
  change (checkerboardArmWord row).map (fun _ => ()) = _
  exact List.map_const

variable {d : ℕ} {F : SymPlGH.Statement.Presentation d} (menu : CheckerboardLocalScaleMenu F)

def splitFactors : Program (List Unit) (List F.K) U_blackFaceSiteScaleWriter (listBitEncoding (V F)) :=
  (mapFramedList (menu.split.comp (projectFirst N_blackFaceSiteScaleWriter unitBitEncoding))).comp (enumerateFramedList unitBitEncoding)

private theorem splitFactors_run (word : List Unit) :
    (splitFactors menu).run word = List.ofFn (fun j : Fin word.length => menu.split.run j.val) := by
  simp only [splitFactors,Program.comp_run,mapFramedList_run,enumerateFramedList_run,List.mapIdx_eq_ofFn,List.map_ofFn]
  rfl

/-- The exact record paid by this original marked site row. -/
def checkerboardControlScaleRecord (control : CheckerboardSiteControl) : CheckerboardSiteScaleRecord F.K :=
  let m := (checkerboardArmWord control.1).length
  ((menu.root.run (m,control.2),List.ofFn (fun j : Fin (m-1) => menu.split.run j.val)),
    (List.replicate m (),menu.unitScale * menu.armScale))

/-- Write the two scale words and their declared local scalar
parameters from the actual site controls. -/
def checkerboardControlScaleProgram : Program CheckerboardSiteControl (CheckerboardSiteScaleRecord F.K)
    C_blackFaceSiteScaleWriter (checkerboardSiteScaleRecordBits F) :=
  let arms := armMarkers.comp (projectFirst S W_blackFaceSiteScaleWriter)
  let degree := (lengthFramedList unitBitEncoding).comp arms
  let root := menu.root.comp (degree.fanout (projectSecond S W_blackFaceSiteScaleWriter))
  let split := (splitFactors menu).comp ((dropFirstFramedList unitBitEncoding).comp arms)
  (root.fanout split).fanout (arms.fanout (constant C_blackFaceSiteScaleWriter (V F) (menu.unitScale * menu.armScale)))

/-- Running `checkerboardControlScaleProgram` on `control` returns `checkerboardControlScaleRecord
    menu control`. -/
@[simp] theorem checkerboardControlScaleProgram_run (control : CheckerboardSiteControl) :
    (checkerboardControlScaleProgram menu).run control = checkerboardControlScaleRecord menu control := by
  rcases control with ⟨row,marks⟩
  simp only [checkerboardControlScaleProgram,checkerboardControlScaleRecord,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,constant_run,lengthFramedList_run,dropFirstFramedList_run,
    splitFactors_run,armMarkers_run,List.length_drop,List.length_replicate]
  rfl

variable {l r : ℕ} (P : Presentation l r)
abbrev fieldCodec := P.field.toValueCodecPresentation

/-- The two printed original site families, including isolated
vertices, each receive one exact scale record. -/
def fieldedCheckerboardSiteScaleWriter (left right : CheckerboardLocalScaleMenu (fieldCodec P)) :
    Program (SeededCheckerboardInput P) (CheckerboardSiteScaleRows (fieldCodec P).K)
      (seededCheckerboardInputBits P) (checkerboardSiteScaleRowsBits (fieldCodec P)) :=
  (((mapFramedList (checkerboardControlScaleProgram left)).parallel (mapFramedList (checkerboardControlScaleProgram right))).comp
    ((fieldedCheckerboardSiteControls P).comp (projectFirst (fieldedInputBits P) N_blackFaceSiteScaleWriter))).restrictInput

end SymPlGH.Record
