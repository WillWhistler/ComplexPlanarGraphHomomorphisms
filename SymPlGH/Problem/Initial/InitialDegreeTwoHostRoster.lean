module

public import SymPlGH.Problem.Initial.InitialDegreeTwoHostWord
public import SymPlGH.Problem.Initial.InitialDecoderWordTable
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.SumInject

/-!
# The first host roster with its transported field fringe

The selected host keeps the retained sockets in successor order
and names the original field word once before the surviving corner.
All other host rows retain their original entries and relative order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted

/-- A host socket carries its original pair of rail names. A
fringe carries the handle of its original old packet word. -/
abbrev DegreeTwoHostSlot := CheckerboardSocketPair ⊕ ℕ

abbrev Socket_initialDegreeTwoHostRoster := checkerboardSocketPairBits
abbrev Row_initialDegreeTwoHostRoster := listBitEncoding Socket_initialDegreeTwoHostRoster
abbrev Rows_initialDegreeTwoHostRoster := listBitEncoding Row_initialDegreeTwoHostRoster
abbrev N_initialDegreeTwoHostRoster := natBitEncoding
abbrev InitialDegreeTwoHostRoster.Slot := sumBitEncoding Socket_initialDegreeTwoHostRoster N_initialDegreeTwoHostRoster
open InitialDegreeTwoHostRoster
abbrev InitialDegreeTwoHostRoster.Host := listBitEncoding Slot
abbrev InitialDegreeTwoHostRoster.Hosts := listBitEncoding Host
abbrev HostEdit := prodBitEncoding Socket_initialDegreeTwoHostRoster Host

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)

abbrev Input_initialDegreeTwoHostRoster := FieldedNonzeroConnectedInput D.residuePalette
abbrev I_initialDegreeTwoHostRoster := fieldedNonzeroConnectedInputBits D.residuePalette
private abbrev graph (x : Input_initialDegreeTwoHostRoster D) := x.val.val.val.val.graph
private abbrev source (x : Input_initialDegreeTwoHostRoster D) := publicBlockFaceMap (graph D x)

def inputHosts : Program (Input_initialDegreeTwoHostRoster D) (List (List CheckerboardSocketPair)) (I_initialDegreeTwoHostRoster D) Rows_initialDegreeTwoHostRoster := by
  let initial := fieldedCheckerboardInitialRosterProgram D.residuePalette
  let sites := listBitEncoding (checkerboardInitialRootBits D.presentation)
  let roots := prodBitEncoding sites sites
  let faces := prodBitEncoding Row_initialDegreeTwoHostRoster Rows_initialDegreeTwoHostRoster
  let owners := prodBitEncoding Row_initialDegreeTwoHostRoster faces
  let roster := (projectSecond fieldedCheckerboardInitialRowsBits (checkerboardInitialRosterBits D.presentation)).comp initial
  let originalFaces := (projectSecond Row_initialDegreeTwoHostRoster faces).comp ((projectSecond roots owners).comp roster)
  let selected := (singletonFramedList Row_initialDegreeTwoHostRoster).comp (projectFirst Row_initialDegreeTwoHostRoster Rows_initialDegreeTwoHostRoster)
  exact ((appendFramedList Row_initialDegreeTwoHostRoster).comp (selected.fanout (projectSecond Row_initialDegreeTwoHostRoster Rows_initialDegreeTwoHostRoster))).comp originalFaces

def headControl : Program (Input_initialDegreeTwoHostRoster D) CheckerboardSocketPair (I_initialDegreeTwoHostRoster D) Socket_initialDegreeTwoHostRoster :=
  let old := fieldedInitialDegreeTwoHostWordProgram D.residuePalette
  (selectFramedListGetD Socket_initialDegreeTwoHostRoster (0,(false,0),(false,0))).comp ((constant (I_initialDegreeTwoHostRoster D) N_initialDegreeTwoHostRoster 0).fanout old)

def newHost : Program (Input_initialDegreeTwoHostRoster D) (List DegreeTwoHostSlot) (I_initialDegreeTwoHostRoster D) Host := by
  let kept := (mapFramedList (sumInl Socket_initialDegreeTwoHostRoster N_initialDegreeTwoHostRoster)).comp (fieldedInitialDegreeTwoRetainedHostProgram D.residuePalette)
  let fringe := (singletonFramedList Slot).comp ((sumInr Socket_initialDegreeTwoHostRoster N_initialDegreeTwoHostRoster).comp (framedInitialDegreeTwoDecoderWordProgram D))
  exact (appendFramedList Slot).comp (fringe.fanout kept)

def updatedHost : Program ((CheckerboardSocketPair × List DegreeTwoHostSlot) × List CheckerboardSocketPair)
    (List DegreeTwoHostSlot) (prodBitEncoding HostEdit Row_initialDegreeTwoHostRoster) Host := by
  let edit := projectFirst HostEdit Row_initialDegreeTwoHostRoster
  let original := projectSecond HostEdit Row_initialDegreeTwoHostRoster
  let anchor := (projectFirst Socket_initialDegreeTwoHostRoster Host).comp edit
  let replacement := (projectSecond Socket_initialDegreeTwoHostRoster Host).comp edit
  let owns := (rootWordHasPortProgram Socket_initialDegreeTwoHostRoster).comp (anchor.fanout original)
  exact (selectByBool Host).comp (owns.fanout (replacement.fanout ((mapFramedList (sumInl Socket_initialDegreeTwoHostRoster N_initialDegreeTwoHostRoster)).comp original)))

/-- Emit the host roster of the first degree-two edit. Replace
the selected row in place, including when it is the designated
first host, and use the old handle of the transported field word. -/
def framedInitialDegreeTwoHostRosterProgram : Program (Input_initialDegreeTwoHostRoster D) (List (List DegreeTwoHostSlot)) (I_initialDegreeTwoHostRoster D) Hosts :=
  (retainedWordRow updatedHost).comp (((headControl D).fanout (newHost D)).fanout (inputHosts D))

attribute [local irreducible] publicBoundaryDiscMap fieldedInitialDegreeTwoHostWordProgram
  framedInitialDegreeTwoHostRosterProgram framedInitialDegreeTwoDecoderWordProgram
  fieldedCheckerboardInitialRosterProgram fieldedInitialCheckerboardStepProgram
  degreeTwoStepRootCutsProgram degreeTwoStepAnchorProgram

end SymPlGH.Record
