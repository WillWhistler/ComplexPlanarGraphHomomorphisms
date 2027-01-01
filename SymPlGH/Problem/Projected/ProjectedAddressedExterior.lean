module

public import SymPlGH.Problem.AddressedPostorderWindow
public import SymPlGH.Problem.BlackBigon.BlackBigonProjectedArcTapes
public import SymPlGH.Problem.Projected.ProjectedHostFactorWindows
public import SymPlGH.Complexity.Structured.OptionMapWithRetained

/-!
# Write the addressed exterior of a measured cyclic cut

The same numbered windows select the resolved factors and their
local rows. A whole saved operand keeps its old address if it
fits in one selected window.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_projectedAddressedExterior := natBitEncoding
abbrev ProjectedAddressedExterior.Mark := liveHostProjectorMarkBits
open ProjectedAddressedExterior
abbrev ProjectedAddressedExterior.Marks := prodBitEncoding Mark Mark
abbrev ProjectedAddressedExterior.Token := projectedHostTokenBits
abbrev ProjectedAddressedExterior.Tape := listBitEncoding Token
abbrev Table_projectedAddressedExterior := listBitEncoding Tape
abbrev ProjectedAddressedExterior.Local := projectedHostLocalInstructionBits
abbrev Row_projectedAddressedExterior := listBitEncoding Local
abbrev ProjectedAddressedExterior.Window := projectedHostWindowBits
abbrev ProjectedAddressedExterior.Factor := prodBitEncoding Window Tape
abbrev ProjectedAddressedExterior.Factors := listBitEncoding Factor
abbrev ProjectedAddressedExterior.Arc := prodBitEncoding Factors Factors
abbrev ProjectedAddressedExterior.Bank := prodBitEncoding Table_projectedAddressedExterior Row_projectedAddressedExterior
abbrev ProjectedAddressedExterior.Source := prodBitEncoding Tape Bank
abbrev Input_projectedAddressedExterior := prodBitEncoding Marks Source

abbrev Payload_projectedAddressedExterior := ProjectedHostWindow × List ProjectedHostToken

def factorDataProgram : Program (List ProjectedHostToken) (List Payload_projectedAddressedExterior) Tape Factors :=
  let w := projectSecond Tape Window
  let item := w.fanout (projectedHostWindowProgram.comp (w.fanout (projectFirst Tape Window)))
  (retainedWordRow item).comp ((Program.identity Tape).fanout projectedHostFactorWindowsProgram)

abbrev ProjectedAddressedExterior.unitToken : ProjectedHostToken := .inl (none,[])
abbrev productToken : ProjectedHostToken := .inr (.inr ((),[]))

def factorRowProgram :
    Program ((List (List ProjectedHostToken) × List ProjectedHostLocalInstruction) × Payload_projectedAddressedExterior)
      (List ProjectedHostLocalInstruction) (prodBitEncoding Bank Factor) Row_projectedAddressedExterior :=
  let src := projectFirst Bank Factor
  let w := (projectFirst Window Tape).comp (projectSecond Bank Factor)
  let start := (projectFirst N_projectedAddressedExterior N_projectedAddressedExterior).comp w
  let stop := add.comp w
  (AddressedPostorder.windowRowProgram Token).comp
    (((projectFirst Table_projectedAddressedExterior Row_projectedAddressedExterior).comp src).fanout (((projectSecond Table_projectedAddressedExterior Row_projectedAddressedExterior).comp src).fanout (start.fanout stop)))

def productRowProgram :
    Program ((List (List ProjectedHostToken) × List ProjectedHostLocalInstruction) × List Payload_projectedAddressedExterior)
      (List ProjectedHostLocalInstruction) (prodBitEncoding Bank Factors) Row_projectedAddressedExterior :=
  let factors := projectSecond Bank Factors
  let rows := (retainedWordRow factorRowProgram).comp (Program.identity (prodBitEncoding Bank Factors))
  let point := constant (prodBitEncoding Bank Factors) Row_projectedAddressedExterior [.inl unitToken]
  let joins := (mapFramedList (constant Factor Local (.inl productToken))).comp factors
  let suffix := (appendFramedList Local).comp (point.fanout joins)
  (appendFramedList Local).comp (((flattenFramedList Local).comp rows).fanout suffix)

def measuredCutProgram :
    Program ((LiveHostProjectorMark × LiveHostProjectorMark) × List ProjectedHostToken)
      (Option (List Payload_projectedAddressedExterior × List Payload_projectedAddressedExterior)) (prodBitEncoding Marks Tape) (optionBitEncoding Arc) :=
  (projectedCyclicFactorDataProgram Factor (projectSecond Window Tape)).comp
    ((projectFirst Marks Tape).fanout (factorDataProgram.comp (projectSecond Marks Tape)))

/-- Write only the surviving exterior, using the original selected
row and its saved owner table. -/
def projectedAddressedExteriorProgram :
    Program ((LiveHostProjectorMark × LiveHostProjectorMark) ×
      (List ProjectedHostToken × (List (List ProjectedHostToken) × List ProjectedHostLocalInstruction)))
      (Option (List ProjectedHostLocalInstruction)) Input_projectedAddressedExterior (optionBitEncoding Row_projectedAddressedExterior) :=
  let source := projectSecond Marks Source
  let cut := measuredCutProgram.comp ((projectFirst Marks Source).fanout ((projectFirst Tape Bank).comp source))
  let bank := (projectSecond Tape Bank).comp source
  let product := productRowProgram.comp
    ((projectSecond Arc Bank).fanout ((projectSecond Factors Factors).comp (projectFirst Arc Bank)))
  let printed := (mapOptionWithRetained product ([],[])).comp (cut.fanout bank)
  (mapOptionProgram (projectSecond Arc Row_projectedAddressedExterior) (([],[]),[])).comp printed

end SymPlGH.Record
