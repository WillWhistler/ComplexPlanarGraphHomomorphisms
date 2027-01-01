module

public import SymPlGH.Problem.Checkerboard.CheckerboardReplayOpenFoldState
public import SymPlGH.Problem.Native.NativeFoldedDecoderAttachment

/-!
# Install the selected native decoder in the open folded replay

The bank selection is used at the original surviving hub shore.
The chronological receipt records its loop and decoder addresses
so the fixed field payment can be recovered from the same bank.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Complexity.Structured SymPlGH.TwoSorted

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k l r : ℕ}
variable {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}

abbrev N_checkerboardReplayOpenFoldBank := natBitEncoding
abbrev O_checkerboardReplayOpenFoldBank := optionBitEncoding N_checkerboardReplayOpenFoldBank
abbrev Prep := checkerboardOpenFoldSuccessorOutputBits
abbrev CheckerboardReplayOpenFoldBank.Step := fieldedCheckerboardStepBits
open CheckerboardReplayOpenFoldBank
abbrev Issued_checkerboardReplayOpenFoldBank := prodBitEncoding addressedWordBits N_checkerboardReplayOpenFoldBank
local notation "State" => checkerboardReplayStateBits G k
local notation "Move" => prodBitEncoding State Step
local notation "Request" => prodBitEncoding Move O_checkerboardReplayOpenFoldBank
local notation "Reply" => optionBitEncoding State
local notation "Context" => prodBitEncoding Prep Request

set_option maxRecDepth 2650 in
def finishOpenFoldBankProgram :
    Program (NativeFoldedDecoder.Attachment P ×
      (CheckerboardOpenFoldSuccessorOutput × ((CheckerboardReplayState G k × FieldedCheckerboardStep) × Option ℕ)))
      (Option (CheckerboardReplayState G k)) (prodBitEncoding (NativeFoldedDecoder.attachmentBits P) Context)
          Reply := by
  let A := NativeFoldedDecoder.attachmentBits P
  let attachment := projectFirst A Context
  let issued := (projectFirst Issued_checkerboardReplayOpenFoldBank _).comp attachment
  let retained := projectSecond A Context
  let prepared := (projectFirst Prep Request).comp retained
  let request := (projectSecond Prep Request).comp retained
  let move := (projectFirst Move O_checkerboardReplayOpenFoldBank).comp request
  let mounted := (checkerboardOpenFoldStateProgram (G := G) (k := k)).comp (move.fanout (prepared.fanout issued))
  let receipt := openFoldReceiptProgram.comp (retained.fanout issued)
  let bank := (checkerboardReplayOpenFoldPaymentProgram (G := G) (k := k)).comp receipt
  let updated := (mapOptionWithRetained appendReplayPaymentProgram default).comp (mounted.fanout bank)
  exact (mapOptionProgram (projectSecond State State) (default,default)).comp updated
where
  openFoldReceiptProgram :
      Program ((CheckerboardOpenFoldSuccessorOutput × ((CheckerboardReplayState G k × FieldedCheckerboardStep) ×
          Option ℕ)) ×
        (AddressedWord × ℕ)) CheckerboardReplayOpenFoldReceipt (prodBitEncoding Context Issued_checkerboardReplayOpenFoldBank)
            checkerboardReplayOpenFoldReceiptBits := by
    let result := projectFirst Context Issued_checkerboardReplayOpenFoldBank
    let prepared := (projectFirst Prep Request).comp result
    let host := (projectFirst _ _).comp prepared
    let body := (projectSecond _ _).comp host
    let words := (projectSecond _ foldedWhiteLoopWordsBits).comp body
    let handles := (projectSecond addressedWordBits (prodBitEncoding N_checkerboardReplayOpenFoldBank (prodBitEncoding N_checkerboardReplayOpenFoldBank N_checkerboardReplayOpenFoldBank))).comp words
    let loop := (projectSecond N_checkerboardReplayOpenFoldBank N_checkerboardReplayOpenFoldBank).comp ((projectSecond N_checkerboardReplayOpenFoldBank (prodBitEncoding N_checkerboardReplayOpenFoldBank N_checkerboardReplayOpenFoldBank)).comp handles)
    let decoder := (projectSecond addressedWordBits N_checkerboardReplayOpenFoldBank).comp (projectSecond Context Issued_checkerboardReplayOpenFoldBank)
    let request := (projectSecond Prep Request).comp result
    let move := (projectFirst Move O_checkerboardReplayOpenFoldBank).comp request
    let step := (projectSecond State Step).comp move
    let flags := foldedWhiteStepSlotsProgram.comp step
    let entry := (projectFirst N_checkerboardReplayOpenFoldBank (prodBitEncoding N_checkerboardReplayOpenFoldBank (prodBitEncoding N_checkerboardReplayOpenFoldBank boolBitEncoding))).comp flags
    let shore := (ofFiniteDomain boolBitEncoding boolBitEncoding Bool.not).comp (parity.comp entry)
    exact (loop.fanout decoder).fanout (shore.fanout ((projectSecond Move O_checkerboardReplayOpenFoldBank).comp request))
  appendReplayPaymentProgram :
      Program (CheckerboardReplayState G k × CheckerboardReplayPayment G k) (CheckerboardReplayState G k)
        (prodBitEncoding State (checkerboardReplayPaymentBits G k)) State := by
    let E := checkerboardReplayPaymentBits G k
    let L := listBitEncoding E
    let words := prodBitEncoding checkerboardReplayWordsBits L
    let hosts := prodBitEncoding checkerboardReplayHostsBits words
    let fixed := prodBitEncoding N_checkerboardReplayOpenFoldBank N_checkerboardReplayOpenFoldBank
    let initial := projectFirst State E
    let rest := (projectSecond fixed hosts).comp initial
    let oldWords := (projectSecond checkerboardReplayHostsBits words).comp rest
    let paid := (projectSecond checkerboardReplayWordsBits L).comp oldWords
    let add := (appendFramedList E).comp (paid.fanout ((singletonFramedList E).comp (projectSecond State E)))
    exact ((projectFirst fixed hosts).comp initial).fanout
      (((projectFirst checkerboardReplayHostsBits words).comp rest).fanout
        (((projectFirst checkerboardReplayWordsBits L).comp oldWords).fanout add))

attribute [local irreducible] checkerboardOpenFoldStateProgram foldedWhiteStepSlotsProgram

variable {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
variable {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
variable {CL : NativeUniformCodeModel R false lc embed} {CR : NativeUniformCodeModel R true rc embed}
variable (left : NativeBankShoreData CL) (right : NativeBankShoreData CR)

local notation "Attach" => NativeFoldedDecoder.attachProgram (sources := sources) (one := one) left right

set_option maxRecDepth 2700 in
def attachOpenFoldBankWithStateProgram (offset : ℕ) :
    Program (CheckerboardOpenFoldSuccessorOutput × ((CheckerboardReplayState G k × FieldedCheckerboardStep) × Option ℕ))
      (Option (CheckerboardReplayState G k)) Context Reply := by
  let attachment := NativeFoldedDecoder.attachmentBits P
  let result := projectFirst Prep Request
  let request := projectSecond Prep Request
  let step := (projectSecond State Step).comp ((projectFirst Move O_checkerboardReplayOpenFoldBank).comp request)
  let flags := foldedWhiteStepSlotsProgram.comp step
  let entry := (projectFirst N_checkerboardReplayOpenFoldBank (prodBitEncoding N_checkerboardReplayOpenFoldBank (prodBitEncoding N_checkerboardReplayOpenFoldBank boolBitEncoding))).comp flags
  let shore := (ofFiniteDomain boolBitEncoding boolBitEncoding Bool.not).comp (parity.comp entry)
  let key := shore.fanout ((projectSecond Move O_checkerboardReplayOpenFoldBank).comp request)
  let host := (projectFirst _ _).comp result
  let tape := (projectSecond _ foldedWhiteLoopWordsBits).comp ((projectSecond _ _).comp host)
  let words := (projectFirst addressedWordBits (prodBitEncoding N_checkerboardReplayOpenFoldBank (prodBitEncoding N_checkerboardReplayOpenFoldBank N_checkerboardReplayOpenFoldBank))).comp tape
  let state := (projectFirst State Step).comp ((projectFirst Move O_checkerboardReplayOpenFoldBank).comp request)
  let constantParameters := (projectFirst (prodBitEncoding N_checkerboardReplayOpenFoldBank N_checkerboardReplayOpenFoldBank) _).comp state
  let empty := (projectSecond N_checkerboardReplayOpenFoldBank N_checkerboardReplayOpenFoldBank).comp constantParameters
  let paid := (Attach offset).comp (key.fanout (words.fanout empty))
  let vacant := NativeFoldedDecoder.receipt none (NativeFoldedDecoder.emptyLeft (sources := sources) (one := one)
      left right)
  let fallback : NativeFoldedDecoder.Attachment P := (([],0),vacant.2)
  let applied := (mapOptionWithRetained (finishOpenFoldBankProgram (G := G) (k := k)) fallback).comp
    (paid.fanout (Program.identity Context))
  let selected := (mapOptionProgram (projectSecond attachment Reply) (fallback,none)).comp applied
  exact (optionGetD Reply none).comp selected

attribute [local irreducible] NativeFoldedDecoder.attachProgram finishOpenFoldBankProgram
  checkerboardOpenFoldSuccessorProgram

set_option maxRecDepth 2650 in
/-- Read the same saved host and paid decoder in one costed step,
given the gathered current's numbered bank choice. -/
def checkerboardOpenFoldBankProgram (offset : ℕ) :
    Program ((CheckerboardReplayState G k × FieldedCheckerboardStep) × Option ℕ)
      (Option (CheckerboardReplayState G k)) Request Reply := by
  let read := (checkerboardOpenFoldSuccessorProgram (G := G) (k := k)).comp (projectFirst Move O_checkerboardReplayOpenFoldBank)
  let paid := attachOpenFoldBankWithStateProgram (G := G) (k := k) (sources := sources) (one := one) left right offset
  let handled := (mapOptionWithRetained paid default).comp (read.fanout (Program.identity Request))
  let selected := (mapOptionProgram (projectSecond Prep Reply) (default,none)).comp handled
  exact (optionGetD Reply none).comp selected

end SymPlGH.Record
