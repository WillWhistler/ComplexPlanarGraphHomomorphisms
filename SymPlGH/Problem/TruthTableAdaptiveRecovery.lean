module

public import SymPlGH.Problem.TruthTableAdaptiveNext
public import SymPlGH.Bridge.EncodedRecoveryProgram
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# A truth-table GH recovery as one adaptive round

The adaptive history parser supplies framed fixed-field answer batches.
The first batch is selected by a physical framed-list machine, recoded to
the public value word, and sent to the original truth-table recovery TM2.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open PlanarHom.Complexity

variable {q : ℕ} (P : Presentation q)
variable {source : List Bool → ℕ}

/-- The recovery of a truth-table reduction from the answers to its single round. -/
def truthTableRecover
    (initial : TruthTableReduction
      encodePlaneGraphInput (encodeValue P.field)
      (value P) source)
    (pair : List Bool × List (List P.field.K)) : ℕ :=
  initial.recover (pair.1, pair.2.headD [])

private noncomputable def ghFirstAnswerBatch
    (F : ExactFieldPresentation) :
    Program (List (List F.K)) (List F.K)
      (listBitEncoding (listBitEncoding
        (numberFieldEncoding F.planarHomBasis).toFinEncoding))
      (listBitEncoding
        (numberFieldEncoding F.planarHomBasis).toFinEncoding) := by
  let valueBits := (numberFieldEncoding F.planarHomBasis).toFinEncoding
  let batchBits := listBitEncoding valueBits
  let historyBits := listBitEncoding batchBits
  let address :=
    (constant historyBits natBitEncoding 0).fanout
      (Program.identity historyBits)
  exact (selectFramedListGetD batchBits []).comp address

private theorem ghFirstAnswerBatch_run
    (F : ExactFieldPresentation) (batches : List (List F.K)) :
    (ghFirstAnswerBatch F).run batches = batches.headD [] := by
  change batches[0]?.getD [] = batches.headD []
  cases batches <;> rfl

private noncomputable def ghTruthTableRecoveryCore
    (initial : TruthTableReduction
      encodePlaneGraphInput (encodeValue P.field)
      (value P) source) :
    Program (List Bool × List (List P.field.K)) ℕ
      (prodBitEncoding bitstringEncoding
        (listBitEncoding (listBitEncoding
          (numberFieldEncoding P.field.planarHomBasis).toFinEncoding)))
      (bitizedEncoding SymPlGH.Statement.encodeNat
        SymPlGH.Statement.encodeNat_injective) := by
  let F := P.field
  let Q := F.toValueCodecPresentation
  let fieldBits := (numberFieldEncoding F.planarHomBasis).toFinEncoding
  let historyBits := listBitEncoding (listBitEncoding fieldBits)
  let batchBits := listBitEncoding fieldBits
  let publicBits := valueBitEncoding Q
  let selected := (ghFirstAnswerBatch F).mapSecond bitstringEncoding
  let recoded := ((mapFramedList (ghFieldAnswerToPublic F)).mapSecond
    bitstringEncoding).comp selected
  let sourceRecoded := (ghSourceBitsToStatement.mapFirst
    (listBitEncoding publicBits)).comp recoded
  have hvalue : SymPlGH.Statement.encodeValue Q = encodeValue F := by
    funext value
    exact F.toValueCodecPresentation_encodeValue value
  have hinput :
      (SymPlGH.Statement.encodePair
        SymPlGH.Statement.encodeBits
        (SymPlGH.Statement.encodeList
          (SymPlGH.Statement.encodeValue Q))) =
      PlanarCounting.Statement.encodeRecoveryInput (encodeValue F) := by
    rw [hvalue]
    rfl
  have houtput : SymPlGH.Statement.encodeNat = encodeNat := rfl
  have hrecover : Nonempty (Turing.TM2ComputableInPolyTime
      (SymPlGH.Statement.encodePair
        SymPlGH.Statement.encodeBits
        (SymPlGH.Statement.encodeList
          (SymPlGH.Statement.encodeValue Q)))
      SymPlGH.Statement.encodeNat initial.recover) := by
    rw [hinput, houtput]
    exact initial.recoveryPolynomialTime
  let core := publicRecoveryProgram
    SymPlGH.Statement.encodeBits
    (SymPlGH.Statement.encodeValue Q)
    SymPlGH.Statement.encodeNat
    SymPlGH.Statement.encodeBits_injective
    (SymPlGH.Statement.encodeValue_injective Q)
    (SymPlGH.Statement.encodeValueList_injective Q)
    SymPlGH.Statement.encodeNat_injective
    initial.recover hrecover
  exact core.comp sourceRecoded

private theorem ghTruthTableRecoveryCore_run
    (initial : TruthTableReduction
      encodePlaneGraphInput (encodeValue P.field)
      (value P) source)
    (pair : List Bool × List (List P.field.K)) :
    (ghTruthTableRecoveryCore P initial).run pair =
      truthTableRecover P initial pair := by
  change initial.recover
    ((ghSourceBitsToStatement).run pair.1,
      ((ghFirstAnswerBatch P.field).run pair.2).map
        (ghFieldAnswerToPublic P.field).run) =
      initial.recover (pair.1, pair.2.headD [])
  have hmap : (pair.2.headD []).map
      (ghFieldAnswerToPublic P.field).run = pair.2.headD [] := by
    have hf : (ghFieldAnswerToPublic P.field).run = id := by
      funext value
      exact ghFieldAnswerToPublic_run P.field value
    rw [hf]
    simp
  simp only [ghFirstAnswerBatch_run,
    ghSourceBitsToStatement_run, hmap]

/-- The one-round recovery function has a standard public adaptive TM2. -/
theorem TruthTableReduction.ghAdaptiveRecovery_polytime
    (initial : TruthTableReduction
      encodePlaneGraphInput (encodeValue P.field)
      (value P) source) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodeAdaptiveInput (encodeValue P.field))
      encodeNat (truthTableRecover P initial)) := by
  have hinput := adaptivePublicGHInput_to_framed_polytime P.field
  have hcore := TM2OutputSize.comp_polytime_witnesses
    hinput (ghTruthTableRecoveryCore P initial).polytime
  have hpublic := TM2OutputSize.comp_polytime_witnesses hcore
    ⟨AlphabetDecodeMachine.unbitizeAnyWitness
      SymPlGH.Statement.encodeNat⟩
  have hrun : (ghTruthTableRecoveryCore P initial).run =
      truthTableRecover P initial := by
    funext pair
    exact ghTruthTableRecoveryCore_run P initial pair
  have hfun : (id ∘ (ghTruthTableRecoveryCore P initial).run ∘ id) =
      truthTableRecover P initial := by
    funext pair
    simp only [Function.comp_apply, id_eq, hrun]
  rw [hfun] at hpublic
  obtain ⟨machine⟩ := hpublic
  refine ⟨{ machine with outputsFun := ?_ }⟩
  intro pair
  have hnat : SymPlGH.Statement.encodeNat
      (truthTableRecover P initial pair) =
      encodeNat (truthTableRecover P initial pair) := rfl
  simpa only [hnat] using machine.outputsFun pair

end SymPlGH.GHStatement
