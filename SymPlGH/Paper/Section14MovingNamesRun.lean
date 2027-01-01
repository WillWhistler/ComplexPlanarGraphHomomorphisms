module

public import SymPlGH.Paper.Section14MovingNamesExpansion
public import SymPlGH.Paper.Section14MovingNamesOp
public import SymPlGH.Paper.Section14DecorationsConcrete
public import SymPlGH.Paper.Section14RecordPlusDatumProgramsTables
public import SymPlGH.Paper.Section14RecordPlusPrintedConcrete
public import SymPlGH.Paper.Section14RecordPlusDecoRunSearchLabels
public import SymPlGH.Paper.Section14RecordPlusDatumMembers
public import SymPlGH.Paper.Section14MovingNamesClause
/-!
# Lemma 14.54 at the records of the run of Lemma 14.23 (Section 14.10)

At the matrix of an even datum, the construction of Lemma 14.23 (`Section14Concrete`) runs from the entrance through
the moves to a closed record `r`. Its expansion `D⁺` closes: the compressed text of `r` expands to a closed expression
`E` (`Record.plusWith_closes`). At this text (`lemma_14_54_concrete`):

* **(ML1)** the set `Inv` (`plusInv`) is preserved by every Mal'tsev operation preserving the supports of the family of
  the labelled frame of the expansion, and the grouped frame printer, a polynomial-time program, prints a witness set
  of `Inv` from the tokens of the text and its word program;
* the table `F` of `D⁺` vanishes outside `Inv`;
* **(ML2)–(ML5)** hold at the permitted lists of every coupon of the expansion at every class
  (`plus_ML2_permitted`, `plus_ML2`, `plus_ML2_inv`, `plus_ML3`, `plus_ML4`, `plus_ML5`), so at the leaves of `r`;
* **(ML3), "in particular"** (`Lemma1454WordsAt`, `pairWord_ML3`): the list of every band (the list of a disc), the
  bijections `a_o`, `b₁`, `b₂`, `b` of Lemma 14.47 and the bijection of every labelled leaf of the program are fixed
  words in the leaves of the root (`lemma_14_54_words`); at every point of `Inv` such a word is a free word of the lists
  of the layout, and its labels at a start or a fixed number commute with `φ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.MovingNames

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations SymPlGH.Evaluation.Summation
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))

/-- The word program of the expansion of a record. -/
abbrev runWs (Cp : FramedCyclicPresentation D period') (r : Record) : WordProgram :=
  (Record.plusWith (concreteCat X) (Record.runStarts (concreteCat X) (recordKit X Cp.tagPeriod) r)
    (recordKit X Cp.tagPeriod) r).1

/-- The compressed text of the expansion of a record. -/
abbrev runText (Cp : FramedCyclicPresentation D period') (r : Record) :
    CExpr (plusRD X (routeTyping X) (concExtra X)).signature :=
  (Record.plusWith (concreteCat X) (Record.runStarts (concreteCat X) (recordKit X Cp.tagPeriod) r)
    (recordKit X Cp.tagPeriod) r).2

/-- **The conclusions of Lemma 14.54 (ML1) at the expansion of a record** whose text closes, with the table `F`
vanishing outside `Inv`. -/
def Lemma1454At (Cp : FramedCyclicPresentation D period') (r : Record) : Prop :=
  ∃ (E : OExpr (plusRD X (routeTyping X) (concExtra X)).signature [] []) (ps : List ℕ)
    (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
      some (⟨[], [], E⟩, ps)),
    (∀ {q' : ℕ} (hq : (plusTDatum X (routeTyping X) (concExtra X)).slotWidth ≤ q')
      (op : Fin q' → Fin q' → Fin q' → Fin q'), IsMalTsev op → PlusFamilyOp X (routeTyping X) (concExtra X) hq op →
      ∀ words : List GroupWordNode,
        PreservesRelation op (plusInv hq (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words) ∧
        SymPlGH.Record.RecordFrameFor (plusInv hq (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words)
          ((textFrameP (plusTD_laws X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔) (plusML X (routeTyping X) (concExtra X))
            (plusX X (routeTyping X) (concExtra X)) (datumLetterOfP X) (datumLetterOfP_run X) hq
            (routeMat (plusCore X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
              (starRingEnd (routeLetters X).K.K))
            (plusTwist X (routeTyping X) (concExtra X)) (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a)
            (fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X) (rangeSection (routeLetters X).K)
              (starRingEnd (routeLetters X).K.K) (routePerm X) l a)
            ⟨0, lt_of_lt_of_le (plusTD_slotWidth_pos X (routeTyping X) (concExtra X)) hq⟩ op).run
            ((runText X Cp r).tokens, runWs X Cp r))) ∧
    ∀ {q' : ℕ} (hq : (plusTDatum X (routeTyping X) (concExtra X)).slotWidth ≤ q') (words : List GroupWordNode)
      (z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) hq E
        (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE) j) → Fin q'),
      blockRecord ((𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) hq E
          (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE))
        (fun j => (RecordCodeLegs.ofSlots (plusTDatum X (routeTyping X) (concExtra X)) hq
          (plusTD_laws X (routeTyping X) (concExtra X))).kindBlocks
          (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
          ((𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE j)).kindIndex)
        (marginal (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE)
          (Expr.tupleRecord (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
            (plusRecord X (routeTyping X) (concExtra X) E))) z ≠ 0 →
      plusInv hq (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words z

/-- **Lemma 14.54 (ML1) at every closed record of the run of Lemma 14.23**, at the matrix of the datum: the text of the
expansion closes, `Inv` is preserved and has a witness set printed in polynomial time, and the table `F` vanishes
outside `Inv`. -/
theorem lemma_14_54_concrete (S : Section14Concrete X Cp) {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) : Lemma1454At X Cp r := by
  obtain ⟨-, -, -, -, hinv, hplus, -, -, hlt, hs, ht⟩ := S.pieces.outcome_spec h
  have hl := plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) r.program
  have hold := plusCatalogue_oldWords X (routeBlocks X) (routeBanks X) r.program
  obtain ⟨E, ps, hE⟩ := Record.plusWith_closes (concreteCat X)
    (Record.runStarts (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) r hl hold hinv.typed
    hplus.covered hlt ⟨hs, ht⟩
  refine ⟨E, ps, hE, fun hq op hmal hop words => ⟨plusInv_preserved hq _ _ hE hmal hop words,
    plusInv_frameFor hq _ _ hE _ _ _ hmal hop words⟩, fun hq words z hz => plusRecord_support_subset hq _ _ hE words z hz⟩

open SymPlGH.Complexity SymPlGH.Complexity.Structured in
/-- **The witness set of `Inv` is computed in polynomial time from the input** (Lemma 14.54 (ML1)): one program on
the inputs prints, at every input whose run ends at a closed record `r`, the witness set of `Inv` that the grouped
frame printer prints from the text of the expansion of `r` and its word program. -/
theorem lemma_14_54_frameProgram (S : Section14Concrete X Cp) {q' : ℕ}
    (hq : (plusTDatum X (routeTyping X) (concExtra X)).slotWidth ≤ q') (op : Fin q' → Fin q' → Fin q' → Fin q') :
    ∃ prog : Program (Input D) (SymPlGH.Record.RecordFrameCode q') (InputBits D)
        (SymPlGH.Record.recordFrameCodeBits q'),
      ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
        prog.run x = (textFrameP (plusTD_laws X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔)
          (plusML X (routeTyping X) (concExtra X)) (plusX X (routeTyping X) (concExtra X)) (datumLetterOfP X)
          (datumLetterOfP_run X) hq
          (routeMat (plusCore X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
            (starRingEnd (routeLetters X).K.K))
          (plusTwist X (routeTyping X) (concExtra X)) (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a)
          (fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X) (rangeSection (routeLetters X).K)
            (starRingEnd (routeLetters X).K.K) (routePerm X) l a)
          ⟨0, lt_of_lt_of_le (plusTD_slotWidth_pos X (routeTyping X) (concExtra X)) hq⟩ op).run
          ((runText X Cp r).tokens, runWs X Cp r) := by
  obtain ⟨exprDecoP, hed⟩ := S.exists_exprDecoP_plusP0R
  obtain ⟨outP, houtP⟩ := S.pieces.runOutcomeProgram
  let blank : Record := ⟨⟨0, [], [], [], [], []⟩, [], [], [], [], [], [], 0⟩
  let recP := (projectFirst recordData natBitEncoding).comp
    ((optionGetD (prodBitEncoding recordData natBitEncoding) (blank, 0)).comp outP)
  let wsP := (plusWsRP (concreteCat X) (datumWlP X)).comp recP
  let tokP := (EvenProg.tokensP (R := plusRD X (routeTyping X) (concExtra X))).comp
    ((projectFirst compressBits decoProgramBits).comp exprDecoP)
  refine ⟨(textFrameP (plusTD_laws X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔)
          (plusML X (routeTyping X) (concExtra X)) (plusX X (routeTyping X) (concExtra X)) (datumLetterOfP X)
          (datumLetterOfP_run X) hq
          (routeMat (plusCore X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
            (starRingEnd (routeLetters X).K.K))
          (plusTwist X (routeTyping X) (concExtra X)) (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a)
          (fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X) (rangeSection (routeLetters X).K)
            (starRingEnd (routeLetters X).K.K) (routePerm X) l a)
          ⟨0, lt_of_lt_of_le (plusTD_slotWidth_pos X (routeTyping X) (concExtra X)) hq⟩ op).comp
      (tokP.fanout wsP), fun x r root hout => ?_⟩
  have hr : recP.run x = r := by
    simp [recP, Program.comp_run, optionGetD_run, houtP, hout, projectFirst_run]
  have hws : wsP.run x = runWs X Cp r := by
    simp only [wsP, Program.comp_run, hr]
    exact plusWsRP_run (concreteCat X) (routeBlocks X).wl (datumWlP X) r
      (Section14Concrete.flatLetterP_run (X := X)) (S.flat_eq r.program)
  have htok : tokP.run x = (runText X Cp r).tokens := by
    rw [Program.comp_run, EvenProg.tokensP_run]
    show ((projectFirst compressBits decoProgramBits).run (exprDecoP.run x)).tokens = _
    rw [hed x r root hout, projectFirst_run]
    rfl
  simp only [Program.comp_run, Program.fanout_run, htok, hws]

/-- **The conclusions of Lemma 14.54 (ML1) at the expansion of a record, at an operation `op` on the slots**: `op` is a
Mal'tsev operation preserving the supports of the family of the labelled frame; the text of the expansion closes; its
set `Inv` is preserved by `op` and has the witness set printed by the grouped frame printer. -/
def Lemma1454AtOp (Cp : FramedCyclicPresentation D period') (r : Record)
    (op : Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth →
      Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth →
      Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth →
      Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth) : Prop :=
  IsMalTsev op ∧ PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) op ∧
    ∃ (E : OExpr (plusRD X (routeTyping X) (concExtra X)).signature [] []) (ps : List ℕ)
      (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
        some (⟨[], [], E⟩, ps)),
      ∀ words : List GroupWordNode,
        PreservesRelation op (plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words) ∧
        SymPlGH.Record.RecordFrameFor
          (plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words)
          ((textFrameP (plusTD_laws X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔) (plusML X (routeTyping X) (concExtra X))
            (plusX X (routeTyping X) (concExtra X)) (datumLetterOfP X) (datumLetterOfP_run X) (le_refl _)
            (routeMat (plusCore X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
              (starRingEnd (routeLetters X).K.K))
            (plusTwist X (routeTyping X) (concExtra X)) (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a)
            (fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X) (rangeSection (routeLetters X).K)
              (starRingEnd (routeLetters X).K.K) (routePerm X) l a)
            ⟨0, lt_of_lt_of_le (plusTD_slotWidth_pos X (routeTyping X) (concExtra X)) (le_refl _)⟩ op).run
            ((runText X Cp r).tokens, runWs X Cp r))

/-- **Lemma 14.54 (ML1) at a closed record, at the operation of the expansion obtained from the coupon fact.** -/
theorem lemma_14_54_record (S : Section14Concrete X Cp) (Cp₀ : FramedCyclicPresentation D period)
    (finite : Cp₀.HasFiniteRawType) (hcoupon : PlusTDCouponsMemT X (routeTyping X) (concExtra X)) {x : Input D}
    {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root)) :
    Lemma1454AtOp X Cp r (plusOp X (routeTyping X) (concExtra X) Cp₀ finite hcoupon) := by
  obtain ⟨hmal, hop⟩ := plusOp_spec X (routeTyping X) (concExtra X) Cp₀ finite hcoupon
  obtain ⟨E, ps, hE, h1, -⟩ := lemma_14_54_concrete X S h
  exact ⟨hmal, hop, E, ps, hE, fun words => h1 (le_refl _) _ hmal hop words⟩

/-- **The operation `φ` of the expansion** (Section 14.10, 'Permitted lists'; Lemma 12.1(b) at the family of
Lemma 14.35): at a cyclic presentation of finite raw type, a Mal'tsev operation preserving the supports of all members of
the family of the labelled frame of `D⁺`, every coupon of `D⁺` being zero or a bank member. -/
def plusOpRun (Cp₀ : FramedCyclicPresentation D period) (finite : Cp₀.HasFiniteRawType) :
    Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth →
      Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth →
      Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth →
      Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth :=
  plusOp X (routeTyping X) (concExtra X) Cp₀ finite (plusTD_couponsMem X (routeBlocks X) (routeBanks X))

attribute [local instance] Classical.propDecidable in
/-- **A word in the leaves of the root at a point of `Inv`** (Lemma 14.54 (ML3)): at every point `z` of `Inv` decoding
into `cz`, the value of `F` at the decoded tuple carries the global slot of every frame slot `x` to the global slot of
the image of `x` under the free word `W` of the lists of the layout that `z` reads; and the label of the image of a
start or a fixed number under `W` commutes with every Mal'tsev operation preserving the supports of the family of the
labelled frame. -/
def WordOnInv (Cp : FramedCyclicPresentation D period') (r : Record)
    {E : OExpr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
      some (⟨[], [], E⟩, ps)) (words : List GroupWordNode)
    (F : List (Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))) →
      (plusTDatum X (routeTyping X) (concExtra X)).Perms ⋊[actHom (concHτ X).act (concHτ X).mul]
        Equiv.Perm (ClassVariant D DL DR C)) (W : FreeGroup ℕ) : Prop :=
  (∀ (z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
        (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE) j) →
        Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth)
      (cz : Fin ps.length → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))),
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words z →
      Decodes ((𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
          (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE))
        (fun j => (RecordCodeLegs.ofSlots (plusTDatum X (routeTyping X) (concExtra X)) (le_refl _)
          (plusTD_laws X (routeTyping X) (concExtra X))).kindBlocks
          (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
          ((𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE j)).kindIndex)
        cz z →
      ∀ x, (plusTDatum X (routeTyping X) (concExtra X)).sortFrameSlot (le_refl _) Finset.univ
          (FreeGroup.lift ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words).leafOf
            ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words).decodedLists z))
            W x) =
        listHom (concHτ X).act (concHτ X).mul (F (List.ofFn cz))
          ((plusTDatum X (routeTyping X) (concExtra X)).sortFrameSlot (le_refl _) Finset.univ x)) ∧
  ∀ (op : Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth →
      Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth →
      Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth →
      Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth),
    IsMalTsev op → PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) op →
    ∀ s dflt z₁ z₂ z₃, plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words z₁ →
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words z₂ →
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words z₃ →
      (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words).freeLabel W s dflt
          (TwistLayout.combineAt op z₁ z₂ z₃) =
        op ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words).freeLabel W s dflt z₁)
          ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words).freeLabel W s dflt z₂)
          ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words).freeLabel W s dflt z₃)

attribute [local instance] Classical.propDecidable in
/-- **Lemma 14.54 (ML3) at a word in the leaves of the root**: a value of the text tuple that is a fixed word in the
leaves of the root is, at the points of `Inv`, a fixed free word of the lists of the layout, whose labels commute with
`φ`. -/
theorem pairWord_ML3 (r : Record) {E : OExpr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
      some (⟨[], [], E⟩, ps))
    {F : List (Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))) →
      (plusTDatum X (routeTyping X) (concExtra X)).Perms ⋊[actHom (concHτ X).act (concHτ X).mul]
        Equiv.Perm (ClassVariant D DL DR C)}
    (hF : PairWord (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X)
      (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) F) (words : List GroupWordNode) :
    ∃ W : FreeGroup ℕ, WordOnInv X Cp r hE words F W := by
  obtain ⟨V, hV⟩ := hF
  refine ⟨reindexFree ((𝐓𝐋𝐔).occOf E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE)) V,
    fun z cz hz hdec x => ?_, fun op hmal hop s dflt z₁ z₂ z₃ h₁ h₂ h₃ =>
      plusInv_ML3 (le_refl _) _ _ hE hmal hop words _ s dflt h₁ h₂ h₃⟩
  unfold plusInv at hz
  refine (sortFrameSlot_layout_word (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE
    (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) (plusML X (routeTyping X) (concExtra X)) (le_refl _)
    Finset.univ (plusTau X (routeTyping X) (concExtra X)) (fun _ _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _))
    (fun g => plusPi X (routeTyping X) (concExtra X) (plusOccTwist (plusX X (routeTyping X) (concExtra X))
      (runWs X Cp r) hE g))
    (fun g y => plusPi_spec X (routeTyping X) (concExtra X) _ y)
    (fun _ _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)) _ (fun _ => Finset.mem_univ _) words
    (concHτ X).one V hdec hz x).trans ?_
  exact (Equiv.congr_fun (hV (List.ofFn cz)) _).symm

/-- **Lemma 14.54 (ML3), "in particular", at a closed record and an operation `op`**: the list of every band of `D⁺`
(the list of a disc), the bijection `a_o` of every occurrence, the bijections `b₁`, `b₂`, `b` of the slots and the
bijection of every labelled leaf of the program of Lemma 14.47 are fixed words in the leaves of the root; and at every
such word the expansion closes to a text whose `Inv` carries it as a free word of the lists of the layout, with labels
commuting with `op` when `op` is a Mal'tsev operation preserving the supports of the family. -/
def Lemma1454WordsAt (Cp : FramedCyclicPresentation D period') (r : Record) : Prop :=
  (∀ i, i < (compPairs (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r)
        (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) 0).length → ∀ k,
      PairWord (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X)
        (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
        (fun y => bandPair (concHτ X) (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
          (inProgram := inPC (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X
            (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r))
          (outP := outPC (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X
            (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r))
          (X := (plusDataKit X (routeBlocks X) (routeBanks X)).X)
          (ws := Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) 1
          (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) y i k)) ∧
    (∀ Y s o, PairWord (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X)
      (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
      (fun y => (Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r).aOcc
        (Record.leafVals (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X)
          (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) y) Y s o)) ∧
    (∀ Y c ch, PairWord (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X)
      (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
      (fun y => (Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r).bSlot
        (Record.leafVals (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X)
          (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) y) Y c ch)) ∧
    (∀ Y, (Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r).progNode Y = .leaf →
      Record.LabelLeaf (Cat := concreteCat X) (K := recordKit X Cp.tagPeriod) (r := r) Y →
      PairWord (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X)
        (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
        (fun y => (Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r).wLeaf
          (Record.leafVals (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X)
            (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) y) Y)) ∧
    ∃ (E : OExpr (plusRD X (routeTyping X) (concExtra X)).signature [] []) (ps : List ℕ)
      (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
        some (⟨[], [], E⟩, ps)),
      ∀ (words : List GroupWordNode) F, PairWord (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X)
        (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) F → ∃ W, WordOnInv X Cp r hE words F W

/-- **Lemma 14.54 (ML3), "in particular", at every closed record of the run of Lemma 14.23.** -/
theorem lemma_14_54_ML3_words (S : Section14Concrete X Cp) {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) : Lemma1454WordsAt X Cp r := by
  obtain ⟨h1, h2, h3, h4⟩ := lemma_14_54_words X S h
  obtain ⟨E, ps, hE, -⟩ := lemma_14_54_concrete X S h
  exact ⟨h1, h2, h3, h4, E, ps, hE, fun words F hF => pairWord_ML3 X r hE hF words⟩

/-- **Lemma 14.54 at every closed record of the run of Lemma 14.23**, at a cyclic presentation of finite raw type,
at the operation `φ` of the expansion: `φ` is a Mal'tsev operation preserving the supports of the family of the labelled
frame; the set `Inv` of the text of the expansion of `r` is preserved by `φ` and has the witness set printed by the
grouped frame printer, which one polynomial-time program computes from the input (`lemma_14_54_frameProgram`); the table
`F` vanishes outside `Inv` (`lemma_14_54_concrete`); (ML2)–(ML5) hold at `φ` (`plus_ML2_permitted`, `plus_ML2`,
`plus_ML2_inv`, `plus_ML3`, `plus_ML4`, `plus_ML5`, `plusInv_ML3`, `plusInv_ML4` with `(plusOp_spec …).2`); and (ML3),
"in particular": the lists of the discs, the bijections `a_o`, `b₁`, `b₂`, `b` of Lemma 14.47 and the bijections of
the labelled leaves of the program are fixed words in the leaves of the root, at every point of `Inv` free words of the
lists of the layout whose labels commute with `φ` (`Lemma1454WordsAt`). -/
theorem lemma_14_54 (S : Section14Concrete X Cp) (Cp₀ : FramedCyclicPresentation D period)
    (finite : Cp₀.HasFiniteRawType) {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) :
    Lemma1454AtOp X Cp r (plusOpRun X Cp₀ finite) ∧ Lemma1454WordsAt X Cp r :=
  ⟨lemma_14_54_record X S Cp₀ finite (plusTD_couponsMem X (routeBlocks X) (routeBanks X)) h,
    lemma_14_54_ML3_words X S h⟩

end SymPlGH.Paper.MovingNames
