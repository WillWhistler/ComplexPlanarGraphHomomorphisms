module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxRecordRailOracles
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxTurnValuesSlotLetters

/-!
# The typed letters of the turn slots of the turn oracle of the tuple at the evaluation expression (Section 14.10, Step
'decorations'; Lemma 14.37)

At an input printing the evaluation expression of a closed record at the end of the run with the decorated program of
its walk, the oracle table of the tuple being the oracle table of the evaluation expression, the typed letters of the
data of the turn slots, its members shifted by `M`, are the read letters of the word nodes of the evaluation expression
at the lifts of their readers (`privSlotLetters_kit`, from the kinds of the oracle table, `kit_hkind`), so the typed
letter of the datum of a reference slot is the read letter at its turn coordinate (`privSlotLetter_kit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Paper.Section14RecordKit SymPlGH.Evaluation.Summation
  SymPlGH.UnitEquation SymPlGH.Record SymPlGH.Core SymPlGH.Bridge
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (permsBits)

section Kit

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
  SymPlGH.UnitEquation

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {Ctx : Type} (cb : BitEncoding Ctx)
  (exprDecoP : Program Ctx (CExpr (plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature ×
    DecoProgram) cb (prodBitEncoding compressBits decoProgramBits))

set_option hygiene false in
local notation "𝐁" => routeBlocks X
set_option hygiene false in
local notation "𝐕" => routeBanks X
set_option hygiene false in
local notation "𝐱" => kitExtra X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐂" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐭𝐛𝐥" => plusEvalTableT X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))
  (kitIslandTable X (routeBlocks X) (routeBanks X))
set_option hygiene false in
local notation "𝐢𝐬𝐥" => islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
  ((plusDataKit X (routeBlocks X) (routeBanks X)).code
    (1 : (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).Perms))
set_option hygiene false in
local notation "𝐋𝐭" => (fun l : ℕ => l = plusTrLabel X (routeTyping X))


set_option hygiene false in
local notation "𝐬𝐭" => Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r
set_option hygiene false in
local notation "𝐞𝐯" => (Record.evalWith (plusCatalogue X (routeBlocks X) (routeBanks X))
  (kitEvalData X (routeBlocks X) (routeBanks X)) (recordKit X r')
  (Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r) r).2
set_option hygiene false in
local notation "𝐰𝐬" => Record.tws (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r
set_option hygiene false in
local notation "𝐰𝐬𝐩" => (Record.evalWith (plusCatalogue X (routeBlocks X) (routeBanks X))
  (kitEvalData X (routeBlocks X) (routeBanks X)) (recordKit X r')
  (Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r) r).1
set_option hygiene false in
local notation "𝐗𝐩" => { (plusDataKit X (routeBlocks X) (routeBanks X)).X with
  table := plusEvalTableT X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))
    (kitIslandTable X (routeBlocks X) (routeBanks X)) }
set_option hygiene false in
local notation "𝐭𝐅" => T.liftTabF I laws hreaders (plusDataKit X (routeBlocks X) (routeBanks X)).X
  (Record.tws (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r) couponOutL
set_option hygiene false in
local notation "𝐗𝐫" => datumExpansionAt (plusLo X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
  ((plusCore X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).lo_dual_datum
    (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (routeRail X)
  (plusIslandTableI X (routeBlocks X) (routeBanks X))
set_option hygiene false in
local notation "𝐭𝐅𝐫" => T.liftTabF I laws hreaders (𝐗𝐫) (𝐰𝐬𝐩) couponOutL
set_option hygiene false in
local notation "𝐒𝐒" => Record.SpecSite (plusCatalogue X (routeBlocks X) (routeBanks X))
  ((plusCatalogue X (routeBlocks X) (routeBanks X)).stdLegS r.program
    (Record.fwdOut (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r) (𝐬𝐭))
  (recordKit X r') (kitEvalData X (routeBlocks X) (routeBanks X)) r
set_option hygiene false in
local notation "𝐲𝐩" =>
  fillTuple dflt (siteFrom (plusDataKit X (routeBlocks X) (routeBanks X)).X (𝐰𝐬)
    (fun l : ℕ => l = plusTrLabel X (routeTyping X))
    (islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
      ((plusDataKit X (routeBlocks X) (routeBanks X)).code
        (1 : (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).Perms)))
    (Record.plusD (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r) (𝐞𝐯)).1 y w

set_option hygiene false in
local notation "𝐊" => recordKit X r'
set_option hygiene false in
local notation "𝐑𝐓" => plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))
set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)
  (plusCore X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
set_option hygiene false in
local notation "𝐡𝐫𝐝" => fun l a => plusTD_readerCount_lifted X (routeTyping X)
  (kitExtra X (routeBlocks X) (routeBanks X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
  (routePerm X) l a
set_option hygiene false in
local notation "𝐭𝐥" => routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
  (plusLo X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
  ((plusCore X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).lo_dual_datum
    (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐬𝐥" => coreStripL 𝐤
set_option hygiene false in
local notation "𝐝𝐥" => coreLeafL 𝐤
set_option hygiene false in
local notation "𝐏𝐝" => privDecoPrefix (Record.privPlusDeco 𝐂 wl 𝐊 varOf r) (Record.privIsl 𝐂 𝐄 𝐊 r)
set_option hygiene false in
local notation "𝐐𝐜" => Record.privLeafCopies 𝐂 𝐄 wl 𝐊 (𝐬𝐭) 𝐬𝐥 𝐝𝐥 varOf r ++
  stripsFrom (Record.privStripBase 𝐂 𝐄 wl 𝐊 (𝐬𝐭) 𝐬𝐥 𝐝𝐥 varOf r) (Record.privStripCores 𝐂 𝐄 𝐊 (𝐬𝐭) 𝐬𝐥 r) ++
  Record.privInNodes 𝐂 𝐄 wl 𝐊 (𝐬𝐭) 𝐬𝐥 𝐝𝐥 varOf r
set_option hygiene false in
local notation "𝐃𝐩" => plusIslandC X (routeBlocks X) (routeBanks X) NT
set_option hygiene false in
local notation "𝐖𝐒" => eraseDecorated (exprDecoP.run x).2
set_option hygiene false in
local notation "𝐏𝐓" => typedDecoProgram 𝐓𝐋𝐔 (plusLo X 𝐑 𝐱) 𝐭𝐥 (exprDecoP.run x).2
set_option hygiene false in
local notation "𝐃𝐓" => tdReading (marksReading (plusLo X 𝐑 𝐱) slot0 (marksProgram.run (x, ys)) ys vals₀)
  (plusTD X 𝐑 𝐱).lo (routeUntyped X 𝐑) (plusUntyped_readerCountT X 𝐑 𝐱) (fun h => (vzP.run (x, ys)).getD h 1)
  (exprDecoP.run x).2 (plusAct X 𝐑 𝐱) (fun i => (kappaP.run (x, ys)).getD i 1)
set_option hygiene false in
local notation "𝐀𝐫" => decoAlg 𝐏𝐓 𝐃𝐓
set_option hygiene false in
local notation "𝐎𝐫" => plusTupOr X 𝐑 𝐱 (plusIslandTableI X (routeBlocks X) (routeBanks X)) (routeRail X) cb exprDecoP
  turnsProgram tvP leafFP x ys
set_option hygiene false in
local notation "𝐐𝐫" => fun (g : CExpr (plusRD X 𝐑 𝐱).signature) (σ : DecoSel 𝐑𝐓 𝐑𝐓.Perms) =>
  StripPairW 𝐖𝐒 𝐃𝐩.stripL g (DecoSel.den 𝐏𝐓 𝐃𝐓 σ) ∧
    StripRefAt 𝐖𝐒 𝐏𝐓 (fun y => routeUntyped X 𝐑 (𝐃𝐓.lo y)) 𝐃𝐩.stripL 𝐃𝐩.stripOf g σ
set_option hygiene false in
local notation "𝐏𝐑" => Record.plusP0R 𝐂 (routeBlocks X).wl 𝐊 r
set_option hygiene false in
local notation "𝐓𝐮" => renameMembers (· + Mp) (Record.plusTurnsR 𝐂 (routeBlocks X).wl 𝐊 r)
set_option hygiene false in
local notation "𝐀𝐩" => decoAlg (typedDecoProgram 𝐓𝐋𝐔 (𝐐).X.letterOf 𝐭𝐥 𝐏𝐑) DP
set_option hygiene false in
local notation "𝐎𝐩" => fun off => tdOracleL 𝐓𝐋𝐔 (𝐐).X.letterOf 𝐡𝐫𝐝 𝐏𝐑 (tableOracle 𝐓𝐮 valP) lifts off


set_option maxHeartbeats 1000000 in
attribute [local irreducible] plusCore plusTD in
/-- **The typed letters of the turn slots of the turn oracle of the tuple are the read letters of the evaluation
expression at the lifts of its readers**, at the closed record at the end of the run, its members shifted
by `M`. -/
theorem privSlotLetters_kit (r' : ℕ) {r : Record} {root : ℕ} (h : RunInv (recordKit X r') r)
    (hp : PlusInv 𝐂 (recordKit X r') r) (hcl : r.IsClosed root) (wl : ℕ → Word) (varOf : ℕ → ℕ)
    (hflat : 𝐂.flat r.program = flatD wl r.program)
    (hY : ∀ e ∈ wordNodesFrom (𝐞𝐯) 0 0, ∀ l s t, e.2.2 = .table l s t →
      l ≠ 𝐂.transLabel → 𝐬𝐥 l = true → ∃ hh o q, Record.privStripSite 𝐂 𝐄 𝐊 (𝐬𝐭) 𝐬𝐥 r e.1 = some (hh, o, .cup q) ∧
        q.1 < (Record.plusDecoProgram 𝐂 wl 𝐊 r).length ∧
        portWordAt (eraseDecorated (Record.plusDecoProgram 𝐂 wl 𝐊 r)) q =
          stripWord (portWordAt (Record.evalProgram 𝐂 𝐄 𝐊 r) t))
    (turnsProgram : Program (Ctx × List (Fin (textLabelCount 𝐑𝐓))) (List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding (textLabelCount 𝐑𝐓))))
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X 𝐑 𝐱) NB))))
    (x : Ctx) (ys : List (Fin (textLabelCount 𝐑𝐓)))
    (hrun : exprDecoP.run x = ((𝐞𝐯), Record.privP0I 𝐂 𝐄 wl 𝐊 (𝐬𝐭) 𝐬𝐥 𝐝𝐥 varOf r))
    (hturnsR : turnsProgram.run (x, ys) = privTurns (Record.evalProgram 𝐂 𝐄 𝐊 r) (routeRail X) (plusTrLabel X 𝐑) 𝐬𝐥 𝐝𝐥
      (Record.privCopyBase 𝐂 𝐄 wl 𝐊 (𝐬𝐭) 𝐬𝐥 𝐝𝐥 varOf r) 𝐏𝐝.length (𝐞𝐯))
    {E₀ : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps₀ : List ℕ}
    (hE₀ : CExpr.expandVars (𝐗𝐫) 𝐖𝐒 (exprDecoP.run x).1 = some (⟨[], [], E₀⟩, ps₀)) (M : ℕ) :
    (turnDataL 𝐓𝐋𝐔 (𝐗𝐫).letterOf 𝐭𝐥 𝐡𝐫𝐝 (renameMembers (· + M) (turnsProgram.run (x, ys)))
        (routeSlotLifts (plusCore X 𝐑 𝐱) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
          (routeRail X) (plusIslandTableI X (routeBlocks X) (routeBanks X)) 𝐓𝐋𝐔 𝐖𝐒 (exprDecoP.run x).1)
        (exprDecoP.run x).2 (exprDecoP.run x).1 0).map (slotLetter (plusTD X 𝐑 𝐱).lo) =
      nodeReadLetters 𝐓𝐋𝐔 (𝐗𝐫) 𝐖𝐒 1 (exprDecoP.run x).1 := by
  obtain ⟨hwt, hcov, -⟩ := outcome_facts 𝐂 (recordKit X r') h hp hcl
  have hk := kit_hkind X (routeBlocks X) (routeBanks X) cb exprDecoP turnsProgram x ys 𝐏𝐝
    (Record.evalProgram 𝐂 𝐄 𝐊 r) (Record.privExtraLab 𝐂 𝐄 𝐊 (𝐬𝐭) varOf r) 𝐐𝐜
    (Record.privCopyBase 𝐂 𝐄 wl 𝐊 (𝐬𝐭) 𝐬𝐥 𝐝𝐥 varOf r)
    (rec_hP0 X (routeBlocks X) (routeBanks X) cb exprDecoP wl 𝐊 (𝐬𝐭) varOf r x hrun)
    (rec_hturns X (routeBlocks X) (routeBanks X) cb exprDecoP turnsProgram wl 𝐊 (𝐬𝐭) varOf r x ys hrun hturnsR)
    (eraseDecorated_privPd 𝐂 𝐄 wl 𝐊 varOf r hflat)
    (rec_hports X (routeBlocks X) (routeBanks X) cb exprDecoP 𝐊 (𝐬𝐭) r hcov hwt x hrun)
    (rec_hlp X (routeBlocks X) (routeBanks X) cb exprDecoP wl 𝐊 (𝐬𝐭) varOf r x hY hrun) hE₀
  exact map_slotLetter_routeTurnData (plusCore X 𝐑 𝐱) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routeRail X) (plusIslandTableI X (routeBlocks X) (routeBanks X)) 𝐓𝐋𝐔 𝐡𝐫𝐝 𝐖𝐒
    (exprDecoP.run x).2 (turnsProgram.run (x, ys)) (exprDecoP.run x).1 𝐭𝐥 (plusTD X 𝐑 𝐱).lo M hk hE₀

/-- **The typed letter of the datum of a reference slot of the turn oracle of the tuple is the read letter at its turn
coordinate**, at the closed record at the end of the run. -/
theorem privSlotLetter_kit (r' : ℕ) {r : Record} {root : ℕ} (h : RunInv (recordKit X r') r)
    (hp : PlusInv 𝐂 (recordKit X r') r) (hcl : r.IsClosed root) (wl : ℕ → Word) (varOf : ℕ → ℕ)
    (hflat : 𝐂.flat r.program = flatD wl r.program)
    (hY : ∀ e ∈ wordNodesFrom (𝐞𝐯) 0 0, ∀ l s t, e.2.2 = .table l s t →
      l ≠ 𝐂.transLabel → 𝐬𝐥 l = true → ∃ hh o q, Record.privStripSite 𝐂 𝐄 𝐊 (𝐬𝐭) 𝐬𝐥 r e.1 = some (hh, o, .cup q) ∧
        q.1 < (Record.plusDecoProgram 𝐂 wl 𝐊 r).length ∧
        portWordAt (eraseDecorated (Record.plusDecoProgram 𝐂 wl 𝐊 r)) q =
          stripWord (portWordAt (Record.evalProgram 𝐂 𝐄 𝐊 r) t))
    (turnsProgram : Program (Ctx × List (Fin (textLabelCount 𝐑𝐓))) (List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding (textLabelCount 𝐑𝐓))))
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X 𝐑 𝐱) NB))))
    (x : Ctx) (ys : List (Fin (textLabelCount 𝐑𝐓)))
    (hrun : exprDecoP.run x = ((𝐞𝐯), Record.privP0I 𝐂 𝐄 wl 𝐊 (𝐬𝐭) 𝐬𝐥 𝐝𝐥 varOf r))
    (hturnsR : turnsProgram.run (x, ys) = privTurns (Record.evalProgram 𝐂 𝐄 𝐊 r) (routeRail X) (plusTrLabel X 𝐑) 𝐬𝐥 𝐝𝐥
      (Record.privCopyBase 𝐂 𝐄 wl 𝐊 (𝐬𝐭) 𝐬𝐥 𝐝𝐥 varOf r) 𝐏𝐝.length (𝐞𝐯))
    {E₀ : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps₀ : List ℕ}
    (hE₀ : CExpr.expandVars (𝐗𝐫) 𝐖𝐒 (exprDecoP.run x).1 = some (⟨[], [], E₀⟩, ps₀)) (M : ℕ) {m : ℕ}
    {dl : ℕ × DecoLetter}
    (hdm : (turnDataL 𝐓𝐋𝐔 (𝐗𝐫).letterOf 𝐭𝐥 𝐡𝐫𝐝 (renameMembers (· + M) (turnsProgram.run (x, ys)))
        (routeSlotLifts (plusCore X 𝐑 𝐱) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
          (routeRail X) (plusIslandTableI X (routeBlocks X) (routeBanks X)) 𝐓𝐋𝐔 𝐖𝐒 (exprDecoP.run x).1)
        (exprDecoP.run x).2 (exprDecoP.run x).1 0)[m]? = some (.inl dl)) :
    (nodeReadLetters 𝐓𝐋𝐔 (𝐗𝐫) 𝐖𝐒 1 (exprDecoP.run x).1)[m]? = some ((plusTD X 𝐑 𝐱).lo dl.2.1) := by
  rw [← privSlotLetters_kit X cb exprDecoP r' h hp hcl wl varOf hflat hY turnsProgram x ys hrun hturnsR hE₀ M,
    List.getElem?_map, hdm]
  rfl

end Kit

end SymPlGH.Paper.Section14Record
