module

public import SymPlGH.Even.Direct.DenCapRuns
public import SymPlGH.Even.Direct.Route.RouteFamValues
public import SymPlGH.Util.InstantiatedTerm

/-!
# The replay values of an entry of the route typed at the lifts of the walk

Lemmas 14.23 and 14.37, at the typed datum of Lemma 14.37. The table of the replay read at the
values of its members is the oracle of the
compiled state read at the stored lists of the leaves, and these are the lists of the leaves of the walk
(`routeWalk_liftLeaf`). Every value of the instrumented elimination of the route is typed, over the decorated program
of the replay, at the lifts of the turn coordinates of the expression of the walk (`routeFam_hWT_all`). So the replay
values are typed at the lifts of the walk (`routeWalk_htyR`, the premises `htyR` and `htyC`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐟" => rangeSection (routeLetters X).K
local notation "𝐜" => starRingEnd (routeLetters X).K.K
local notation "𝐓" => (routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
local notation "𝐓₀" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
local notation "𝐋" => routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))
local notation "𝐡𝐫" => routeTD_readerCount_lifted X (routeTyping X) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)
local notation "𝔞" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
local notation "𝐆" => (𝐓).Perms ⋊[actHom (routeSlotTwistR X).act (routeSlotTwistR X).mul]
  Equiv.Perm (ClassVariant D DL DR C)
local notation "TT" => routeTable X (routeTyping X)
local notation "TLab" => (routeTable X (routeTyping X)).transportLabel
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
local notation "LO" => (routeTableSide X).NT.listOne
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
local notation "FK" =>
  finalKt (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) (respellState p)
local notation "DFW" =>
  decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) (respellState p)
local notation "OT" => (FK).2.2.1.map fun t => (t.1, originPieces (routeEx X) (routeTableSide X).NT (routeDeco X p)
  hpos TLab CO (routeRail X) (respellState p) t.2)
local notation "CRB" =>
  (cutReadsOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) LO TS (respellState p)
    TP ss rd).build
local notation "PZ" => (routeDeco X p).prog (respellState p)
local notation "PCW" => compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts
local notation "PHI" =>
  phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts
local notation "PF" => compactProg CRB PCW
local notation "CF" => routeExpr (DFW).1 PHI
local notation "CR" => compressReplayC (routeEx X) (routeTableSide X).NT TT (routeDeco X p).progOf
  (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p)) (respellState p)
local notation "WR" => (routeDeco X p).words (respellState p)
local notation "KD" => wordKinds (routeStripL X) TLab CF
local notation "LW" => liftLeaf 𝐋 code (EvenProg.outPC 𝐋 (routeEx X) (eraseDecorated PF)) CF Y
local notation "LR" => liftLeaf 𝐋 code (EvenProg.outPC 𝐋 (routeEx X) WR) CR Y
local notation "PVW" => pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (CRB).words LW
local notation "STW" => routeStart 𝐋 (routeEx X) (eraseDecorated PF) CF mk (labelDefault (routeEx X) PF)
local notation "WPW" => turnCoords (routeEx X) letterCup (eraseDecorated PF)
local notation "LIW" =>
  slotLiftsC 𝐋 (routeEx X) (eraseDecorated PF) WPW (EvenProg.outPC 𝐋 (routeEx X) (eraseDecorated PF)) 1 CF
local notation "LIR" =>
  slotLiftsC 𝐋 (routeEx X) WR (turnCoords (routeEx X) letterCup WR) (EvenProg.outPC 𝐋 (routeEx X) WR) 1 CR
local notation "ORG" => fun o => ((OT).lookup o).getD []
local notation "RV" => fun k => ((Tm.lookup k).getD (.lit [])).map pvO
local notation "MO" k:max => normAt (compactProg CRB PZ).len ((KD).getD k 0)
  (mergedOracle (compactProg CRB PZ) PVW (routeRail X) ((CRB).turns.map fun t => (t.1, t.2.shiftRefs (PZ).length))
    ORG k)

local notation "MM" k:max => mergedOracle (compactProg CRB PZ) PVW (routeRail X)
  ((CRB).turns.map fun t => (t.1, t.2.shiftRefs (PZ).length)) ORG k
local notation "TAU" k:max => (((CRB).turns.lookup k).getD (.lit []))
local notation "AW" => decoAlg (typedDecoProgram 𝐋 (routeEx X).letterOf tl PF)
  (rwDT (routeTD X (routeTyping X)) 𝐟 𝐜 (routePerm X) (routeDatumAt X (routeTyping X))
    (routeTwist X (routeTyping X)) 𝔞 (𝐓₀).readerCount 𝐡𝐫 code (routeEx X) loT un hcount (routeSlotTwistR X)
    PF CF mk (CRB).words D₀ Y)
local notation "OW" => rwOr (routeTD X (routeTyping X)) 𝐟 𝐜 (routePerm X) (routeDatumAt X (routeTyping X))
  (routeTwist X (routeTyping X)) 𝔞 (𝐓₀).readerCount 𝐡𝐫 code (routeEx X) 𝐡𝐫 (routeSlotTwistR X) PF CF
  (normTurns (PF).len KD (routeMerged CRB PCW PHI (routeRail X) (CRB).turns OT).1)
  (routeMerged CRB PCW PHI (routeRail X) (CRB).turns OT).2 WPW Y
local notation "AZ" => decoAlg (typedDecoProgram 𝐋 (routeEx X).letterOf tl PZ)
  (tdReading (D₀ Y) loT un hcount (fun h => (PVW h).left) PZ 𝔞 κ₀)
local notation "OZ" => tdOracleL 𝐋 (routeEx X).letterOf 𝐡𝐫 PZ (tableOracle Tm fun m => (pvO m).left) LIR
local notation "LeafR" =>
  leafOfCore (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)

/-- **The replay values of an entry of the route are typed at the lifts of the walk** (Lemma 14.37; the premises
`htyR` and `htyC`): at every key the value of the table `Tm` of the replay read at its members is the value of the
instrumented elimination read at the stored lists of the leaves of the walk (`hTm`, `routeWalk_liftLeaf`), typed at
the lifts of the turn coordinates of the walk at the start readers of the marks of the walk (`routeFam_hWT_all`). -/
theorem routeWalk_htyR {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hshp : routeShapes X p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    (ss : List CEnd) (rd : ℕ → ℕ → List (ℕ × ℕ)) {d : ℕ} (code : (𝐓).Perms ↪ Fin d) (Y : List (Fin d))
    (Tm : List (ℕ × DecoSel (𝐓₀) ℕ)) (pvO : ℕ → 𝐆)
    (hTm : inst% ∀ k, ((Tm.lookup k).getD (.lit [])).map pvO =
      (((DFW).2.2.1.lookup k).getD (.lit [])).map (AccTerm.eval (fun j => (⟨(LR j).1, (LR j).2⟩ : 𝐆)) fun _ => 1))
    (k : ℕ) :
    inst% TypedSelM (routeSlotTwistR X) PVW (routeEx X).letterOf PZ
      (routeStart 𝐋 (routeEx X) (eraseDecorated PF) CF (routeFamMarks X p, []) (labelDefault (routeEx X) PF)) ((RV) k)
      ((slotLiftsC 𝐋 (routeEx X) (eraseDecorated PF) (turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated PF))
        (EvenProg.outPC 𝐋 (routeEx X) (eraseDecorated PF)) 1 CF).getD k []) := by
  have hleaf : (fun j => (⟨(LR j).1, (LR j).2⟩ : 𝐆)) = fun j => (⟨(LW j).1, (LW j).2⟩ : 𝐆) := by
    rw [routeWalk_liftLeaf X hT hprobes typed hlabels hLC hpos hS CRB 𝐋 code]
  show TypedSelM (routeSlotTwistR X) PVW (routeEx X).letterOf PZ _ (((Tm.lookup k).getD (.lit [])).map pvO) _
  rw [hTm k, hleaf]
  exact routeFam_hWT_all X hT hprobes typed hlabels hLC hshp hcups hpos hS TP ss rd (routeSlotTwistR X) code Y k

end Route

end SymPlGH.Record.Direct
