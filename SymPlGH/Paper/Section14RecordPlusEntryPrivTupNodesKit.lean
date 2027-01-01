module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivTupNodesFit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootStripOracle
public import SymPlGH.Even.Direct.StripDualStarts
public import SymPlGH.Even.Direct.MarksReadingDual
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoKitReads
public import SymPlGH.Paper.Section14RecordPlusEntryTurnFit

/-!
# The oracle facts of the walk of an entry of `D⁺` at the oracle table of the evaluation expression (Lemma 14.37)

When the decorated program of the input is a decorated program `Pd` of a word program `ws`, followed by the leaves of
their own of the word nodes of the expression and further nodes, and the oracle table of the tuple is the oracle table
of the evaluation expression (`privTurns`), the oracle of the tuple at the kit:

* has fitting kinds (`kit_hkind`, from `privRoot_kinds_privTurns`) and fits the expression under the strip pairs read
  by reference (`kit_hfit`, from `privRoot_hfit_privTurns`);
* has the typed letters and shapes of its values at every word node (`kit_hO`) and at the read caps off the rails
  (`kit_hCap`, by `nodesFit_capShapeQ`), from `privRoot_typed_privTurns`;
* has the strip oracle values at the strips (`kit_hSO`, from `privRoot_stripOracle_privTurns`);

so at a tuple of the domain `privQS` holds at every node (`kit_hN_privTurns`, by `kit_hN`).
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
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits colBits
  permsBits swBits occKeyLBits slotLBits idColLetterBits TDBase tdBaseBits)
open scoped BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)
  {mG : ℕ} (Gx : Fin mG → Σ u v, OExpr (plusTDatum X (routeTyping X) (kitExtra X B V)).signature u v)
  (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
  (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
  (hval : ∀ c ∈ plusEntryF X (routeTyping X) (kitExtra X B V) Gx,
    ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c)
  {Ctx : Type} (cb : BitEncoding Ctx) (wsOf : Ctx → WordProgram)
  (cOf : Ctx → CExpr (plusRD X (routeTyping X) (kitExtra X B V)).signature)
  (exprDecoP : Program Ctx (CExpr (plusRD X (routeTyping X) (kitExtra X B V)).signature × DecoProgram) cb
    (prodBitEncoding compressBits decoProgramBits))
  (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = ((datumExpansionAt (plusLo X (routeTyping X) (kitExtra X B V))
    ((plusCore X (routeTyping X) (kitExtra X B V)).lo_dual_datum (f := rangeSection (routeLetters X).K)
      (conj := starRingEnd (routeLetters X).K.K)) (routeRail X) (plusIslandTableI X B V)).letterOf x).val)

set_option quotPrecheck false
set_option hygiene false

/-- The typing of the route. -/
local notation "𝐑" => routeTyping X
/-- The keys of the kit. -/
local notation "𝐱" => kitExtra X B V
/-- The core kinds of the island labels of the route. -/
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel




/-- The lift group. -/
local notation "𝐇" => Equiv.Perm (ClassVariant D DL DR C)
/-- The typed datum of the expansion. -/
local notation "𝐑𝐓" => plusTDatum X 𝐑 𝐱
/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐱)
/-- The readers of the letters of the datum of the expansion. -/
local notation "𝐫𝐝" => fun a => (plusRD X 𝐑 𝐱).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X 𝐑 𝐱 (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The matrices of the coupons of the datum of the expansion. -/
local notation "𝐦𝐚𝐭" => routeMat (plusCore X 𝐑 𝐱) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
/-- The number of labels. -/
local notation "𝐝" => textLabelCount (plusTDatum X 𝐑 𝐱)
/-- The code of the lists by the labels. -/
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X 𝐑 𝐱)
/-- The datum letters of the expansion are dual to their duals. -/
local notation "𝐡𝐝₀" => (plusCore X 𝐑 𝐱).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
local notation "𝐗" => datumExpansionAt (plusLo X 𝐑 𝐱) ((plusCore X 𝐑 𝐱).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (routeRail X)
  (plusIslandTableI X B V)
/-- The chosen tables. -/
local notation "𝐓𝐛" => plusTabsAt X 𝐑 𝐱 Gx val hval
/-- The chosen probe tables. -/
local notation "𝐏𝐭" => plusPtAt X 𝐑 𝐱 Gx val hval
/-- The chosen read tables. -/
local notation "𝐑𝐝" => plusRdAt X 𝐑 𝐱 Gx val hval
/-- The action of the twists on the slot permutations. -/
local notation "𝐚𝐜𝐭" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
/-- The program of the domain of an entry. -/
local notation "𝐝𝐨𝐦" => plusDomP (𝐓𝐋𝐔) (datumExpansionAt (plusLo X 𝐑 𝐱) 𝐡𝐝₀ (routeRail X) (plusIslandTableI X B V))
      letterP letter_run (𝐫𝐝) (𝐜𝐨𝐝𝐞)
  (fun k ρ => (𝐑𝐓).LiftNatural (plusTD_laws X 𝐑 𝐱) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (plusTD_laws X 𝐑 𝐱)) (𝐦𝐚𝐭)
    (plusTwist X 𝐑 𝐱) ρ k) exprDecoP

/-- The table of the route. -/
local notation "𝕋" => routeTable X (routeTyping X)

variable (NT : NodeTables (plusRD X 𝐑 𝐱).signature)

/-- The island data of the kit. -/
local notation "𝐃𝐩" => plusIslandC X B V NT

/-- The strip word of a strip label of the cores is the far word of the target. -/
theorem coreStripOf_of_sl {n : ℕ} (lo : Letter → Fin n) (coreOf : ℕ → Option CoreKind) {l : ℕ} {sb : Bool}
    (h : coreOf l = some (.sl sb)) (us vs : Word) :
    coreStripOf lo coreOf l us vs = some ((RouteCoupons.farWordOf vs).map lo) := by
  unfold coreStripOf
  rw [h]

/-- **At every strip node of the expression the strip word of the island data is the strip word of its target**, and
the target is as long as the source and twice its strip word (`plusIslandTableI_stripLength`), when the expression
has a closed expansion over the decorated program of the input. -/
theorem kit_hso (x : Ctx) (Pd : DecoProgram) (ws : WordProgram) (lab : NodeLab (plusRD X 𝐑 𝐱)) (Q : DecoProgram)
    (hP0 : (exprDecoP.run x).2 = Pd ++ wordExtras ws lab (exprDecoP.run x).1 ++ Q)
    (hPd : eraseDecorated Pd = ws) (hports : (exprDecoP.run x).1.PortsBelow ws.length)
    {E₀ : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps₀ : List ℕ}
    (hE₀ : CExpr.expandVars 𝐗 (eraseDecorated (exprDecoP.run x).2) (exprDecoP.run x).1 = some (⟨[], [], E₀⟩, ps₀)) :
    ∀ e ∈ wordNodesFrom (exprDecoP.run x).1 0 0, ∀ l s t, e.2.2 = .table l s t → coreStripL 𝐤 l = true →
      𝐃𝐩.stripOf l (portWordAt ws s) (portWordAt ws t) = some ((stripWord (portWordAt ws t)).map (plusLo X 𝐑 𝐱)) ∧
        (portWordAt ws t).length = 2 * (stripWord (portWordAt ws t)).length + (portWordAt ws s).length := by
  intro e he l s t hJ hsl
  obtain ⟨M, hM⟩ := erase_extras_append Pd lab (exprDecoP.run x).1 Q hPd
  have hc : (CExpr.expandVars 𝐗 (ws ++ M) (exprDecoP.run x).1).isSome := by
    rw [← hM, ← hP0, hE₀]; rfl
  have hx := expands_of_mem_wordNodes 𝐗 (ws ++ M) (exprDecoP.run x).1 0 0 hc e he
  have hp := portsBelow_of_mem_wordNodes ws.length (exprDecoP.run x).1 0 0 hports e he
  rw [hJ] at hx hp
  rw [expandVars_append 𝐗 ws M _ hp] at hx
  obtain ⟨⟨E, ps⟩, hEx⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨e', he', -⟩ := table_of_expandVars hEx
  obtain ⟨sb, hsb⟩ : ∃ sb, 𝐤 l = some (.sl sb) := by
    unfold coreStripL at hsl
    split at hsl
    next sb h => exact ⟨sb, h⟩
    next => exact absurd hsl Bool.false_ne_true
  obtain ⟨W, hgood, hW, hleg, hv, -⟩ := (plusIslandC X B V NT).strip l _ _ e' hsl he'
  obtain ⟨hu, -⟩ := plusIslandTableI_stripShape X B V hsb he'
  have hlen := plusIslandTableI_stripLength X B V hsb he'
  rw [(plusIslandC X B V NT).gateLaws.map_far_good hgood,
    innerPort_of_leg _ (plusIslandC X B V NT).gateLaws W _ hleg] at hv
  have hv' : W ++ ((portWordAt ws s).map (plusLo X 𝐑 𝐱) ++
      (W.map (plusIslandC X B V NT).dualL).reverse) = (portWordAt ws t).map (plusLo X 𝐑 𝐱) := hv
  have hl := congrArg List.length hv'
  simp only [List.length_append, List.length_map, List.length_reverse] at hl
  have hsw : (stripWord (portWordAt ws t)).length = ((portWordAt ws t).length - 3) / 2 := by
    unfold stripWord
    rw [List.length_take]
    omega
  refine ⟨?_, by omega⟩
  rw [hW]
  congr 1
  have hn : ((portWordAt ws t).length - 3) / 2 = W.length := by omega
  show W = ((portWordAt ws t).take (((portWordAt ws t).length - 3) / 2)).map (plusLo X 𝐑 𝐱)
  rw [List.map_take, hn, ← hv']
  simp

section Open

attribute [local irreducible] plusCore plusTD

/-- The typed letters. -/
local notation "𝐭𝐥" => routeTypedLetter (routeKeyData X 𝐑).names (routePerm X)
/-- The word program of the decorated program of the input. -/
local notation "𝐖𝐒" => eraseDecorated (exprDecoP.run x).2
/-- The typed decorated program of the input. -/
local notation "𝐏𝐓" => typedDecoProgram 𝐓𝐋𝐔 (plusLo X 𝐑 𝐱) 𝐭𝐥 (exprDecoP.run x).2
/-- The reading at the typed datum of the input and the tuple. -/
local notation "𝐃𝐓" => tdReading (marksReading (plusLo X 𝐑 𝐱) slot0 (marksProgram.run (x, ys)) ys vals₀)
  (plusTD X 𝐑 𝐱).lo (routeUntyped X 𝐑) (plusUntyped_readerCountT X 𝐑 𝐱) (fun h => (vzP.run (x, ys)).getD h 1)
  (exprDecoP.run x).2 (plusAct X 𝐑 𝐱) (fun i => (kappaP.run (x, ys)).getD i 1)
/-- The turn oracle of the tuple. -/
local notation "𝐎𝐫" => plusTupOr X 𝐑 𝐱 (plusIslandTableI X B V) (routeRail X) cb exprDecoP turnsProgram tvP leafFP x ys
/-- The input oracle of the tuple. -/
local notation "𝐈𝐫" => plusTupIr X 𝐑 𝐱 (plusIslandTableI X B V) (routeRail X) cb exprDecoP insP ivProgram x ys
/-- The word coordinates of the turns. -/
local notation "𝐰𝐩" => turnCoords 𝐗 (letterCupOf (plusLo X 𝐑 𝐱) 𝐡𝐝₀) 𝐖𝐒
/-- The output permutations of the nodes. -/
local notation "𝐎𝐏" => EvenProg.outPC 𝐓𝐋𝐔 𝐗 𝐖𝐒
/-- The condition of the oracle at the word nodes: strip pairs read by reference at the strips. -/
local notation "𝐐𝐰" => fun (g : CExpr (plusRD X 𝐑 𝐱).signature) (σ : DecoSel 𝐑𝐓 𝐑𝐓.Perms) =>
  StripPairW 𝐖𝐒 𝐃𝐩.stripL g (DecoSel.den 𝐏𝐓 𝐃𝐓 σ) ∧
    StripRefAt 𝐖𝐒 𝐏𝐓 (fun y => routeUntyped X 𝐑 (𝐃𝐓.lo y)) 𝐃𝐩.stripL 𝐃𝐩.stripOf g σ
/-- The strips of the route. -/
local notation "𝐬𝐥" => coreStripL 𝐤
/-- The leaves of the route. -/
local notation "𝐝𝐥" => coreLeafL 𝐤
/-- The label of the transports. -/
local notation "𝐭𝐫" => plusTrLabel X 𝐑

/-- The entries of the island table read one run off the leaves and the lifts of a leaf at them. -/
theorem kit_htabL (l : ℕ) (u v : Word)
    (e : OExpr (plusRD X 𝐑 𝐱).signature (u.map (plusLo X 𝐑 𝐱)) (v.map (plusLo X 𝐑 𝐱)))
    (he : plusIslandTableI X B V l u v = some e) :
    (𝐝𝐥 l = false → ReadsInRunAt 𝐓𝐋𝐔 e) ∧ (𝐝𝐥 l = true → ∃ Z, LeafReads 𝐓𝐋𝐔 (plusLo X 𝐑 𝐱) e Z) := by
  rw [← congrFun (leafOfCore_eq_coreLeafL 𝐤) l]
  exact plusIslandTableI_lifts X B V l u v e he

/-- The untyped letters of the typed letters at the reading of the tuple are the letters. -/
theorem kit_hwl (slot0 : (a : Fin (plusRD X 𝐑 𝐱).letters) → Fin ((plusRD X 𝐑 𝐱).readerCount a))
    (marks : List ((ℕ × ℕ) × ℕ)) (ys : List (Fin 𝐝)) (vals₀ : ℕ → (plusRD X 𝐑 𝐱).Perms) (vals : ℕ → 𝐑𝐓.Perms)
    (P : DecoProgram) (κ : ℕ → 𝐇) (y : Letter) (l : 𝐇) :
    routeUntyped X 𝐑 ((tdReading (marksReading (plusLo X 𝐑 𝐱) slot0 marks ys vals₀) (plusTD X 𝐑 𝐱).lo
      (routeUntyped X 𝐑) (plusUntyped_readerCountT X 𝐑 𝐱) vals P (plusAct X 𝐑 𝐱) κ).lo (𝐭𝐥 y l)) =
      plusLo X 𝐑 𝐱 y := by
  show routeUntyped X 𝐑 ((plusTD X 𝐑 𝐱).lo (𝐭𝐥 y l)) = _
  rw [plusWord_hlo]
  exact plusUntyped_loT X 𝐑 𝐱 l _

/-- **The kinds of the oracle table of the tuple fit** at every word node (the premise `hkind` of `kit_hN`), when
the decorated program of the input and the oracle table of the tuple are those of the evaluation expression
(`privRoot_kinds_privTurns`). -/
theorem kit_hkind (turnsProgram : Program (Ctx × List (Fin 𝐝)) (List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X 𝐑 𝐱) NB))))
    (x : Ctx) (ys : List (Fin 𝐝)) (Pd : DecoProgram) (ws : WordProgram) (lab : NodeLab (plusRD X 𝐑 𝐱))
    (Q : DecoProgram) (cb' : ℕ → ℕ)
    (hP0 : (exprDecoP.run x).2 = Pd ++ wordExtras ws lab (exprDecoP.run x).1 ++ Q)
    (hturns : turnsProgram.run (x, ys) = privTurns ws (routeRail X) 𝐭𝐫 𝐬𝐥 𝐝𝐥 cb' Pd.length (exprDecoP.run x).1)
    (hPd : eraseDecorated Pd = ws) (hports : (exprDecoP.run x).1.PortsBelow ws.length)
    (hlp : ∀ e ∈ wordNodesFrom (exprDecoP.run x).1 0 0, ∀ l s t, e.2.2 = .table l s t → l ≠ 𝐭𝐫 →
      IslNodes ws 𝐬𝐥 𝐝𝐥 cb' (exprDecoP.run x).2 e.1 l t)
    {E₀ : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps₀ : List ℕ}
    (hE₀ : CExpr.expandVars 𝐗 (eraseDecorated (exprDecoP.run x).2) (exprDecoP.run x).1 = some (⟨[], [], E₀⟩, ps₀)) :
    KindsFitC 𝐓𝐋𝐔 𝐗 𝐖𝐒 𝐰𝐩 𝐭𝐥 (plusTD X 𝐑 𝐱).lo 𝐡𝐫 (turnsProgram.run (x, ys)) (exprDecoP.run x).2 1
      (exprDecoP.run x).1 0 := by
  have hE := hE₀
  rw [hP0] at hE hlp
  have h := privRoot_kinds_privTurns (plusCore X 𝐑 𝐱) 𝐟 𝐜 (routeRail X) (plusIslandTableI X B V) 𝐓𝐋𝐔 𝐡𝐫 ws 𝐭𝐫
    𝐬𝐥 𝐝𝐥 cb' 𝐭𝐥 (plusTD X 𝐑 𝐱).lo (fun _ => 1) Pd lab (exprDecoP.run x).1 Q (plusWord_hmate X 𝐑 𝐱)
    (plusWord_hdual X 𝐑 𝐱) (plusWord_hlo X 𝐑 𝐱) (kit_htabL X B V) (fun l h => (coreLeaf_disj _ l h).2) hPd hports
    (plusIslandX_htab X B V (routeRail X) ws) hlp hE
  rw [← hP0, ← hturns] at h
  exact h

/-- **The reading of the tuple has dual starts**, at the first slot `0` of every letter. -/
theorem kit_dualStarts (slot0 : (a : Fin (plusRD X 𝐑 𝐱).letters) → Fin ((plusRD X 𝐑 𝐱).readerCount a))
    (hslot0 : ∀ a, (slot0 a : ℕ) = 0) (marks : List ((ℕ × ℕ) × ℕ)) (ys : List (Fin 𝐝))
    (vals₀ : ℕ → (plusRD X 𝐑 𝐱).Perms) (vals : ℕ → 𝐑𝐓.Perms) (P : DecoProgram) (κ : ℕ → 𝐇) :
    DualStarts (tdReading (marksReading (plusLo X 𝐑 𝐱) slot0 marks ys vals₀) (plusTD X 𝐑 𝐱).lo
      (routeUntyped X 𝐑) (plusUntyped_readerCountT X 𝐑 𝐱) vals P (plusAct X 𝐑 𝐱) κ) :=
  dualStarts_tdReading _ _ _ _ _ _ _ _ dualAt dualAt (fun y => (plusTD X 𝐑 𝐱).lo_dual y)
    (fun y => by rw [(plusTD X 𝐑 𝐱).lo_dual y]; exact ((plusTD X 𝐑 𝐱).letterSort_dual _).symm)
    (routeUntyped_dualAt X 𝐑)
    (marksReading_start_dualAt _ _ hslot0 _ _ _ dualAt fun a => ((plusCore X 𝐑 𝐱).letterSort_dual a).symm)

/-- **The oracle of the tuple fits the expression under the strip pairs read by reference** (the premise `hfit` of
`kit_hN` and `kit_hSR`), when the decorated program of the input and the oracle table of the tuple are those of the
evaluation expression (`privRoot_hfit_privTurns`). -/
theorem kit_hfit (slot0 : (a : Fin (plusRD X 𝐑 𝐱).letters) → Fin ((plusRD X 𝐑 𝐱).readerCount a))
    (vzP : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (kappaP : Program (Ctx × List (Fin 𝐝)) (List 𝐇) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (liftBits 𝐇)))
    (marksProgram : Program (Ctx × List (Fin 𝐝)) (List ((ℕ × ℕ) × ℕ)) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
    (turnsProgram insP : Program (Ctx × List (Fin 𝐝)) (List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X 𝐑 𝐱) NB))))
    (tvP ivProgram : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (leafFP : Program ℕ Bool NB BB) (hleafC : ∀ l, leafFP.run l = coreLeafL 𝐤 l) (vals₀ : ℕ → (plusRD X 𝐑 𝐱).Perms)
    (x : Ctx) (ys : List (Fin 𝐝)) (hslot0 : ∀ a, (slot0 a : ℕ) = 0) (Pd : DecoProgram) (ws : WordProgram) (lab : NodeLab (plusRD X 𝐑 𝐱))
    (Q : DecoProgram) (cb' : ℕ → ℕ)
    (hP0 : (exprDecoP.run x).2 = Pd ++ wordExtras ws lab (exprDecoP.run x).1 ++ Q)
    (hturns : turnsProgram.run (x, ys) = privTurns ws (routeRail X) 𝐭𝐫 𝐬𝐥 𝐝𝐥 cb' Pd.length (exprDecoP.run x).1)
    (hPd : eraseDecorated Pd = ws) (hports : (exprDecoP.run x).1.PortsBelow ws.length)
    (hlp : ∀ e ∈ wordNodesFrom (exprDecoP.run x).1 0 0, ∀ l s t, e.2.2 = .table l s t → l ≠ 𝐭𝐫 →
      IslNodes ws 𝐬𝐥 𝐝𝐥 cb' (exprDecoP.run x).2 e.1 l t)
    {E₀ : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps₀ : List ℕ}
    (hE₀ : CExpr.expandVars 𝐗 (eraseDecorated (exprDecoP.run x).2) (exprDecoP.run x).1 = some (⟨[], [], E₀⟩, ps₀)) :
    OracleFits 𝐰𝐩 (decoAlg 𝐏𝐓 𝐃𝐓) 𝐎𝐫 𝐐𝐰 (exprDecoP.run x).1 0 := by
  have hD := kit_dualStarts X B V slot0 hslot0 (marksProgram.run (x, ys)) ys vals₀ (fun h => (vzP.run (x, ys)).getD h 1)
    (exprDecoP.run x).2 (fun i => (kappaP.run (x, ys)).getD i 1)
  have hE := hE₀
  have hlf : (fun l => leafFP.run l) = 𝐝𝐥 := funext hleafC
  unfold plusTupOr
  rw [hturns, hlf]
  rw [hP0] at hE hlp hD ⊢
  exact privRoot_hfit_privTurns (plusCore X 𝐑 𝐱) 𝐟 𝐜 (routeRail X) (plusIslandTableI X B V) 𝐓𝐋𝐔 𝐡𝐫 ws 𝐭𝐫
    𝐬𝐥 𝐝𝐥 cb' 𝐭𝐥 (plusTD X 𝐑 𝐱).lo (fun k => (tvP.run (x, ys)).getD k 1) Pd lab (exprDecoP.run x).1 Q
    (plusWord_hmate X 𝐑 𝐱) (plusWord_hdual X 𝐑 𝐱) (plusWord_hlo X 𝐑 𝐱) (kit_htabL X B V)
    (fun l h => (coreLeaf_disj _ l h).2) hPd hports (plusIslandX_htab X B V (routeRail X) ws) hlp (plusIslandC_strip_ne_trLabel X B V NT) _
    (plusLo X 𝐑 𝐱) (kit_hwl X B V slot0 _ ys vals₀ _ _ _) 𝐃𝐩.stripOf (kit_hso X B V cb exprDecoP NT x Pd ws lab Q hP0 hPd hports hE₀) _ hD hE

/-- **The oracle of the tuple has the typed letters and shapes of its values at every word node, the read caps off
the rails included**, when the decorated program of the input and the oracle table of the tuple are those of the
evaluation expression and the input oracle reads the typed source words at the transports
(`privRoot_typed_privTurns`). -/
theorem kit_typed (slot0 : (a : Fin (plusRD X 𝐑 𝐱).letters) → Fin ((plusRD X 𝐑 𝐱).readerCount a))
    (vzP : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (kappaP : Program (Ctx × List (Fin 𝐝)) (List 𝐇) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (liftBits 𝐇)))
    (marksProgram : Program (Ctx × List (Fin 𝐝)) (List ((ℕ × ℕ) × ℕ)) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
    (turnsProgram insP : Program (Ctx × List (Fin 𝐝)) (List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X 𝐑 𝐱) NB))))
    (tvP ivProgram : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (leafFP : Program ℕ Bool NB BB) (hleafC : ∀ l, leafFP.run l = coreLeafL 𝐤 l) (vals₀ : ℕ → (plusRD X 𝐑 𝐱).Perms)
    (x : Ctx) (ys : List (Fin 𝐝)) (Pd : DecoProgram) (ws : WordProgram) (lab : NodeLab (plusRD X 𝐑 𝐱))
    (Q : DecoProgram) (cb' : ℕ → ℕ)
    (hP0 : (exprDecoP.run x).2 = Pd ++ wordExtras ws lab (exprDecoP.run x).1 ++ Q)
    (hturns : turnsProgram.run (x, ys) = privTurns ws (routeRail X) 𝐭𝐫 𝐬𝐥 𝐝𝐥 cb' Pd.length (exprDecoP.run x).1)
    (hPd : eraseDecorated Pd = ws) (hports : (exprDecoP.run x).1.PortsBelow ws.length)
    (hlp : ∀ e ∈ wordNodesFrom (exprDecoP.run x).1 0 0, ∀ l s t, e.2.2 = .table l s t → l ≠ 𝐭𝐫 →
      IslNodes ws 𝐬𝐥 𝐝𝐥 cb' (exprDecoP.run x).2 e.1 l t)
    {E₀ : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps₀ : List ℕ}
    (hE₀ : CExpr.expandVars 𝐗 (eraseDecorated (exprDecoP.run x).2) (exprDecoP.run x).1 = some (⟨[], [], E₀⟩, ps₀))
    (htrI : WordNodesFit 𝐓𝐋𝐔 𝐗 𝐖𝐒 (fun ρ J off => ∀ l s t, J = .table l s t → l = 𝐭𝐫 →
      ∃ i g fb, 𝐈𝐫 off = .ref i g fb ∧
        pw (eraseDecorated 𝐏𝐓) i (!fb) = typedWordAt 𝐓𝐋𝐔 (plusLo X 𝐑 𝐱) 𝐭𝐥 (portWordAt 𝐖𝐒 s)
          (leftLift (𝐓𝐋𝐔).σ ((portWordAt 𝐖𝐒 s).map (plusLo X 𝐑 𝐱)) ρ)) 1 (exprDecoP.run x).1 0) :
    WordNodesFit 𝐓𝐋𝐔 𝐗 𝐖𝐒 (fun ρ J off => (∀ q, J = .cap q → railWord (routeRail X) (portWordAt 𝐖𝐒 q) = false) →
      TurnLettersT 𝐓𝐋𝐔 (plusLo X 𝐑 𝐱) 𝐭𝐥 𝐖𝐒 (plusTD X 𝐑 𝐱).lo 𝐏𝐓 𝐃𝐓 J ρ (𝐎𝐫 off) ∧
        OracleShapeT 𝐓𝐋𝐔 (plusLo X 𝐑 𝐱) 𝐭𝐥 𝐖𝐒 𝐏𝐓 𝐭𝐫 (fun _ => false) 𝐈𝐫 J ρ off (𝐎𝐫 off)) 1 (exprDecoP.run x).1 0 := by
  have hE := hE₀
  unfold plusTupOr
  rw [hturns]
  rw [hP0] at hE hlp htrI ⊢
  exact privRoot_typed_privTurns (plusCore X 𝐑 𝐱) 𝐟 𝐜 (routeRail X) (plusIslandTableI X B V) 𝐓𝐋𝐔 𝐡𝐫 ws 𝐭𝐫
    𝐬𝐥 𝐝𝐥 cb' 𝐭𝐥 (fun k => (tvP.run (x, ys)).getD k 1) Pd lab (exprDecoP.run x).1 Q (plusWord_hmate X 𝐑 𝐱)
    (plusWord_hdual X 𝐑 𝐱) hPd hports (plusIslandX_htab X B V (routeRail X) ws) hlp _ htrI _ _ hE

/-- **The oracle values of the word nodes other than the caps have their typed letters and shapes** (the premise `hO`
of `kit_hN`), from `kit_typed`. -/
theorem kit_hO (slot0 : (a : Fin (plusRD X 𝐑 𝐱).letters) → Fin ((plusRD X 𝐑 𝐱).readerCount a))
    (vzP : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (kappaP : Program (Ctx × List (Fin 𝐝)) (List 𝐇) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (liftBits 𝐇)))
    (marksProgram : Program (Ctx × List (Fin 𝐝)) (List ((ℕ × ℕ) × ℕ)) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
    (turnsProgram insP : Program (Ctx × List (Fin 𝐝)) (List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X 𝐑 𝐱) NB))))
    (tvP ivProgram : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (leafFP : Program ℕ Bool NB BB) (hleafC : ∀ l, leafFP.run l = coreLeafL 𝐤 l) (vals₀ : ℕ → (plusRD X 𝐑 𝐱).Perms)
    (x : Ctx) (ys : List (Fin 𝐝)) (Pd : DecoProgram) (ws : WordProgram) (lab : NodeLab (plusRD X 𝐑 𝐱))
    (Q : DecoProgram) (cb' : ℕ → ℕ)
    (hP0 : (exprDecoP.run x).2 = Pd ++ wordExtras ws lab (exprDecoP.run x).1 ++ Q)
    (hturns : turnsProgram.run (x, ys) = privTurns ws (routeRail X) 𝐭𝐫 𝐬𝐥 𝐝𝐥 cb' Pd.length (exprDecoP.run x).1)
    (hPd : eraseDecorated Pd = ws) (hports : (exprDecoP.run x).1.PortsBelow ws.length)
    (hlp : ∀ e ∈ wordNodesFrom (exprDecoP.run x).1 0 0, ∀ l s t, e.2.2 = .table l s t → l ≠ 𝐭𝐫 →
      IslNodes ws 𝐬𝐥 𝐝𝐥 cb' (exprDecoP.run x).2 e.1 l t)
    {E₀ : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps₀ : List ℕ}
    (hE₀ : CExpr.expandVars 𝐗 (eraseDecorated (exprDecoP.run x).2) (exprDecoP.run x).1 = some (⟨[], [], E₀⟩, ps₀))
    (htrI : WordNodesFit 𝐓𝐋𝐔 𝐗 𝐖𝐒 (fun ρ J off => ∀ l s t, J = .table l s t → l = 𝐭𝐫 →
      ∃ i g fb, 𝐈𝐫 off = .ref i g fb ∧
        pw (eraseDecorated 𝐏𝐓) i (!fb) = typedWordAt 𝐓𝐋𝐔 (plusLo X 𝐑 𝐱) 𝐭𝐥 (portWordAt 𝐖𝐒 s)
          (leftLift (𝐓𝐋𝐔).σ ((portWordAt 𝐖𝐒 s).map (plusLo X 𝐑 𝐱)) ρ)) 1 (exprDecoP.run x).1 0) :
    RouteOracleTyped 𝐓𝐋𝐔 𝐏𝐓 𝐃𝐓 (plusLo X 𝐑 𝐱) 𝐡𝐝₀ (routeRail X) (plusIslandTableI X B V) 𝐖𝐒 𝐭𝐫
      (plusTD X 𝐑 𝐱).lo 𝐭𝐥 𝐎𝐫 𝐈𝐫 1 (exprDecoP.run x).1 0 :=
  WordNodesFit.mono (fun _ _ _ h' hJ => h' (fun q hq => absurd hq (hJ q))) 1 _ 0
    (kit_typed X B V cb exprDecoP slot0 vzP kappaP marksProgram turnsProgram insP tvP ivProgram leafFP hleafC vals₀ x ys Pd ws lab Q
      cb' hP0 hturns hPd hports hlp hE₀ htrI)

/-- **The oracle values at the read caps off the rails have their shapes at every node** (the premise `hCap` of
`privTDWalkC_root`), from `kit_typed` by `nodesFit_capShapeQ`. -/
theorem kit_hCap (slot0 : (a : Fin (plusRD X 𝐑 𝐱).letters) → Fin ((plusRD X 𝐑 𝐱).readerCount a))
    (vzP : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (kappaP : Program (Ctx × List (Fin 𝐝)) (List 𝐇) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (liftBits 𝐇)))
    (marksProgram : Program (Ctx × List (Fin 𝐝)) (List ((ℕ × ℕ) × ℕ)) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
    (turnsProgram insP : Program (Ctx × List (Fin 𝐝)) (List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X 𝐑 𝐱) NB))))
    (tvP ivProgram : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (leafFP : Program ℕ Bool NB BB) (hleafC : ∀ l, leafFP.run l = coreLeafL 𝐤 l) (vals₀ : ℕ → (plusRD X 𝐑 𝐱).Perms)
    (x : Ctx) (ys : List (Fin 𝐝)) (Pd : DecoProgram) (ws : WordProgram) (lab : NodeLab (plusRD X 𝐑 𝐱))
    (Q : DecoProgram) (cb' : ℕ → ℕ)
    (hP0 : (exprDecoP.run x).2 = Pd ++ wordExtras ws lab (exprDecoP.run x).1 ++ Q)
    (hturns : turnsProgram.run (x, ys) = privTurns ws (routeRail X) 𝐭𝐫 𝐬𝐥 𝐝𝐥 cb' Pd.length (exprDecoP.run x).1)
    (hPd : eraseDecorated Pd = ws) (hports : (exprDecoP.run x).1.PortsBelow ws.length)
    (hlp : ∀ e ∈ wordNodesFrom (exprDecoP.run x).1 0 0, ∀ l s t, e.2.2 = .table l s t → l ≠ 𝐭𝐫 →
      IslNodes ws 𝐬𝐥 𝐝𝐥 cb' (exprDecoP.run x).2 e.1 l t)
    {E₀ : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps₀ : List ℕ}
    (hE₀ : CExpr.expandVars 𝐗 (eraseDecorated (exprDecoP.run x).2) (exprDecoP.run x).1 = some (⟨[], [], E₀⟩, ps₀))
    (htrI : WordNodesFit 𝐓𝐋𝐔 𝐗 𝐖𝐒 (fun ρ J off => ∀ l s t, J = .table l s t → l = 𝐭𝐫 →
      ∃ i g fb, 𝐈𝐫 off = .ref i g fb ∧
        pw (eraseDecorated 𝐏𝐓) i (!fb) = typedWordAt 𝐓𝐋𝐔 (plusLo X 𝐑 𝐱) 𝐭𝐥 (portWordAt 𝐖𝐒 s)
          (leftLift (𝐓𝐋𝐔).σ ((portWordAt 𝐖𝐒 s).map (plusLo X 𝐑 𝐱)) ρ)) 1 (exprDecoP.run x).1 0) :
    NodesFit 𝐎𝐏 (CapShapeQ 𝐓𝐋𝐔 𝐖𝐒 (plusLo X 𝐑 𝐱) 𝐭𝐥 𝐏𝐓 𝐭𝐫 (routeRail X) 𝐎𝐫 𝐈𝐫) (exprDecoP.run x).1 ys 0 1 :=
  nodesFit_capShapeQ 𝐓𝐋𝐔 𝐖𝐒 (plusLo X 𝐑 𝐱) 𝐭𝐥 𝐏𝐓 𝐭𝐫 (routeRail X) 𝐎𝐫 𝐈𝐫 𝐎𝐫 (exprDecoP.run x).1 ys
    (kit_typed X B V cb exprDecoP slot0 vzP kappaP marksProgram turnsProgram insP tvP ivProgram leafFP hleafC vals₀ x ys Pd ws lab Q
      cb' hP0 hturns hPd hports hlp hE₀ htrI) (fun _ _ => rfl)

/-- **The strip oracle values of the oracle of the tuple** (the premise `hSO` of `kit_hN`), when the decorated
program of the input and the oracle table of the tuple are those of the evaluation expression
(`privRoot_stripOracle_privTurns`). -/
theorem kit_hSO (slot0 : (a : Fin (plusRD X 𝐑 𝐱).letters) → Fin ((plusRD X 𝐑 𝐱).readerCount a))
    (vzP : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (kappaP : Program (Ctx × List (Fin 𝐝)) (List 𝐇) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (liftBits 𝐇)))
    (marksProgram : Program (Ctx × List (Fin 𝐝)) (List ((ℕ × ℕ) × ℕ)) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
    (turnsProgram insP : Program (Ctx × List (Fin 𝐝)) (List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X 𝐑 𝐱) NB))))
    (tvP ivProgram : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (leafFP : Program ℕ Bool NB BB) (hleafC : ∀ l, leafFP.run l = coreLeafL 𝐤 l) (vals₀ : ℕ → (plusRD X 𝐑 𝐱).Perms)
    (x : Ctx) (ys : List (Fin 𝐝)) (Pd : DecoProgram) (ws : WordProgram) (lab : NodeLab (plusRD X 𝐑 𝐱))
    (Q : DecoProgram) (cb' : ℕ → ℕ)
    (hP0 : (exprDecoP.run x).2 = Pd ++ wordExtras ws lab (exprDecoP.run x).1 ++ Q)
    (hturns : turnsProgram.run (x, ys) = privTurns ws (routeRail X) 𝐭𝐫 𝐬𝐥 𝐝𝐥 cb' Pd.length (exprDecoP.run x).1)
    (hPd : eraseDecorated Pd = ws) (hports : (exprDecoP.run x).1.PortsBelow ws.length)
    (hlp : ∀ e ∈ wordNodesFrom (exprDecoP.run x).1 0 0, ∀ l s t, e.2.2 = .table l s t → l ≠ 𝐭𝐫 →
      IslNodes ws 𝐬𝐥 𝐝𝐥 cb' (exprDecoP.run x).2 e.1 l t)
    {E₀ : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps₀ : List ℕ}
    (hE₀ : CExpr.expandVars 𝐗 (eraseDecorated (exprDecoP.run x).2) (exprDecoP.run x).1 = some (⟨[], [], E₀⟩, ps₀)) :
    WordNodesFit 𝐓𝐋𝐔 𝐗 𝐖𝐒 (routeStripOracle 𝐃𝐩 𝐖𝐒 𝐭𝐫 𝐏𝐓 𝐃𝐓 𝐎𝐫) 1 (exprDecoP.run x).1 0 := by
  have hE := hE₀
  unfold plusTupOr
  rw [hturns]
  rw [hP0] at hE hlp ⊢
  exact privRoot_stripOracle_privTurns 𝐃𝐩 𝐡𝐝₀ 𝐡𝐫 ws 𝐭𝐫 𝐝𝐥 cb' 𝐭𝐥 (fun k => (tvP.run (x, ys)).getD k 1) Pd lab
    (exprDecoP.run x).1 Q (plusWord_hmate X 𝐑 𝐱) (plusWord_hdual X 𝐑 𝐱) _ (fun y l => plusWord_hlo X 𝐑 𝐱 y l) hPd
    hports (plusIslandX_htab X B V (routeRail X) ws) hlp (plusIslandC_strip_ne_trLabel X B V NT) (plusLo X 𝐑 𝐱) (kit_hso X B V cb exprDecoP NT x Pd ws lab Q hP0 hPd hports hE₀) _ hE

/-- **`privQS` holds at every node at a tuple of the domain** (the premise `hN` of `privTDWalkC_root`), when the
decorated program of the input and the oracle table of the tuple are those of the evaluation expression and the input
oracle reads the typed source words at the transports: `kit_hN` at `kit_hkind`, `kit_hfit`, `kit_hO` and `kit_hSO`. -/
theorem kit_hN_privTurns (slot0 : (a : Fin (plusRD X 𝐑 𝐱).letters) → Fin ((plusRD X 𝐑 𝐱).readerCount a))
    (vzP : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (kappaP : Program (Ctx × List (Fin 𝐝)) (List 𝐇) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (liftBits 𝐇)))
    (marksProgram : Program (Ctx × List (Fin 𝐝)) (List ((ℕ × ℕ) × ℕ)) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
    (turnsProgram insP : Program (Ctx × List (Fin 𝐝)) (List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X 𝐑 𝐱) NB))))
    (tvP ivProgram : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (leafFP : Program ℕ Bool NB BB) (hleafC : ∀ l, leafFP.run l = coreLeafL 𝐤 l) (vals₀ : ℕ → (plusRD X 𝐑 𝐱).Perms)
    (x : Ctx) (ys : List (Fin 𝐝)) (hslot0 : ∀ a, (slot0 a : ℕ) = 0) (Pd : DecoProgram) (ws : WordProgram) (lab : NodeLab (plusRD X 𝐑 𝐱))
    (Q : DecoProgram) (cb' : ℕ → ℕ)
    (hP0 : (exprDecoP.run x).2 = Pd ++ wordExtras ws lab (exprDecoP.run x).1 ++ Q)
    (hturns : turnsProgram.run (x, ys) = privTurns ws (routeRail X) 𝐭𝐫 𝐬𝐥 𝐝𝐥 cb' Pd.length (exprDecoP.run x).1)
    (hPd : eraseDecorated Pd = ws) (hports : (exprDecoP.run x).1.PortsBelow ws.length)
    (hlp : ∀ e ∈ wordNodesFrom (exprDecoP.run x).1 0 0, ∀ l s t, e.2.2 = .table l s t → l ≠ 𝐭𝐫 →
      IslNodes ws 𝐬𝐥 𝐝𝐥 cb' (exprDecoP.run x).2 e.1 l t)
    {E₀ : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps₀ : List ℕ}
    (hE₀ : CExpr.expandVars 𝐗 (eraseDecorated (exprDecoP.run x).2) (exprDecoP.run x).1 = some (⟨[], [], E₀⟩, ps₀))
    (htrI : WordNodesFit 𝐓𝐋𝐔 𝐗 𝐖𝐒 (fun ρ J off => ∀ l s t, J = .table l s t → l = 𝐭𝐫 →
      ∃ i g fb, 𝐈𝐫 off = .ref i g fb ∧
        pw (eraseDecorated 𝐏𝐓) i (!fb) = typedWordAt 𝐓𝐋𝐔 (plusLo X 𝐑 𝐱) 𝐭𝐥 (portWordAt 𝐖𝐒 s)
          (leftLift (𝐓𝐋𝐔).σ ((portWordAt 𝐖𝐒 s).map (plusLo X 𝐑 𝐱)) ρ)) 1 (exprDecoP.run x).1 0)
    (z : Fin ps₀.length → Fin 𝐝) (hys : ys = List.ofFn z) (hd : (𝐝𝐨𝐦).run (x, ys) = true) :
    NodesFit 𝐎𝐏 (privQS 𝐃𝐩 𝐫𝐝 (plusAct X 𝐑 𝐱) 𝐏𝐓 𝐃𝐓 𝐡𝐝₀ 𝐖𝐒 𝐭𝐫 (readerCount_le_textLabelCount 𝐑𝐓)
      𝐜𝐨𝐝𝐞 (plusTwist X 𝐑 𝐱) (plusTD X 𝐑 𝐱).lo 𝐭𝐥 (plusReaders_le X 𝐑 𝐱) 𝐰𝐩 𝐎𝐫 𝐈𝐫) (exprDecoP.run x).1 ys 0 1 :=
  kit_hN X B V cb exprDecoP letterP letter_run NT slot0 vzP kappaP marksProgram turnsProgram insP tvP ivProgram leafFP
    vals₀ x hE₀ z ys hys hd
    (kit_hkind X B V cb exprDecoP turnsProgram x ys Pd ws lab Q cb' hP0 hturns hPd hports hlp hE₀)
    (kit_hfit X B V cb exprDecoP NT slot0 vzP kappaP marksProgram turnsProgram insP tvP ivProgram leafFP hleafC vals₀ x ys hslot0 Pd ws
      lab Q cb' hP0 hturns hPd hports hlp hE₀)
    (kit_hO X B V cb exprDecoP slot0 vzP kappaP marksProgram turnsProgram insP tvP ivProgram leafFP hleafC vals₀ x ys Pd ws lab Q cb'
      hP0 hturns hPd hports hlp hE₀ htrI)
    (kit_hSO X B V cb exprDecoP NT slot0 vzP kappaP marksProgram turnsProgram insP tvP ivProgram leafFP hleafC vals₀ x ys Pd ws lab Q cb'
      hP0 hturns hPd hports hlp hE₀)

/-- **The letters of the oracle table of the tuple fit the turn coordinates at every word node** (the premise `hlet` of
the data of an entry), when the decorated program of the input and the oracle table of the tuple are those of the
evaluation expression (`hlet_privTurns`). -/
theorem kit_hlet (turnsProgram : Program (Ctx × List (Fin 𝐝)) (List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X 𝐑 𝐱) NB))))
    (x : Ctx) (ys : List (Fin 𝐝)) (Pd : DecoProgram) (ws : WordProgram) (lab : NodeLab (plusRD X 𝐑 𝐱))
    (Q : DecoProgram) (cb' : ℕ → ℕ)
    (hP0 : (exprDecoP.run x).2 = Pd ++ wordExtras ws lab (exprDecoP.run x).1 ++ Q)
    (hturns : turnsProgram.run (x, ys) = privTurns ws (routeRail X) 𝐭𝐫 𝐬𝐥 𝐝𝐥 cb' Pd.length (exprDecoP.run x).1)
    (hPd : eraseDecorated Pd = ws) (hports : (exprDecoP.run x).1.PortsBelow ws.length)
    (hlp : ∀ e ∈ wordNodesFrom (exprDecoP.run x).1 0 0, ∀ l s t, e.2.2 = .table l s t → l ≠ 𝐭𝐫 →
      IslNodes ws 𝐬𝐥 𝐝𝐥 cb' (exprDecoP.run x).2 e.1 l t) :
    WordNodesFit 𝐓𝐋𝐔 𝐗 𝐖𝐒 (fun _ J off =>
      NodeLetterFit 𝐗 𝐖𝐒 𝐰𝐩 (turnsProgram.run (x, ys)) (exprDecoP.run x).2 J off) 1 (exprDecoP.run x).1 0 := by
  rw [hturns]
  rw [hP0] at hlp ⊢
  exact hlet_privTurns (routeRail X) 𝐭𝐫 𝐬𝐥 𝐝𝐥 cb' 𝐗 𝐓𝐋𝐔 (fun _ => rfl) (fun a => readSlots_letterCupOf _ _ a)
    (fun _ => rfl) (fun a => readSlots_letterCapOf _ _ a) Pd lab (exprDecoP.run x).1 Q hPd hports
    (plusIslandX_htab X B V (routeRail X) ws) hlp 1

/-- **The oracle table of the tuple refers to one letter at every table node off the strips** (the premise `hone` of
the data of an entry), when the decorated program of the input and the oracle table of the tuple are those of the
evaluation expression (`hone_privTurns`). -/
theorem kit_hone (turnsProgram : Program (Ctx × List (Fin 𝐝)) (List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X 𝐑 𝐱) NB))))
    (x : Ctx) (ys : List (Fin 𝐝)) (Pd : DecoProgram) (ws : WordProgram) (lab : NodeLab (plusRD X 𝐑 𝐱))
    (Q : DecoProgram) (cb' : ℕ → ℕ)
    (hP0 : (exprDecoP.run x).2 = Pd ++ wordExtras ws lab (exprDecoP.run x).1 ++ Q)
    (hturns : turnsProgram.run (x, ys) = privTurns ws (routeRail X) 𝐭𝐫 𝐬𝐥 𝐝𝐥 cb' Pd.length (exprDecoP.run x).1)
    (hlp : ∀ e ∈ wordNodesFrom (exprDecoP.run x).1 0 0, ∀ l s t, e.2.2 = .table l s t → l ≠ 𝐭𝐫 →
      IslNodes ws 𝐬𝐥 𝐝𝐥 cb' (exprDecoP.run x).2 e.1 l t) :
    WordNodesFit 𝐓𝐋𝐔 𝐗 𝐖𝐒 (fun _ J off => ∀ l s t, J = .table l s t → 𝐬𝐥 l = false →
      RefsOneLetter (exprDecoP.run x).2 (((turnsProgram.run (x, ys)).lookup off).getD (.lit []))) 1 (exprDecoP.run x).1 0 := by
  rw [hturns]
  rw [hP0] at hlp ⊢
  exact hone_privTurns ws (routeRail X) 𝐭𝐫 𝐬𝐥 𝐝𝐥 cb' 𝐓𝐋𝐔 𝐗 _ Pd lab (exprDecoP.run x).1 Q hlp 1

end Open

end SymPlGH.Paper.Section14Record
