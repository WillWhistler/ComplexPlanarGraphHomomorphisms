module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivTupWalk
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkSStripOut
public import SymPlGH.Paper.Section14RecordPlusEntryDecoBase

/-!
# The premises of the data of an entry of `D⁺` at a tuple: the strips and transports of the walk (Lemma 14.37)

Under the walk of the private expression (`PlusTupKitWalk`), along the outputs of the island cores: no transport is
reached (the tables of the cores are off the transport label), the frame program retypes the input of every word leaf
on the table of the environment at the base (`plusEnvFacts`), and the output port word of every strip table exceeds
the runs of its oracle value by at most the bound of the ports of the island data (`PlusTupKitStrip`).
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
/-- The program of the typed letters. -/
local notation "𝐭𝐥𝐏" => routeTypedLetterProgram (routeKeyData X 𝐑).names (routePerm X)
/-- The leaf program of the tables. -/
local notation "𝐥𝐟𝐏" => routeLeafTDP (𝐓𝐛) (plusWL X 𝐑 𝐱) (EvenProg.scalarLedgerOps Γ k)
/-- The carrying coupons of the typed datum. -/
local notation "𝐜𝐫" => plusCarriesT X 𝐑 𝐱 (plusCarries X 𝐑 𝐱) (plusSmT X 𝐑 𝐱)
/-- The leaves of the typed datum. -/
local notation "𝐥𝐟" => plusLeafTD X 𝐑 𝐱 𝐓𝐛
/-- The fallback of the read cups. -/
local notation "𝐜𝐮𝐩𝐅" => plusCupFbP X 𝐑 𝐱 (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusCarriesT X 𝐑 𝐱 (plusCarries X 𝐑 𝐱)
  (plusSmT X 𝐑 𝐱)) (plusTD X 𝐑 𝐱).lo ((plusTD X 𝐑 𝐱).lo_dual_datum (f := 𝐟) (conj := 𝐜)) (fun _ _ _ => none)
/-- The fallback of the read caps. -/
local notation "𝐜𝐚𝐩𝐅" => plusCapFbP X 𝐑 𝐱 (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusCarriesT X 𝐑 𝐱 (plusCarries X 𝐑 𝐱)
  (plusSmT X 𝐑 𝐱)) (plusTD X 𝐑 𝐱).lo ((plusTD X 𝐑 𝐱).lo_dual_datum (f := 𝐟) (conj := 𝐜)) (plusTD_capsForced X 𝐑 𝐱)
  (fun _ _ _ => none)
/-- The fallback of the transports. -/
local notation "𝐭𝐫𝐅" => plusTrFbStrandP X 𝐑 𝐱 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusStateTpS X 𝐑 𝐱)
  (plusStateTpS_input X 𝐑 𝐱) (plusStateTpS_output X 𝐑 𝐱) (plusCouponOutS X 𝐑 𝐱) 𝐜𝐫 𝐥𝐟
/-- The weight of the fallbacks. -/
local notation "𝐅𝐖" => plusFbStrandW X 𝐑 𝐱 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusStateTpS X 𝐑 𝐱)
  (plusStateTpS_input X 𝐑 𝐱) (plusStateTpS_output X 𝐑 𝐱) (plusCouponOutS X 𝐑 𝐱) 𝐜𝐫 𝐥𝐟 (plusTD_capsForced X 𝐑 𝐱)
/-- The base program of the walk at the programs of the values, twists, marks, oracle tables and leaf flags. -/
local notation "𝐁𝐏" => plusBaseP 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusGl X 𝐑) 𝐜𝐨𝐝𝐞 (plusTrStrandP X 𝐑) 𝐥𝐟𝐏
  (routeLeafTDLK (𝐓𝐛) (plusWL X 𝐑 𝐱) (EvenProg.scalarLedgerOps Γ k)) 𝐜𝐮𝐩𝐅 𝐜𝐚𝐩𝐅 (plusClStrandP X 𝐑 𝐱) 𝐭𝐫𝐅 𝐅𝐖 Ks
    KB 𝐓𝐋𝐔 𝐡𝐫 𝐗 letterP letter_run 𝐭𝐥 𝐭𝐥𝐏 (fun y l => routeTypedLetterProgram_run (routeKeyData X 𝐑).names (routePerm X)
      (routeDatumAt X 𝐑) y l) (plusAct X 𝐑 𝐱) slot0 loProgram cb exprDecoP vzP kappaP marksProgram turnsProgram insP tvP ivProgram leafFP


/-- The decorated program of the input. -/
local notation "𝐏𝟎" => (exprDecoP.run x).2
/-- The reading of the marks of the variables at the tuple. -/
local notation "𝐃𝟎" => marksReading (plusLo X 𝐑 𝐱) slot0 (marksProgram.run (x, ys)) ys vals₀
/-- The values of the decorations. -/
local notation "𝐯𝐳" => fun h => (vzP.run (x, ys)).getD h 1
/-- The twists of the decorations. -/
local notation "𝛋" => fun i => (kappaP.run (x, ys)).getD i 1
/-- The environment of the walk at the base. -/
local notation "𝐞𝐧𝐯" => ((((exprDecoP.run x).1.tokens, EvenProg.recsOf (textLabelCode (plusRD X 𝐑 𝐱))
  (eraseDecorated 𝐏𝟎) [] (exprDecoP.run x).1 0 0), ys), ((EvenProg.liftRecsOf 𝐓𝐋𝐔 𝐗 (eraseDecorated 𝐏𝟎)
    𝐜𝐨𝐝𝐞 (plusAct X 𝐑 𝐱) ys (exprDecoP.run x).1 0, wordPermTable 𝐓𝐋𝐔 𝐗 (eraseDecorated 𝐏𝟎)),
      (𝐁𝐏).run (x, ys)))
set_option maxRecDepth 8000
/-- The facts of the environment of the walk at the base. -/
local notation "𝐄𝐅" => plusEnvFacts 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusGl X 𝐑) (plusRD X 𝐑 𝐱) 𝐇 𝐝 𝐓𝐋𝐔
  (routeUntyped X 𝐑) 𝐗 letterP letter_run 𝐜𝐨𝐝𝐞 (textLabelCode (plusRD X 𝐑 𝐱)) (plusAct X 𝐑 𝐱) 𝐭𝐥
  (plusTD X 𝐑 𝐱).lo 𝐃𝟎 (plusUntyped_readerCountT X 𝐑 𝐱) 𝐯𝐳 𝛋 (plusWord_hmate X 𝐑 𝐱) (plusWord_hdual X 𝐑 𝐱)
  (plusWord_hlo X 𝐑 𝐱) (plusUntyped_loT X 𝐑 𝐱) 𝐏𝟎 (exprDecoP.run x).1 ys ((𝐁𝐏).run (x, ys))
  (EvenProg.envLP_run ..) Ks
  (plusBaseCtx_plusBaseP 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusGl X 𝐑) 𝐜𝐨𝐝𝐞 (plusTrStrandP X 𝐑) 𝐥𝐟𝐏
    (routeLeafTDLK (𝐓𝐛) (plusWL X 𝐑 𝐱) (EvenProg.scalarLedgerOps Γ k)) 𝐜𝐮𝐩𝐅 𝐜𝐚𝐩𝐅 (plusClStrandP X 𝐑 𝐱) 𝐭𝐫𝐅 𝐅𝐖 Ks KB
    𝐓𝐋𝐔 𝐡𝐫 𝐗 letterP letter_run 𝐭𝐥 𝐭𝐥𝐏 (fun y l => routeTypedLetterProgram_run (routeKeyData X 𝐑).names (routePerm X)
      (routeDatumAt X 𝐑) y l) (plusAct X 𝐑 𝐱) slot0 loProgram cb exprDecoP vzP kappaP marksProgram
    turnsProgram insP tvP ivProgram leafFP hlo (plusUntyped_readerCountT X 𝐑 𝐱) (plusWord_hlo X 𝐑 𝐱) (plusUntyped_loT X 𝐑 𝐱)
    (plusWord_hdual X 𝐑 𝐱) (plusWord_hmate X 𝐑 𝐱) hKs vals₀ x ys)
/-- The condition of the walk at the nodes of the island cores. -/
local notation "𝐐𝐨" => privQo 𝐃𝐩 𝐫𝐝 (plusAct X 𝐑 𝐱) 𝐏𝐓 𝐃𝐓 𝐡𝐝₀ 𝐖𝐒 (plusTrLabel X 𝐑) (readerCount_le_textLabelCount 𝐑𝐓)
  𝐜𝐨𝐝𝐞 (plusTwist X 𝐑 𝐱) (plusTD X 𝐑 𝐱).lo 𝐭𝐥 (plusReaders_le X 𝐑 𝐱) 𝐰𝐩 (routeUntyped X 𝐑) 𝐎𝐫 𝐈𝐫

set_option maxHeartbeats 4000000 in
/-- **The premises of the data of an entry of `D⁺` at a tuple with the strips and transports of the walk**:
`PlusTupKitWalk` with no transport reached along the outputs of the island cores (`tupleOpen_hntT`: the tables of the
cores are off the transport label), the frame program retyping the input of every word leaf (`tupleOpen_hrtP` on the
facts of the environment at the base, `plusEnvFacts`), and the output port words of the strip tables bounded by the
runs of their oracle values and the bound of the ports of the island data (`tupleOpen_hLWstrip`,
`RouteIslandC.privQo_stripPort`). -/
def PlusTupKitStrip (s₀ : Σ a : Fin 𝐑𝐓.letters, Fin (𝐑𝐓.readerCount a)) (KT Cw ew : ℕ) (Ks KB : ℕ) (hKs : 1 ≤ Ks)
    (slot0 : (a : Fin (plusRD X 𝐑 𝐱).letters) → Fin ((plusRD X 𝐑 𝐱).readerCount a)) (loProgram : _) (hlo : _) (vzP : _)
    (kappaP : _) (marksProgram : _) (turnsProgram : _) (insP : _) (tvP : _) (ivProgram : _) (leafFP : Program ℕ Bool NB BB)
    (hleafC : ∀ l, leafFP.run l = coreLeafL 𝐤 l)
    (vals₀ : ℕ → (plusRD X 𝐑 𝐱).Perms) (hexpP0 : _) (x : Ctx) (ys : List (Fin 𝐝)) (hy : _) (hHO : _)
    (LH : _) (SH : _) (PH : _) (HPA : _) (hcf : _) (hbrP : _)
    (hN : _) (hCap : _) (hTL : _) (hSR : _) (hin : _) (hct : _) (hcaps : _) (h0 : _)
    (hLWtab : _) (hKb : _)
    {E : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v} {ps : List ℕ} (hE : _) (hlet : _) (hone : _)
    (hislP : _) (hCw : _) (hew : _) (ho : _) (hlay : _) (hstripOT : _) (hkfOT : _) :=
  PlusTupKitWalk X B V Gx Γ k val hval cb wsOf cOf exprDecoP letterP letter_run NT s₀ KT Cw ew Ks KB hKs slot0 loProgram
    hlo vzP kappaP marksProgram turnsProgram insP tvP ivProgram leafFP hleafC vals₀ hexpP0 x ys hy hHO LH SH PH HPA hcf hbrP
    hN hCap hTL hSR hin hct hcaps h0 hLWtab
    (tupleOpen_hLWstrip (Tb := 𝐓𝐛) (LB := EvenProg.scalarLedgerOps Γ k) (Gl := plusGl X 𝐑) (R₀ := plusRD X 𝐑 𝐱)
      (H := 𝐇) (d := 𝐝) (T := 𝐓𝐋𝐔) (readers := 𝐫𝐝) (hreaders := 𝐡𝐫) (un := routeUntyped X 𝐑)
      (hun := fun b => (plusUntyped_readerCountT X 𝐑 𝐱 b).symm) (act := plusAct X 𝐑 𝐱) (xl := plusLo X 𝐑 𝐱)
      (tl := 𝐭𝐥) (loT := (plusTD X 𝐑 𝐱).lo) (hτ := plusSlotTwist X 𝐑 𝐱) (hcount := plusUntyped_readerCountT X 𝐑 𝐱)
      (hunlo := plusUntyped_loT X 𝐑 𝐱) (hlo := plusWord_hlo X 𝐑 𝐱) (hdual := plusWord_hdual X 𝐑 𝐱)
      (hmate := plusWord_hmate X 𝐑 𝐱) (hS := plusActsOnSorts X 𝐑 𝐱) (trLabel := plusTrLabel X 𝐑)
      (lo₀ := plusLo X 𝐑 𝐱) (hd₀ := 𝐡𝐝₀) (rail := routeRail X) (table₀ := plusIslandTableI X B V)
      (stripL := coreStripL 𝐤) (KT := KT) (ys := ys) (P₀ := 𝐏𝟎) (P₁ := 𝐏𝟎) (D₀ := 𝐃𝟎) (vz := 𝐯𝐳) (κ := 𝛋)
      (Or := 𝐎𝐫) (Qo := 𝐐𝐨) (c := (exprDecoP.run x).1) (e := 𝐞𝐧𝐯) (Kb := 𝐃𝐩.K) (hKb := hKb)
      (hSp := 𝐃𝐩.privQo_stripPort 𝐫𝐝 (routeUntyped X 𝐑) (plusAct X 𝐑 𝐱) 𝐡𝐝₀ 𝐖𝐒 (plusTrLabel X 𝐑)
        (readerCount_le_textLabelCount 𝐑𝐓) 𝐜𝐨𝐝𝐞 (plusTwist X 𝐑 𝐱) (plusTD X 𝐑 𝐱).lo 𝐭𝐥 (plusReaders_le X 𝐑 𝐱) 𝐰𝐩
        (PT := 𝐏𝐓) (DT := 𝐃𝐓) 𝐎𝐫 𝐈𝐫))
    (E := E) (ps := ps) hE hlet hone
    (tupleOpen_hrtP (Tb := 𝐓𝐛) (LB := EvenProg.scalarLedgerOps Γ k) (Gl := plusGl X 𝐑) (R₀ := plusRD X 𝐑 𝐱)
      (H := 𝐇) (d := 𝐝) (T := 𝐓𝐋𝐔) (readers := 𝐫𝐝) (hreaders := 𝐡𝐫) (un := routeUntyped X 𝐑)
      (hun := fun b => (plusUntyped_readerCountT X 𝐑 𝐱 b).symm) (act := plusAct X 𝐑 𝐱) (xl := plusLo X 𝐑 𝐱)
      (tl := 𝐭𝐥) (loT := (plusTD X 𝐑 𝐱).lo) (hτ := plusSlotTwist X 𝐑 𝐱) (hcount := plusUntyped_readerCountT X 𝐑 𝐱)
      (hunlo := plusUntyped_loT X 𝐑 𝐱) (hlo := plusWord_hlo X 𝐑 𝐱) (hdual := plusWord_hdual X 𝐑 𝐱)
      (hmate := plusWord_hmate X 𝐑 𝐱) (hS := plusActsOnSorts X 𝐑 𝐱) (lo₀ := plusLo X 𝐑 𝐱) (hd₀ := 𝐡𝐝₀)
      (rail := routeRail X) (table₀ := plusIslandTableI X B V) (ys := ys) (P₀ := 𝐏𝟎) (P₁ := 𝐏𝟎) (D₀ := 𝐃𝟎)
      (vz := 𝐯𝐳) (κ := 𝛋) (Qo := 𝐐𝐨) (c := (exprDecoP.run x).1) (e := 𝐞𝐧𝐯) (hact1 := plusAct_one X 𝐑 𝐱)
      (htab := (𝐄𝐅).1) (hctx := (𝐄𝐅).2.1))
    hislP hCw hew ho hlay
    (tupleOpen_hntT (R₀ := plusRD X 𝐑 𝐱) (H := 𝐇) (d := 𝐝) (T := 𝐓𝐋𝐔) (readers := 𝐫𝐝) (hreaders := 𝐡𝐫)
      (un := routeUntyped X 𝐑) (hun := fun b => (plusUntyped_readerCountT X 𝐑 𝐱 b).symm) (act := plusAct X 𝐑 𝐱)
      (xl := plusLo X 𝐑 𝐱) (tl := 𝐭𝐥) (loT := (plusTD X 𝐑 𝐱).lo) (hτ := plusSlotTwist X 𝐑 𝐱)
      (hcount := plusUntyped_readerCountT X 𝐑 𝐱) (hunlo := plusUntyped_loT X 𝐑 𝐱) (hlo := plusWord_hlo X 𝐑 𝐱)
      (hdual := plusWord_hdual X 𝐑 𝐱) (hmate := plusWord_hmate X 𝐑 𝐱) (hS := plusActsOnSorts X 𝐑 𝐱)
      (trLabel := plusTrLabel X 𝐑) (lo₀ := plusLo X 𝐑 𝐱) (hd₀ := 𝐡𝐝₀) (rail := routeRail X)
      (table₀ := plusIslandTableI X B V) (ys := ys) (P₀ := 𝐏𝟎) (P₁ := 𝐏𝟎) (D₀ := 𝐃𝟎) (vz := 𝐯𝐳) (κ := 𝛋)
      (Qo := 𝐐𝐨) (c := (exprDecoP.run x).1) (hQ := fun _ _ _ _ _ _ hq => hq.2.1.1))
    hstripOT hkfOT

end Open

end SymPlGH.Paper.Section14Record
