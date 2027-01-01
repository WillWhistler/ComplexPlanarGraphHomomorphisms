module

public import SymPlGH.Paper.Section14RecordPlusEntryTupleKitCore
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslPIslands
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandsMatP
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslandsKept
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkSFields
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkSIsland
public import SymPlGH.Even.Direct.TD.TDCoreOutputs
public import SymPlGH.Even.Direct.TD.TDStripProg
public import SymPlGH.Even.Direct.TD.TDKfOutputs

/-!
# The premises of the data of an entry of `D⁺` at a tuple at the island data of the kit (Lemma 14.37)

At the kit the island cores of the walk of an entry of `D⁺` are those of the island data `plusIslandC`: the hook of
the island cores is `plusIslPI` (at the coupon matrix of the islands), the outputs of the table nodes are read by the dispatch `tabOPK` of the transports,
the strips (`stripOP`) and the other island-core entries (`kfOP`, at the constant reading), the island test is
`plusIslandTokP`, no coupon is carried, the island cores are the composites whose first arm is a table entry at a
closure label, the probe evaluator reads the kept table of the island data at the lesser of its key bound and the
bound of the ports of the islands (`plusIslandK`), the strips are read in pairs with their references, and the port permutations of the expansions over the kept table are those over the
table (`PlusTupKitIsl`).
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
/-- The typed decorated program of the input. -/
local notation "𝐏𝐓" => typedDecoProgram 𝐓𝐋𝐔 (plusLo X 𝐑 𝐱) 𝐭𝐥 (exprDecoP.run x).2
/-- The reading at the typed datum of the input and the tuple. -/
local notation "𝐃𝐓" => tdReading (marksReading (plusLo X 𝐑 𝐱) slot0 (marksProgram.run (x, ys)) ys vals₀)
  (plusTD X 𝐑 𝐱).lo (routeUntyped X 𝐑) (plusUntyped_readerCountT X 𝐑 𝐱) (fun h => (vzP.run (x, ys)).getD h 1)
  (exprDecoP.run x).2 (plusAct X 𝐑 𝐱) (fun i => (kappaP.run (x, ys)).getD i 1)
/-- The bound of the ports of the island-core entries. -/
local notation "𝐊𝐈" => max 𝐃𝐩.K ((𝐃𝐩.locals ++ 𝐃𝐩.leafEntries).foldr (fun y m => max m (max y.2.1.length
  y.2.2.length)) 0)

/-- **The program of the strip outputs of the walk of an entry of `D⁺` at the kit.** -/
def plusStripOP :=
  stripOP (R₀ := plusRD X 𝐑 𝐱) 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusGl X 𝐑) 𝐝 𝐓𝐋𝐔 𝐫𝐝 𝐡𝐫 (routeUntyped X 𝐑)
    (fun b => (plusUntyped_readerCountT X 𝐑 𝐱 b).symm) 𝐊𝐈

/-- **The constant reading of the typed datum of `D⁺`**: the typed letters, the first slot of every letter and the
unit decoration values. -/
def plusConstReading : DecoReading 𝐑𝐓 :=
  ⟨(plusTD X 𝐑 𝐱).lo, fun _ a => ⟨0, plusTD_readerCount_posT X 𝐑 𝐱 a⟩, fun _ => 1⟩

/-- **The program of the island-core entries of the walk of an entry of `D⁺` at the kit**, at the constant
reading. -/
def plusKfOP :=
  kfOP 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusGl X 𝐑) 𝐝 𝐓𝐋𝐔 𝐫𝐝 𝐡𝐫 (routeUntyped X 𝐑)
    (fun b => (plusUntyped_readerCountT X 𝐑 𝐱 b).symm) (plusConstReading X B V) (plusTypedImage X 𝐑 𝐱)
    (plusLo X 𝐑 𝐱) 𝐭𝐥 (plusIslandTableI X B V) (plusCouponOutS X 𝐑 𝐱) (readerCount_le_textLabelCount 𝐑𝐓)
    (𝐃𝐩.locals ++ 𝐃𝐩.leafEntries) (𝐃𝐩.keyK (routeRail X))
    ((𝐃𝐩.locals ++ 𝐃𝐩.leafEntries).foldr (fun y m => max m (((plusIslandTableI X B V y.1 y.2.1 y.2.2).map
      fun e => (readSlots e).length).getD 0)) 0) (𝐃𝐩.keyK (routeRail X))

/-- **The program of the outputs of the table nodes of the walk of an entry of `D⁺` at the kit**: the dispatch of the
transports, the strips and the other island-core entries, after the retyping of the frame. -/
def plusTabOP (s₀ : Σ a : Fin 𝐑𝐓.letters, Fin (𝐑𝐓.readerCount a)) :=
  (tabOPK 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusGl X 𝐑) (plusRD X 𝐑 𝐱) 𝐝 𝐓𝐋𝐔 (routeUntyped X 𝐑)
    (plusClStrandP X 𝐑 𝐱) s₀ (plusTrLabel X 𝐑) (routeStripLP (𝕋) (𝕋).islandLabel) (plusStripOP X B V Gx Γ k val hval NT)
    (plusKfOP X B V Gx Γ k val hval NT)).comp
    (rtFrProgram 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusGl X 𝐑) (plusRD X 𝐑 𝐱) 𝐝 𝐓𝐋𝐔 𝐫𝐝 𝐡𝐫 (routeUntyped X 𝐑)
      (fun b => (plusUntyped_readerCountT X 𝐑 𝐱 b).symm) (plusAct X 𝐑 𝐱))

set_option maxHeartbeats 2000000 in
/-- **The premises of the data of an entry of `D⁺` at a tuple at the island data of the kit**: `PlusTupKitCore` at
the hook `plusIslPI`, the table outputs `plusTabOP`, the island test `plusIslandTokP` (reading the island cores,
`plusIslandTokP_tokens`, no leaf an island core, `isIslandC_leaf`), no carried coupon, the kept table of the island
data at the lesser of its key bound and `plusIslandK`, the strips read in pairs with their references, and the port permutations of the expansions
over the kept table (`plusKept_inPC`, `plusKept_outPC`). -/
def PlusTupKitIsl (s₀ : Σ a : Fin 𝐑𝐓.letters, Fin (𝐑𝐓.readerCount a)) (KT Cw ew : ℕ) (Ks KB : ℕ) (hKs : 1 ≤ Ks)
    (slot0 : (a : Fin (plusRD X 𝐑 𝐱).letters) → Fin ((plusRD X 𝐑 𝐱).readerCount a)) (loProgram : _) (hlo : _) (vzP : _)
    (kappaP : _) (marksProgram : _) (turnsProgram : _) (insP : _) (tvP : _) (ivProgram : _) (leafFP : Program ℕ Bool NB BB)
    (hleafC : ∀ l, leafFP.run l = coreLeafL 𝐤 l)
    (vals₀ : ℕ → (plusRD X 𝐑 𝐱).Perms) (hexpP0 : _) (x : Ctx) (ys : List (Fin 𝐝))
    (Qn Qb Qo : CExpr (plusRD X 𝐑 𝐱).signature → List (Fin 𝐝) → ℕ → 𝐇 → Prop) (hy : _) (hHO : _)
    (LH : _) (SH : _) (PH : _) (HPA : _) (htop : _) (hcf : _) (hbrP : _) (TL : _)
    (hout : _) (hC0 : _) (hLWtab : _) (hLWstrip : _)
    {E : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v} {ps : List ℕ} (hE : _) (hlet : _) (hone : _)
    (hrtP : _) (hislP : _) (hCw : _) (hew : _) (hbank : _) (hCwB : _) (ho : _) (hQn : _)
    (hQo : _) (hlay : _) (hntT : _) (hstripOT : _) (hkfOT : _) :=
  PlusTupKitCore X B V Gx Γ k val hval cb wsOf cOf exprDecoP letterP letter_run
    (plusIslPI X B V Gx Γ k val hval NT) (plusTabOP X B V Gx Γ k val hval NT s₀) (plusIslandTokP X B V)
    (fun _ => false) s₀ KT Cw ew Ks KB hKs slot0 loProgram hlo vzP kappaP marksProgram turnsProgram insP tvP ivProgram leafFP hleafC vals₀
    hexpP0 x ys Qn Qb Qo hy (isIslandC (coreCloseL 𝐤)) hHO 𝐃𝐩.keptTable
    (fun g σ => StripPairW (eraseDecorated (exprDecoP.run x).2) 𝐃𝐩.stripL g (DecoSel.den 𝐏𝐓 𝐃𝐓 σ) ∧
      StripRefAt (eraseDecorated (exprDecoP.run x).2) 𝐏𝐓 (fun y => routeUntyped X 𝐑 (𝐃𝐓.lo y)) 𝐃𝐩.stripL
        𝐃𝐩.stripOf g σ)
    (min (𝐃𝐩.keyK (routeRail X)) (plusIslandK X 𝐑 𝐱)) LH SH PH HPA
    (plusKept_inPC X B V 𝐃𝐩 (routeRail X) 𝐓𝐋𝐔 (eraseDecorated (exprDecoP.run x).2))
    (plusKept_outPC X B V 𝐃𝐩 (routeRail X) 𝐓𝐋𝐔 (eraseDecorated (exprDecoP.run x).2))
    (le_min (𝐃𝐩.one_le_keyK (routeRail X)) (one_le_plusIslandK X 𝐑 𝐱)) htop hcf hbrP (plusIslandTokP_tokens X B V) TL hout hC0 hLWtab hLWstrip
    (E := E) (ps := ps) hE hlet hone (isIslandC_leaf _) hrtP hislP hCw hew hbank hCwB ho hQn hQo hlay hntT
    (plusStripOP X B V Gx Γ k val hval NT) (plusKfOP X B V Gx Γ k val hval NT) rfl hstripOT hkfOT

end Open

end SymPlGH.Paper.Section14Record
