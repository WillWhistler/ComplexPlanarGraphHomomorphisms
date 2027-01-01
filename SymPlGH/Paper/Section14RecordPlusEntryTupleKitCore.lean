module

public import SymPlGH.Paper.Section14RecordPlusEntryTupleKit
public import SymPlGH.Even.Direct.Route.RouteLeafLabels

/-!
# The premises of the data of an entry of `D⁺` at a tuple at the kit, at the core label classes (Lemma 14.37)

At the kit the island cores of the walk of an entry of `D⁺` are read at the label classes of the core kinds of the
island labels of the route: strips, closures, local coupons and leaves (`coreStripL`, `coreCloseL`, `coreLocalL`,
`coreLeafL`). The strips are disjoint from the closures and the local coupons, the strip labels are read by their
program, and no leaf is a strip: `PlusTupKitCore`.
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

variable
  (islP : Program (WEnvL 𝐓𝐛 (plusGl X 𝐑) (plusRD X 𝐑 𝐱) 𝐇 𝐝 × (WFrame (LiftSt 𝐇 𝐑𝐓.Perms) (List (Tok 𝐑𝐓 × (𝐇 × 𝐇))) ×
      List (Tok 𝐑𝐓 × (𝐇 × 𝐇)))) (Fin (plusML X 𝐑 𝐱).blocks → 𝐓𝐛.Entry)
    (prodBitEncoding (wenvLBits 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusGl X 𝐑) (plusRD X 𝐑 𝐱) 𝐇 𝐝)
      (prodBitEncoding (wgFrBits (liftStBits 𝐑𝐓 𝐇) (aToksBits 𝐑𝐓 𝐇)) (aToksBits 𝐑𝐓 𝐇)))
    (colBits 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k)))
  (tabOP : Program (WEnvL 𝐓𝐛 (plusGl X 𝐑) (plusRD X 𝐑 𝐱) 𝐇 𝐝 × WFrame (LiftSt 𝐇 𝐑𝐓.Perms) (List (Tok 𝐑𝐓 × (𝐇 × 𝐇))))
    (List (Tok 𝐑𝐓 × (𝐇 × 𝐇)))
    (prodBitEncoding (wenvLBits 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusGl X 𝐑) (plusRD X 𝐑 𝐱) 𝐇 𝐝)
      (wgFrBits (liftStBits 𝐑𝐓 𝐇) (aToksBits 𝐑𝐓 𝐇))) (aToksBits 𝐑𝐓 𝐇))
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (carriesC : Fin (plusRD X 𝐑 𝐱).signature.coupons → Bool)


section Open

attribute [local irreducible] plusCore plusTD

/-- The typed letters. -/
local notation "𝐭𝐥" => routeTypedLetter (routeKeyData X 𝐑).names (routePerm X)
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
local notation "𝐁𝐏" => plusBaseP 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusGl X 𝐑) 𝐜𝐨𝐝𝐞 (plusTrStrandP X R) 𝐥𝐟𝐏
  (routeLeafTDLK (𝐓𝐛) (plusWL X 𝐑 𝐱) (EvenProg.scalarLedgerOps Γ k)) 𝐜𝐮𝐩𝐅 𝐜𝐚𝐩𝐅 (plusClStrandP X 𝐑 𝐱) 𝐭𝐫𝐅 𝐅𝐖 Ks
    KB 𝐓𝐋𝐔 𝐡𝐫 𝐗 letterP letter_run 𝐭𝐥 𝐭𝐥𝐏 (fun y l => routeTypedLetterProgram_run (routeKeyData X 𝐑).names (routePerm X)
      (routeDatumAt X 𝐑) y l) (plusAct X 𝐑 𝐱) slot0 loProgram cb exprDecoP vzP kappaP marksProgram turnsProgram insP tvP ivProgram leafFP


set_option maxHeartbeats 2000000 in
/-- **The premises of the data of an entry of `D⁺` at a tuple at the kit, at the label classes of the island cores of
the route**: `PlusTupKit` with the strips, closures, local coupons and leaves of the core kinds of the island labels
(`coreStripL`, `coreCloseL`, `coreLocalL`, `coreLeafL`), the strips disjoint from the closures and the local coupons
(`coreStrip_disj`), the strip labels read by their program (`routeStripLP_run`), and the leaves flagged by the leaf
program, no leaf a strip (`coreLeaf_disj`). -/
def PlusTupKitCore (s₀ : Σ a : Fin 𝐑𝐓.letters, Fin (𝐑𝐓.readerCount a)) (KT Cw ew : ℕ) (Ks KB : ℕ) (hKs : 1 ≤ Ks)
    (slot0 : (a : Fin (plusRD X 𝐑 𝐱).letters) → Fin ((plusRD X 𝐑 𝐱).readerCount a)) (loProgram : _) (hlo : _) (vzP : _)
    (kappaP : _) (marksProgram : _) (turnsProgram : _) (insP : _) (tvP : _) (ivProgram : _) (leafFP : Program ℕ Bool NB BB)
    (hleafC : ∀ l, leafFP.run l = coreLeafL 𝐤 l)
    (vals₀ : ℕ → (plusRD X 𝐑 𝐱).Perms) (hexpP0 : _) (x : Ctx) (ys : List (Fin 𝐝))
    (Qn Qb Qo : CExpr (plusRD X 𝐑 𝐱).signature → List (Fin 𝐝) → ℕ → 𝐇 → Prop) (hy : _)
    (isIslandC : CExpr (plusRD X 𝐑 𝐱).signature → Bool) (hHO : _)
    (tableP : _) (Qr : _) (KP : ℕ) (LH : _) (SH : _) (PH : _) (HPA : _) (hinPP : _) (houtPP : _) (hK : _)
    (htop : _) (hcf : _) (hbrP : _) (hisl : _) (TL : _)
    (hout : _) (hC0 : _) (hLWtab : _) (hLWstrip : _)
    {E : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v} {ps : List ℕ} (hE : _) (hlet : _) (hone : _)
    (hislLeaf : _) (hrtP : _) (hislP : _) (hCw : _) (hew : _) (hbank : _) (hCwB : _) (ho : _) (hQn : _)
    (hQo : _) (hlay : _) (hntT : _) (stripOP : _) (kfOP : _) (htabP : _) (hstripOT : _)
    (hkfOT : _) :=
  PlusTupKit X B V Gx Γ k val hval cb wsOf cOf exprDecoP letterP letter_run islP tabOP islandTokProgram carriesC
    (coreStripL 𝐤) (coreCloseL 𝐤) (coreLocalL 𝐤) (coreLeafL 𝐤) s₀ KT Cw ew Ks KB hKs slot0 loProgram hlo vzP kappaP marksProgram
    turnsProgram insP tvP ivProgram leafFP
    (fun l => (hleafC l).trans (congrFun (leafOfCore_eq_coreLeafL 𝐤) l).symm)
    vals₀ hexpP0 x ys Qn Qb Qo hy isIslandC hHO tableP Qr KP LH SH PH HPA hinPP houtPP hK
    (fun l h => coreStrip_disj _ l h) htop hcf hbrP hisl TL hout hC0 hLWtab hLWstrip
    (fun l h => (coreLeaf_disj _ l ((hleafC l).symm.trans h)).2)
    (E := E) (ps := ps) hE hlet hone hislLeaf hrtP hislP hCw hew hbank hCwB ho hQn hQo hlay hntT
    (routeStripLP (routeTable X 𝐑) (routeTable X 𝐑).islandLabel) stripOP kfOP
    (routeStripLP_run (routeTable X 𝐑) (routeTable X 𝐑).islandLabel) htabP hstripOT hkfOT

end Open

end SymPlGH.Paper.Section14Record
