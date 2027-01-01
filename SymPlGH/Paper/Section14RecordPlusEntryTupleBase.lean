module

public import SymPlGH.Paper.Section14RecordPlusEntryTupleOpen
public import SymPlGH.Paper.Section14RecordPlusEntryDecoBase
public import SymPlGH.Paper.Section14RecordPlusEntryBaseCtxOracleR

/-!
# The premises of the data of an entry of `D⁺` at a tuple at the base program of the walk (Lemma 14.37)

The base of the walk of an entry of `D⁺` is read off the input by the base program `plusBaseP`, at the programs of the
values of the decorations, the twists, the marks of the variables and the two oracle tables. At this base the data of
an entry at a tuple (`PlusTupOpen`) take the decorated program and the expression read off the input, the reading of
the marks of the variables at the tuple, the values of the decorations and the twists of the programs, the environment
of the walk at the base, and the facts of the environment (`plusEnvFacts`): `PlusTupBase`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.UnitEquation
  SymPlGH.Record SymPlGH.Core SymPlGH.Bridge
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
  (R : RouteTyping) (ex : List PlusKey)
  (tbl : ℕ → (u v : Word) → Option (OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))))
  (rail : Letter → Bool)
  {mG : ℕ} (Gx : Fin mG → Σ u v, OExpr (plusTDatum X R ex).signature u v)
  (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
  (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
  (hval : ∀ c ∈ plusEntryF X R ex Gx, ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c)
  {Ctx : Type} (cb : BitEncoding Ctx) (wsOf : Ctx → WordProgram) (cOf : Ctx → CExpr (plusRD X R ex).signature)
  (exprDecoP : Program Ctx (CExpr (plusRD X R ex).signature × DecoProgram) cb
    (prodBitEncoding compressBits decoProgramBits))
  (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = ((datumExpansionAt (plusLo X R ex) ((plusCore X R ex).lo_dual_datum
    (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) rail
    tbl).letterOf x).val)

set_option quotPrecheck false
set_option hygiene false




/-- The lift group. -/
local notation "𝐇" => Equiv.Perm (ClassVariant D DL DR C)
/-- The typed datum of the expansion. -/
local notation "𝐑𝐓" => plusTDatum X R ex
/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the letters of the datum of the expansion. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The matrices of the coupons of the datum of the expansion. -/
local notation "𝐦𝐚𝐭" => routeMat (plusCore X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
/-- The number of labels. -/
local notation "𝐝" => textLabelCount (plusTDatum X R ex)
/-- The code of the lists by the labels. -/
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X R ex)
/-- The datum letters of the expansion are dual to their duals. -/
local notation "𝐡𝐝₀" => (plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
local notation "𝐗" => datumExpansionAt (plusLo X R ex) ((plusCore X R ex).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) rail tbl
/-- The chosen tables. -/
local notation "𝐓𝐛" => plusTabsAt X R ex Gx val hval
/-- The chosen probe tables. -/
local notation "𝐏𝐭" => plusPtAt X R ex Gx val hval
/-- The chosen read tables. -/
local notation "𝐑𝐝" => plusRdAt X R ex Gx val hval
/-- The action of the twists on the slot permutations. -/
local notation "𝐚𝐜𝐭" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
/-- The program of the domain of an entry. -/
local notation "𝐝𝐨𝐦" => plusDomP (𝐓𝐋𝐔) (datumExpansionAt (plusLo X R ex) 𝐡𝐝₀ rail tbl)
      letterP letter_run (𝐫𝐝) (𝐜𝐨𝐝𝐞)
  (fun k ρ => (𝐑𝐓).LiftNatural (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (𝐦𝐚𝐭)
    (plusTwist X R ex) ρ k) exprDecoP

variable
  (islP : Program (WEnvL 𝐓𝐛 (plusGl X R) (plusRD X R ex) 𝐇 𝐝 × (WFrame (LiftSt 𝐇 𝐑𝐓.Perms) (List (Tok 𝐑𝐓 × (𝐇 × 𝐇))) ×
      List (Tok 𝐑𝐓 × (𝐇 × 𝐇)))) (Fin (plusML X R ex).blocks → 𝐓𝐛.Entry)
    (prodBitEncoding (wenvLBits 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusGl X R) (plusRD X R ex) 𝐇 𝐝)
      (prodBitEncoding (wgFrBits (liftStBits 𝐑𝐓 𝐇) (aToksBits 𝐑𝐓 𝐇)) (aToksBits 𝐑𝐓 𝐇)))
    (colBits 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k)))
  (tabOP : Program (WEnvL 𝐓𝐛 (plusGl X R) (plusRD X R ex) 𝐇 𝐝 × WFrame (LiftSt 𝐇 𝐑𝐓.Perms) (List (Tok 𝐑𝐓 × (𝐇 × 𝐇))))
    (List (Tok 𝐑𝐓 × (𝐇 × 𝐇)))
    (prodBitEncoding (wenvLBits 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusGl X R) (plusRD X R ex) 𝐇 𝐝)
      (wgFrBits (liftStBits 𝐑𝐓 𝐇) (aToksBits 𝐑𝐓 𝐇))) (aToksBits 𝐑𝐓 𝐇))
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (carriesC : Fin (plusRD X R ex).signature.coupons → Bool)
  (stripL closeL localL leafL : ℕ → Bool)

section Open

attribute [local irreducible] plusCore plusTD

/-- The leaf program of the tables. -/
local notation "𝐥𝐟𝐏" => routeLeafTDP (𝐓𝐛) (plusWL X R ex) (EvenProg.scalarLedgerOps Γ k)
/-- The fallback of the read cups. -/
local notation "𝐜𝐮𝐩𝐅" => plusCupFbP X R ex (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusCarriesT X R ex (plusCarries X R ex)
  (plusSmT X R ex)) (plusTD X R ex).lo ((plusTD X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜)) (fun _ _ _ => none)
/-- The fallback of the read caps. -/
local notation "𝐜𝐚𝐩𝐅" => plusCapFbP X R ex (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusCarriesT X R ex (plusCarries X R ex)
  (plusSmT X R ex)) (plusTD X R ex).lo ((plusTD X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜)) (plusTD_capsForced X R ex)
  (fun _ _ _ => none)
/-- The typed letters. -/
local notation "𝐭𝐥" => routeTypedLetter (routeKeyData X R).names (routePerm X)
/-- The base program of the walk at the programs of the values, twists, marks and oracle tables. -/
local notation "𝐁𝐏" => plusBaseP 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusGl X R) 𝐜𝐨𝐝𝐞 (plusTrStrandP X R) 𝐥𝐟𝐏
  (routeLeafTDLK (𝐓𝐛) (plusWL X R ex) (EvenProg.scalarLedgerOps Γ k)) 𝐜𝐮𝐩𝐅 𝐜𝐚𝐩𝐅 (plusClStrandP X R ex) trFbP FbW Ks
    KB 𝐓𝐋𝐔
  𝐡𝐫 𝐗 letterP letter_run 𝐭𝐥 tlP htl (plusAct X R ex) slot0 loProgram cb exprDecoP vzP kappaP marksProgram turnsProgram insP
  tvP ivProgram leafFP
/-- The decorated program of the input. -/
local notation "𝐏𝟎" => (exprDecoP.run x).2
/-- The reading of the marks of the variables at the tuple. -/
local notation "𝐃𝟎" => marksReading (plusLo X R ex) slot0 (marksProgram.run (x, ys)) ys vals₀
/-- The values of the decorations. -/
local notation "𝐯𝐳" => fun h => (vzP.run (x, ys)).getD h 1
/-- The twists of the decorations. -/
local notation "𝛋" => fun i => (kappaP.run (x, ys)).getD i 1
/-- The environment of the walk at the base. -/
local notation "𝐞𝐧𝐯" => ((((exprDecoP.run x).1.tokens, EvenProg.recsOf (textLabelCode (plusRD X R ex))
  (eraseDecorated 𝐏𝟎) [] (exprDecoP.run x).1 0 0), ys), ((EvenProg.liftRecsOf 𝐓𝐋𝐔 𝐗 (eraseDecorated 𝐏𝟎)
    𝐜𝐨𝐝𝐞 (plusAct X R ex) ys (exprDecoP.run x).1 0, wordPermTable 𝐓𝐋𝐔 𝐗 (eraseDecorated 𝐏𝟎)),
      (𝐁𝐏).run (x, ys)))
set_option maxRecDepth 8000
/-- The facts of the environment of the walk at the base. -/
local notation "𝐄𝐅" => plusEnvFacts 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusGl X R) (plusRD X R ex) 𝐇 𝐝 𝐓𝐋𝐔
  (routeUntyped X R) 𝐗 letterP letter_run 𝐜𝐨𝐝𝐞 (textLabelCode (plusRD X R ex)) (plusAct X R ex) 𝐭𝐥
  (plusTD X R ex).lo 𝐃𝟎 (plusUntyped_readerCountT X R ex) 𝐯𝐳 𝛋 (plusWord_hmate X R ex) (plusWord_hdual X R ex)
  (plusWord_hlo X R ex) (plusUntyped_loT X R ex) 𝐏𝟎 (exprDecoP.run x).1 ys ((𝐁𝐏).run (x, ys))
  (EvenProg.envLP_run ..) Ks
  (plusBaseCtx_plusBaseP 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusGl X R) 𝐜𝐨𝐝𝐞 (plusTrStrandP X R) 𝐥𝐟𝐏
    (routeLeafTDLK (𝐓𝐛) (plusWL X R ex) (EvenProg.scalarLedgerOps Γ k)) 𝐜𝐮𝐩𝐅 𝐜𝐚𝐩𝐅 (plusClStrandP X R ex) trFbP FbW Ks KB
    𝐓𝐋𝐔 𝐡𝐫 𝐗 letterP letter_run 𝐭𝐥 tlP htl (plusAct X R ex) slot0 loProgram cb exprDecoP vzP kappaP marksProgram
    turnsProgram insP tvP ivProgram leafFP hlo (plusUntyped_readerCountT X R ex) (plusWord_hlo X R ex) (plusUntyped_loT X R ex)
    (plusWord_hdual X R ex) (plusWord_hmate X R ex) hKs vals₀ x ys)

/-- **The premises of the data of an entry of `D⁺` at a tuple at the base program of the walk**: `PlusTupOpen` at
the base program `plusBaseP` of the programs `vzP`, `kappaP`, `marksProgram`, `turnsProgram`, `insP`, `tvP`, `ivProgram` and the leaf
flags `leafFP`, with the expression and the decorated program read off the input, the reading of the marks of the
variables at the tuple, the values and twists of the decorations given by the programs, the environment of the walk at
the base and its facts (`plusEnvFacts` at `plusBaseCtx_plusBaseP`). -/
def PlusTupBase (s₀ : Σ a : Fin 𝐑𝐓.letters, Fin (𝐑𝐓.readerCount a)) (KT Cw ew : ℕ)
    (trFbP : Program (Word × ℕ × 𝐑𝐓.Perms × SelWord 𝐑𝐓 × Fin (plusML X R ex).blocks) 𝐓𝐛.Entry
      (prodBitEncoding (listBitEncoding EvenProg.letterBits) (prodBitEncoding NB (prodBitEncoding permsBits
        (prodBitEncoding swBits (finBitEncoding (plusML X R ex).blocks))))) (EvenProg.eBits 𝐓𝐛
          (EvenProg.scalarLedgerOps Γ k))) (FbW Ks KB : ℕ) (hKs : 1 ≤ Ks)
    (tlP : Program (Letter × 𝐇) Letter (prodBitEncoding PB (liftBits 𝐇)) PB)
    (htl : ∀ y l, tlP.run (y, l) = 𝐭𝐥 y l)
    (slot0 : (a : Fin (plusRD X R ex).letters) → Fin ((plusRD X R ex).readerCount a))
    (loProgram : Program Letter (Fin (plusRD X R ex).letters) EvenProg.letterBits
      (finBitEncoding (plusRD X R ex).letters)) (hlo : ∀ a, loProgram.run a = 𝐗.letterOf a)
    (vzP : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (permsBits (R := 𝐑𝐓))))
    (kappaP : Program (Ctx × List (Fin 𝐝)) (List 𝐇) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (liftBits 𝐇)))
    (marksProgram : Program (Ctx × List (Fin 𝐝)) (List ((ℕ × ℕ) × ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝))) (listBitEncoding (prodBitEncoding (prodBitEncoding NB
        NB) NB)))
    (turnsProgram insP : Program (Ctx × List (Fin 𝐝)) (List (ℕ × DecoSel (plusRD X R ex) ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X R ex) NB))))
    (tvP ivProgram : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (permsBits (R := 𝐑𝐓))))
    (leafFP : Program ℕ Bool NB BB)
    (vals₀ : ℕ → (plusRD X R ex).Perms)
    (hexpP0 : ∀ x, CExpr.expandVars 𝐗 (eraseDecorated (exprDecoP.run x).2) (exprDecoP.run x).1 =
      CExpr.expandVars 𝐗 (wsOf x) (cOf x))
    (x : Ctx) (ys : List (Fin 𝐝))
    (Or Ir : ℕ → DecoSel 𝐑𝐓 𝐑𝐓.Perms) (Qn Qb Qo : CExpr (plusRD X R ex).signature → List (Fin 𝐝) → ℕ → 𝐇 → Prop)
    (letterH : _) (hy : _) (isIslandC : CExpr (plusRD X R ex).signature → Bool) (hrep : _)
    (hrepR : _) (couponSel : _) (hbankT : _) (hleafT : _) (hHO : _) (ML : _) (tableP : _) (Qr : _) (Pi : _) (Ri : _)
    (KP : ℕ) (LH : _) (SH : _) (PH : _) (HPA : _) (hinPP : _) (houtPP : _) (hK : _) (hdisj : _) (hreadT : _)
    (hmate₀ : _) (hA : _) (hTw : _) (hR : _) (hact : _) (hlet : _) (hemp : _) (hinI : _) (hinP : _) (houtP : _)
    (htop : _) (hcf : _) (hbrP : _) (lo : _) (tp : _) (tin : _) (tout : _) (K : ℕ) (hisl : _) (TL : _) (hout : _)
    (hC0 : _) (couponLettersL : _) (hX : _) (hLWout : _) (hLWtab : _) (hLWstrip : _) (hT : _) (hOr : _) (hG : _)
    (hlast : _) (hfbC : _) (hfbA : _) (hleafP : _) (hleafW : _) (hleafCol : _) (hcl : _) (hcl0 : _) (htrP : _)
    (hgate : _) (hid : _) (hGw : _) (hIw : _) (hletP : _) (hempP : _) (hletW : _) (hempW : _) (hislLeaf : _)
    (hrtP : _) (hislP : _) (hCw : _) (hew : _) (hturnsE : _) (hbank : _) (hCwB : _) (ho : _) (hQn : _) (hQo : _)
    (hmI : _) (hlay : _) (hntT : _) (stripLP : _) (stripOP : _) (kfOP : _) (hstripLP : _) (htabP : _) (hstripOT : _)
    (hkfOT : _) :=
  PlusTupOpen X R ex tbl rail Gx Γ k val hval cb wsOf cOf exprDecoP letterP letter_run islP tabOP islandTokProgram carriesC
    stripL closeL localL leafL s₀ KT Cw ew 𝐁𝐏 x ys 𝐏𝟎 𝐏𝟎 𝐃𝟎 𝐯𝐳 𝛋 Or Ir Qn Qb Qo letterH
    (typedDecoVals 𝐯𝐳 𝐏𝟎 (plusAct X R ex) 𝛋) Ks (exprDecoP.run x).1 ((𝐁𝐏).run (x, ys))
    (plusEnvInP_run 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusGl X R) cb exprDecoP 𝐁𝐏 x ys) hy 𝐞𝐧𝐯
    (EvenProg.envLP_run ..) (hexpP0 x) isIslandC hrep hrepR couponSel hbankT hleafT hHO ML tableP Qr Pi Ri KP LH SH PH
    HPA hinPP houtPP hK hdisj hreadT hmate₀ hA hTw hR hact hlet hemp hinI hinP houtP htop hcf hbrP lo tp tin tout
    K hisl TL hout hC0 couponLettersL hX hLWout hLWtab hLWstrip (𝐄𝐅).1 hT (𝐄𝐅).2.1 (𝐄𝐅).2.2.1 (𝐄𝐅).2.2.2.1
    (𝐄𝐅).2.2.2.2.1 (𝐄𝐅).2.2.2.2.2 hOr hG hlast hfbC hfbA hleafP hleafW hleafCol hcl hcl0 htrP hgate hid hGw hIw hletP
    hempP hletW hempW hislLeaf hrtP hislP hCw hew hturnsE hbank hCwB ho hQn hQo hmI hlay hntT stripLP stripOP kfOP
    hstripLP htabP hstripOT hkfOT

end Open

end SymPlGH.Paper.Section14Record
