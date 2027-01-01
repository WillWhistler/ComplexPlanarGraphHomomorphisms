module

public import SymPlGH.Paper.Section14RecordTableLedgerEntriesPrivate
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryTupleOpenData
public import SymPlGH.Paper.Section14RecordPlusEntryPrivHPTupleOpenData

/-!
# The premises of the data of an entry of `D⁺` at a tuple of the domain (Lemma 14.37)

At the datum of the expansion `D⁺` the data of an entry at a tuple of the domain (`TDEntryTupleDataA`, the field `tup`
of `PlusEntryOpen`) come from the premises of the data of an entry at a tuple (`RouteEntryTupleOpenA`, the hypotheses of the probe evaluator at an auxiliary coupon matrix `HPA`) at the tables,
programs and lines of the entry of `D⁺` (`PlusTupOpen`). The expressions are expanded by a table `tbl`
(the expansion `D⁺` itself, or the private expression with its island cores) with caps read off the rail
`rail`, with the programs and classes of the
island cores as parameters. The table of the occurrences and the programs of the readers are those of the tables of
the entries, and the oracle table holds the oracle at some offset of every offset as soon as it holds it at every
offset; `tuple_dataA%` gives the data of the entry at the tuple.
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

/-- **The premises of the data of an entry of `D⁺` at a tuple** (`RouteEntryTupleOpenA` at the datum of `D⁺`, its
expressions expanded by the table `tbl`): at the slot `s₀`, the bounds `KT`, `Cw`, `ew`, the base program `BaseP`,
the input `x` and the tuple `ys`, with the table of the occurrences and the programs of the readers of the tables of
the entries. -/
def PlusTupOpen (s₀ : Σ a : Fin 𝐑𝐓.letters, Fin (𝐑𝐓.readerCount a)) (KT Cw ew : ℕ)
    (BaseP : Program (Ctx × List (Fin 𝐝)) (TDBase 𝐓𝐛 (plusGl X R))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝))) (tdBaseBits 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k)
        (plusGl X R)))
    (x : Ctx) (ys : List (Fin 𝐝))
    (P0 P1 : DecoProgram) (D0 : DecoReading (plusRD X R ex)) (vz : ℕ → 𝐑𝐓.Perms) (κ : ℕ → 𝐇)
    (Or Ir : ℕ → DecoSel 𝐑𝐓 𝐑𝐓.Perms) (Qn Qb Qo : CExpr (plusRD X R ex).signature → List (Fin 𝐝) → ℕ → 𝐇 → Prop)
    (letterH : _) (vals : List 𝐑𝐓.Perms) (Ks : ℕ) (c : CExpr (plusRD X R ex).signature) (b : TDBase 𝐓𝐛 (plusGl X R))
    (henv : _) (hy : _) (e : _) (he : _) (hexp : _) (isIslandC : CExpr (plusRD X R ex).signature → Bool) (hrep : _)
    (hrepR : _) (couponSel : _) (hbankT : _) (hleafT : _) (hHO : _) (ML : _) (tableP : _) (Qr : _) (Pi : _) (Ri : _)
    (KP : ℕ) (LH : _) (SH : _) (PH : _) (HPA : _) (hinPP : _) (houtPP : _) (hK : _) (hdisj : _) (hreadT : _)
    (hmate₀ : _) (hA : _) (hTw : _) (hR : _) (hact : _) (hlet : _) (hemp : _) (hinI : _) (hinP : _) (houtP : _)
    (htop : _) (hcf : _) (hbrP : _) (lo : _) (tp : _) (tin : _) (tout : _) (K : ℕ) (hisl : _) (TL : _) (hout : _)
    (hC0 : _) (couponLettersL : _) (hX : _) (hLWout : _) (hLWtab : _) (hLWstrip : _) (htab : _) (hT : _) (hctx : _)
    (hfits : _) (hvals : _) (hsl : _) (hks : _) (hOr : _) (hG : _) (hlast : _) (hfbC : _) (hfbA : _) (hleafP : _)
    (hleafW : _) (hleafCol : _) (hcl : _) (hcl0 : _) (htrP : _) (hgate : _) (hid : _) (hGw : _) (hIw : _) (hletP : _)
    (hempP : _) (hletW : _) (hempW : _) (hislLeaf : _) (hrtP : _) (hislP : _) (hCw : _) (hew : _) (hturnsE : _)
    (hbank : _) (hCwB : _) (ho : _) (hQn : _) (hQo : _) (hmI : _) (hlay : _) (hntT : _) (stripLP : _) (stripOP : _)
    (kfOP : _) (hstripLP : _) (htabP : _) (hstripOT : _) (hkfOT : _) :=
  RouteEntryTupleOpenA (RT := 𝐑𝐓) (laws := plusTD_laws X R ex) (M := plusML X R ex) (hsize := plusML_size_pos X R
          ex) (val := val) 𝐓𝐛
          (EvenProg.scalarLedgerOps Γ k) (plusGl X R) (plusRD X R ex) 𝐇 𝐝 𝐓𝐋𝐔 𝐫𝐝 𝐡𝐫 (routeUntyped X R) (fun b =>
            (plusUntyped_readerCountT X R ex b).symm) (plusAct X R ex)
          (plusLo X R ex) (routeTypedLetter (routeKeyData X R).names (routePerm X)) (plusTD X R ex).lo (plusSlotTwist
            X R ex) (plusUntyped_readerCountT X R ex) (plusUntyped_loT X R ex) (plusWord_hlo X R ex) (plusWord_hdual
            X R ex) (plusWord_hmate X R ex) (plusActsOnSorts X R ex) (routeLeafTDP (𝐓𝐛) (plusWL X R ex)
            (EvenProg.scalarLedgerOps Γ k)) (routeLeafTDLK (𝐓𝐛) (plusWL X R ex) (EvenProg.scalarLedgerOps Γ k))
            (plusCupFbP X R ex (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusCarriesT X R ex (plusCarries X R ex) (plusSmT
            X R ex)) (plusTD X R ex).lo ((plusTD X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜)) (fun _ _ _ => none))
            (plusCapFbP X R ex (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusCarriesT X R ex (plusCarries X R ex) (plusSmT
            X R ex)) (plusTD X R ex).lo ((plusTD X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜)) (plusTD_capsForced X R
            ex) (fun _ _ _ => none)) 𝐏𝐭 𝐑𝐝 (plusClStrandP X R ex) (plusTrStrandP X R) (plusGateEPS X R ex 𝐏𝐭
                (EvenProg.scalarLedgerOps Γ k)) (EvenProg.idTabProgram (𝐏𝐭)
              (EvenProg.scalarLedgerOps Γ k) (idProbeH (plusMLs X R ex) (𝐏𝐭) (EvenProg.scalarLedgerOps Γ k).wt)) s₀
              (plusGateWBS X R ex 𝐏𝐭 (EvenProg.scalarLedgerOps Γ k)) (idWB (𝐏𝐭) (EvenProg.scalarLedgerOps Γ k)
                  (idProbeH (plusMLs X R ex) (𝐏𝐭) (EvenProg.scalarLedgerOps
              Γ k).wt))
          (plusTrLabel X R) (EvenProg.letTabProgram (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (𝐫𝐝) 𝐇 ((plusWL X R ex).idLetterE
            (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusRD X R ex).signature (𝐦𝐚𝐭) (plusTwist X R ex) (𝐓𝐛))) (EvenProg.emptyTabProgram (𝐓𝐛)
            (EvenProg.scalarLedgerOps Γ k) 𝐇 ((plusWL X R ex).idEmptyE (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusRD X R ex).signature
            (𝐦𝐚𝐭) (plusTwist X R ex) (𝐓𝐛))) (max (EvenProg.letWB (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (𝐫𝐝) 𝐇 ((plusWL
            X R ex).idLetterE (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusRD X R ex).signature (𝐦𝐚𝐭) (plusTwist X R ex) (𝐓𝐛)))
            (EvenProg.emptyWB (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) 𝐇 ((plusWL X R ex).idEmptyE (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusRD
            X R ex).signature (𝐦𝐚𝐭) (plusTwist X R ex) (𝐓𝐛)))) (routeOccTP (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k)
              (plusRD X R ex) (𝐝) (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusCouponOutLS X R ex) (plusRowL X R ex) (routeOccOK (plusML X R
              ex) (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusCouponOutLS X R ex) (𝐦𝐚𝐭) (plusTwist X R ex) (plusAct X R ex)) (plusTabs_hrep
              X R ex Gx val hval) (𝐜𝐨𝐝𝐞) (Finset.univ.sup fun j => ((plusRD X R ex).signature.input j).length))
              (Finset.univ.sup fun j => ((plusRD X R
            ex).signature.input j).length) (routeRdP (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusGl X R) (plusRD X R ex)
              (𝐝) (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (routeUntyped X R) (fun b => (plusUntyped_readerCountT X R ex b).symm)
              (plusCouponOutS X R ex) (plusCarriesT X R ex (plusCarries X R ex) (plusSmT X R ex)) (routeLeafTD (𝐓𝐛)
              (plusWL X R ex) (plusCouponOutS X R ex)) (plusTypedImage X R ex) (plusCouponOutLS X R ex) (plusRowL X R
              ex) (routeOccROK (plusML X R ex) (𝐓𝐋𝐔) (𝐫𝐝) (𝐦𝐚𝐭) (plusTwist X R ex) (plusAct X R ex)) (plusTabs_hrepR
              X R ex Gx val hval) (𝐜𝐨𝐝𝐞) (couponArity (plusRD X R ex).signature + 1) (couponArity (plusRD X R
              ex).signature + 1)) (routeRdOP (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusGl X R) (plusRD X R ex) (𝐝)
              (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (routeUntyped X R) (fun b => (plusUntyped_readerCountT X R ex b).symm) (plusCouponOutLS
              X R ex) (𝐜𝐨𝐝𝐞) (couponArity (plusRD X R ex).signature + 1) (couponArity (plusRD X R ex).signature + 1))
              islP (rtFrProgram (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusGl X R)
            (plusRD X R ex) (𝐝) (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (routeUntyped X R) (fun b => (plusUntyped_readerCountT X R ex
            b).symm) (plusAct X R ex)) tabOP islandTokProgram carriesC cb
          (plusEnvInP 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusGl X R) cb exprDecoP BaseP) (plusLo X R ex) 𝐡𝐝₀ rail
            tbl letterP letter_run
          𝐜𝐨𝐝𝐞 (textLabelCode (plusRD X R ex)) (plusTypedImage X R ex) (plusCouponOutS X R ex) (plusClStrand X R ex)
            (plusTrStrand X R) (readerCount_le_textLabelCount (𝐑𝐓)) stripL (plusCarriesT X R ex (plusCarries
                X R
            ex) (plusSmT X R ex)) (routeLeafTD (𝐓𝐛) (plusWL X R ex) (plusCouponOutS X R ex)) (plusGateES X R ex 𝐏𝐭
                (EvenProg.scalarLedgerOps Γ k)) (idProbeH (plusMLs
              X R ex) (𝐏𝐭) (EvenProg.scalarLedgerOps Γ k).wt)
            (routeLeafTDCol (𝐓𝐛) (plusWL X R ex)) ((plusWL X R ex).idLetterE (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusRD X R
            ex).signature (𝐦𝐚𝐭) (plusTwist X R ex) (𝐓𝐛)) ((plusWL X R ex).idEmptyE (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusRD X R
            ex).signature (𝐦𝐚𝐭) (plusTwist X R ex) (𝐓𝐛)) (plusTD X R ex).lo ((plusTD X R ex).lo_dual_datum (f := 𝐟)
            (conj := 𝐜)) (plusTD_capsForced X R ex) (plusWL X R ex) (plusTwist X R ex) closeL
          localL leafL KT Cw ew (plusReaders_le X R ex) wsOf cOf x ys
    P0 P1 D0 vz κ Or Ir Qn Qb Qo letterH vals Ks c b henv hy e he hexp isIslandC hrep hrepR couponSel hbankT hleafT
    hHO ML tableP Qr Pi Ri KP LH SH PH HPA hinPP houtPP hK hdisj hreadT hmate₀ hA hTw hR hact hlet hemp hinI hinP
    houtP htop hcf hbrP lo tp tin tout K hisl TL hout hC0 couponLettersL hX hLWout hLWtab hLWstrip htab hT hctx hfits
    hvals hsl hks hOr hG hlast hfbC hfbA hleafP hleafW hleafCol hcl hcl0 htrP hgate hid hGw hIw hletP hempP hletW hempW
    hislLeaf hrtP hislP hCw hew (fun off => ⟨off, hturnsE off⟩) hturnsE hbank hCwB ho rfl hQn hQo hmI rfl rfl hlay hntT
    stripLP stripOP kfOP hstripLP htabP hstripOT hkfOT

end Open

end SymPlGH.Paper.Section14Record
