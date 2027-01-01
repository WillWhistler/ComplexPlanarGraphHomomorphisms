module

public import SymPlGH.Paper.Section14RecordPlusEntryTupleBase
public import SymPlGH.Paper.Section14RecordPlusEntryTablesFacts

/-!
# The premises of the data of an entry of `D⁺` at a tuple from the tables of the entries (Lemma 14.37)

On a ledger covering the factors of the tables of the entries of `D⁺`, the premises of the data of an entry at a tuple
(`PlusTupBase`) that are facts of the tables hold (`plusTabs_hrep`, `plusTabs_hrepR`, `plusTabs_inLinesT`,
`plusTabs_leafRep`, `plusTabsAt_spec`), as do the identity rows at the lifts (`idLetterE_rep_of_bank`,
`idEmptyE_rep_of_bank`, `inLines_idRowL`), the laws of the twists, the letters of the coupon outputs at the lifts and
the permutations of the port words of the nodes (`inPC_eq_wordPerm`, `outPC_eq_wordPerm`): `PlusTupTabs`.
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

/-- **The identity lift acts trivially on the slot permutations of the typed datum of `D⁺`.** -/
theorem plusAct_one (g : (plusTDatum X R ex).Perms) : plusAct X R ex 1 g = g :=
  copySlotConj_one _ _ g

/-- **The twists of `D⁺` obey the laws of the twists at the action of the lifts** (`plusTwist_laws`). -/
theorem plusTwist_lawsA : TwistLaws (plusTDatum X R ex) (plusTwist X R ex) (plusAct X R ex) :=
  plusTwist_laws X R ex

section Open

attribute [local irreducible] plusCore plusTD

/-- The twists of the typed letters of the expansion. -/
local notation "𝐡𝐓" => plusTD_twistsLetters X R ex (routePerm X) (fun _ => rfl) (tablePerm_dual D DL DR C X.fixed
  X.finite)
/-- The twists of the readers of the typed letters of the expansion. -/
local notation "𝐡𝐑" => plusTD_twistsReaders X R ex (routePerm X) (𝐫𝐝) (𝐡𝐫)

/-- **The premises of the data of an entry of `D⁺` at a tuple, beyond the facts of the tables**: `PlusTupBase` with
the representatives of the occurrences and of the occurrences read at their output, the rows of the leaves and of the
consistent nodes of the typed datum, the read rows of the probe tables and the identity rows of the tables of the
entries, the laws of the twists, the letters of the coupon outputs at the lifts and the permutations of the port words
of the nodes. -/
def PlusTupTabs (s₀ : Σ a : Fin 𝐑𝐓.letters, Fin (𝐑𝐓.readerCount a)) (KT Cw ew : ℕ) (trFbP : _) (FbW Ks KB : ℕ)
    (hKs : 1 ≤ Ks) (tlP : _) (htl : _) (slot0 : _) (loProgram : _) (hlo : _) (vzP : _) (kappaP : _) (marksProgram : _) (turnsProgram : _)
    (insP : _) (tvP : _) (ivProgram : _) (leafFP : _) (vals₀ : _) (hexpP0 : _) (x : Ctx) (ys : List (Fin 𝐝))
    (Or Ir : ℕ → DecoSel 𝐑𝐓 𝐑𝐓.Perms) (Qn Qb Qo : CExpr (plusRD X R ex).signature → List (Fin 𝐝) → ℕ → 𝐇 → Prop)
    (letterH : _) (hy : _) (isIslandC : CExpr (plusRD X R ex).signature → Bool) (couponSel : _) (hHO : _) (ML : _)
    (tableP : _) (Qr : _) (KP : ℕ) (LH : _) (SH : _) (PH : _) (HPA : _) (hinPP : _) (houtPP : _) (hK : _)
    (hdisj : _) (htop : _) (hcf : _) (hbrP : _) (lo : _) (tp : _) (tin : _) (tout : _) (K : ℕ) (hisl : _) (TL : _)
    (hout : _) (hC0 : _) (hLWout : _) (hLWtab : _) (hLWstrip : _) (hT : _) (hOr : _) (hG : _)
    (hlast : _) (hfbC : _) (hfbA : _) (hleafP : _) (hleafW : _) (hleafCol : _) (hcl : _) (hcl0 : _) (htrP : _)
    (hgate : _) (hid : _) (hGw : _) (hIw : _) (hletP : _) (hempP : _) (hletW : _) (hempW : _) (hislLeaf : _)
    (hrtP : _) (hislP : _) (hCw : _) (hew : _) (hturnsE : _) (hbank : _) (hCwB : _) (ho : _) (hQn : _) (hQo : _)
    (hlay : _) (hntT : _) (stripLP : _) (stripOP : _) (kfOP : _) (hstripLP : _) (htabP : _) (hstripOT : _)
    (hkfOT : _) :=
  PlusTupBase X R ex tbl rail Gx Γ k val hval cb wsOf cOf exprDecoP letterP letter_run islP tabOP islandTokProgram carriesC
    stripL closeL localL leafL s₀ KT Cw ew trFbP FbW Ks KB hKs tlP htl slot0 loProgram hlo vzP kappaP marksProgram turnsProgram insP tvP
    ivProgram leafFP vals₀ hexpP0 x ys Or Ir Qn Qb Qo letterH hy isIslandC
    (plusTabs_hrep X R ex Gx val hval) (plusTabs_hrepR X R ex Gx val hval) couponSel
    (plusTabs_inLinesT X R ex Gx val hval)
    (plusTabs_leafRep X R ex Gx val hval (plusCouponOutS_letters X R ex) couponSel) hHO ML tableP Qr 𝐏𝐭 𝐑𝐝 KP LH SH PH
    HPA hinPP houtPP hK hdisj (plusTabsAt_spec X R ex Gx val hval).2.2.2.2.1 (plusWord_hmate X R ex)
    (plusTwist_lawsA X R ex) 𝐡𝐓 𝐡𝐑 (plusAct_one X R ex)
    (fun l g s y c hy => WordLines.idLetterE_rep_of_bank (plusWL X R ex) 𝐓𝐋𝐔 (𝐫𝐝) (𝐡𝐫) (plusRD X R ex).signature
      (𝐦𝐚𝐭) (plusTwist X R ex) 𝐓𝐛 (plusTwist_lawsA X R ex) 𝐡𝐓 𝐡𝐑 (plusTabs_hidBank X R ex Gx val hval)
      (plusTabs_hidValL X R ex Gx val hval) l g s y c hy)
    (fun l g s c => WordLines.idEmptyE_rep_of_bank (plusWL X R ex) 𝐓𝐋𝐔 (𝐫𝐝) (𝐡𝐫) (plusRD X R ex).signature
      (𝐦𝐚𝐭) (plusTwist X R ex) 𝐓𝐛 (plusTwist_lawsA X R ex) 𝐡𝐓 𝐡𝐑 (plusTabs_hidBank X R ex Gx val hval)
      (plusTabs_hidValE X R ex Gx val hval) l g s c)
    (fun l g s tu c hy => (plusWL X R ex).inLines_idRowL 𝐓𝐋𝐔 (𝐫𝐝) (𝐡𝐫) (𝐦𝐚𝐭) (plusTwist X R ex)
      (plusTwist_lawsA X R ex) 𝐡𝐓 𝐡𝐑 𝐓𝐛.rep (plusTabs_hidBank X R ex Gx val hval) l g s tu (fun a ha l' => hy l' a
        ha) c)
    (fun c _ _ h => inPC_eq_wordPerm _ _ _ c h) (fun c _ _ h => outPC_eq_wordPerm _ _ _ c h) htop
    hcf hbrP lo tp tin tout K hisl TL hout hC0 (plusCouponOutLS_letters X R ex) rfl hLWout hLWtab hLWstrip hT hOr hG
    hlast hfbC hfbA hleafP hleafW hleafCol hcl hcl0 htrP hgate hid hGw hIw hletP hempP hletW hempW hislLeaf hrtP hislP
    hCw hew hturnsE hbank hCwB ho hQn hQo
    (fun j => Finset.le_sup (f := fun j => ((plusRD X R ex).signature.input j).length) (Finset.mem_univ j)) hlay hntT
    stripLP stripOP kfOP hstripLP htabP hstripOT hkfOT

end Open

end SymPlGH.Paper.Section14Record
