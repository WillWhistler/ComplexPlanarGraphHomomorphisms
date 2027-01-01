module

public import SymPlGH.Paper.Section14RecordPlusEntryTupleTables
public import SymPlGH.Paper.Section14RecordPlusEntryEvalBase
public import SymPlGH.Paper.Section14RecordPlusEntryStrandFallbacks
public import SymPlGH.Paper.Section14RecordPlusEntryEvalStates
public import SymPlGH.Paper.Section14RecordPlusEntryGatesPlus
public import SymPlGH.Paper.Section14RecordPlusEntryTablesPrograms
public import SymPlGH.Paper.Section14RecordPlusEntryTupleFallbacks
public import SymPlGH.Paper.Section14RecordPlusEntryTupleCouponSel

/-!
# The premises of the data of an entry of `D⁺` at a tuple from the programs of the walk (Lemma 14.37)

The programs of the walk of an entry of `D⁺` read the tables of the entries: the fallbacks of the read cups, the read
caps and the transports of the states of the currents are the fixed tables over the typed letters
(`plusCupFbP`, `plusCapFbP`, `plusTrFbStrandP`, with the weight `plusFbStrandW`), so the base of the walk has the tables
of its typed decorated program (`plusBaseP_baseTabsS`) and the fallback programs read the fallbacks at every late node
(`fbOKS_typedTables`); the leaf program, the currents, the transports, the gates, the identities and the identity rows
are read by their programs within their weight bounds, and the currents of the walk are closed under the transports
and hold the last current of every port word (`plusGl_trStrand`, `plusGl_last`): `PlusTupProg`.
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

/-- The typed letters. -/
local notation "𝐭𝐥" => routeTypedLetter (routeKeyData X R).names (routePerm X)
/-- The program of the typed letters. -/
local notation "𝐭𝐥𝐏" => routeTypedLetterProgram (routeKeyData X R).names (routePerm X)
/-- The typed decorated program of the input. -/
local notation "𝐏𝐓" => typedDecoProgram 𝐓𝐋𝐔 (plusLo X R ex) 𝐭𝐥 (exprDecoP.run x).2
/-- The reading at the typed datum. -/
local notation "𝐃𝐓" => tdReading (marksReading (plusLo X R ex) slot0 (marksProgram.run (x, ys)) ys vals₀) (plusTD X R ex).lo
  (routeUntyped X R) (plusUntyped_readerCountT X R ex) (fun h => (vzP.run (x, ys)).getD h 1) (exprDecoP.run x).2
  (plusAct X R ex) (fun i => (kappaP.run (x, ys)).getD i 1)
/-- The carrying coupons of the typed datum. -/
local notation "𝐜𝐫" => plusCarriesT X R ex (plusCarries X R ex) (plusSmT X R ex)
/-- The leaves of the typed datum. -/
local notation "𝐥𝐟" => plusLeafTD X R ex 𝐓𝐛

/-- The leaf program of the tables. -/
local notation "𝐥𝐟𝐏" => routeLeafTDP (𝐓𝐛) (plusWL X R ex) (EvenProg.scalarLedgerOps Γ k)
/-- The fallback of the read cups. -/
local notation "𝐜𝐮𝐩𝐅" => plusCupFbP X R ex (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusCarriesT X R ex (plusCarries X R ex)
  (plusSmT X R ex)) (plusTD X R ex).lo ((plusTD X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜)) (fun _ _ _ => none)
/-- The fallback of the read caps. -/
local notation "𝐜𝐚𝐩𝐅" => plusCapFbP X R ex (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusCarriesT X R ex (plusCarries X R ex)
  (plusSmT X R ex)) (plusTD X R ex).lo ((plusTD X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜)) (plusTD_capsForced X R ex)
  (fun _ _ _ => none)
/-- The fallback of the transports. -/
local notation "𝐭𝐫𝐅" => plusTrFbStrandP X R ex 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusStateTpS X R ex)
  (plusStateTpS_input X R ex) (plusStateTpS_output X R ex) (plusCouponOutS X R ex) 𝐜𝐫 𝐥𝐟
/-- The weight of the fallbacks. -/
local notation "𝐅𝐖" => plusFbStrandW X R ex 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusStateTpS X R ex)
  (plusStateTpS_input X R ex) (plusStateTpS_output X R ex) (plusCouponOutS X R ex) 𝐜𝐫 𝐥𝐟 (plusTD_capsForced X R ex)

/-- The fallback tables read the fallbacks at every late node. -/
local notation "𝐅𝐁" => plusFbOKS_td X R ex 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) 𝐜𝐫 (plusTD X R ex).lo
  ((plusTD X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜)) (plusTD_capsForced X R ex) (exprDecoP.run x).2 𝐃𝐓

set_option maxHeartbeats 2000000 in
/-- **The premises of the data of an entry of `D⁺` at a tuple, beyond the programs of the walk**: `PlusTupTabs` with
the fixed fallback tables over the typed letters, the transports of the states of the currents of `D⁺`, the tables of
the base of the walk, the fallbacks read at every late node, and the programs of the leaves, currents, transports,
gates, identities and identity rows with their bounds. -/
def PlusTupProg (s₀ : Σ a : Fin 𝐑𝐓.letters, Fin (𝐑𝐓.readerCount a)) (KT Cw ew : ℕ) (Ks KB : ℕ)
    (hKs : 1 ≤ Ks)
    (slot0 : (a : Fin (plusRD X R ex).letters) → Fin ((plusRD X R ex).readerCount a)) (loProgram : _) (hlo : _) (vzP : _)
    (kappaP : _) (marksProgram : _) (turnsProgram : _) (insP : _) (tvP : _) (ivProgram : _) (leafFP : _)
    (vals₀ : ℕ → (plusRD X R ex).Perms) (hexpP0 : _) (x : Ctx) (ys : List (Fin 𝐝)) (Or Ir : ℕ → DecoSel 𝐑𝐓 𝐑𝐓.Perms)
    (Qn Qb Qo : CExpr (plusRD X R ex).signature → List (Fin 𝐝) → ℕ → 𝐇 → Prop) (hy : _)
    (isIslandC : CExpr (plusRD X R ex).signature → Bool) (hHO : _)
    (tableP : _) (Qr : _) (KP : ℕ) (LH : _) (SH : _) (PH : _) (HPA : _) (hinPP : _) (houtPP : _) (hK : _)
    (hdisj : _) (htop : _) (hcf : _) (hbrP : _) (hisl : _) (TL : _)
    (hout : _) (hC0 : _) (hLWout : _) (hLWtab : _) (hLWstrip : _) (hir : _) (hOr : _)
    (hislLeaf : _) (hrtP : _) (hislP : _) (hCw : _) (hew : _) (hturnsE : _) (hbank : _) (hCwB : _) (ho : _) (hQn : _)
    (hQo : _) (hlay : _) (hntT : _) (stripLP : _) (stripOP : _) (kfOP : _) (hstripLP : _) (htabP : _) (hstripOT : _)
    (hkfOT : _) :=
  PlusTupTabs X R ex tbl rail Gx Γ k val hval cb wsOf cOf exprDecoP letterP letter_run islP tabOP islandTokProgram carriesC
    stripL closeL localL leafL s₀ KT Cw ew
    𝐭𝐫𝐅 𝐅𝐖
    Ks KB hKs 𝐭𝐥𝐏 (fun y l => routeTypedLetterProgram_run (routeKeyData X R).names (routePerm X) (routeDatumAt X R) y l)
      slot0 loProgram hlo vzP kappaP marksProgram turnsProgram insP tvP ivProgram leafFP vals₀ hexpP0 x ys Or Ir Qn Qb Qo
    _ hy isIslandC (plusCouponSelT X R ex) hHO (plusMLs X R ex) tableP Qr KP LH SH PH HPA
    hinPP houtPP hK hdisj htop hcf hbrP (plusLoS X R ex) (plusStateTpS X R ex) (plusStateTpS_input X R ex)
    (plusStateTpS_output X R ex) KB hisl TL hout hC0 hLWout hLWtab hLWstrip
    (plusBaseP_baseTabsS 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusGl X R) 𝐜𝐨𝐝𝐞 (plusTrStrandP X R) 𝐥𝐟𝐏
      (routeLeafTDLK (𝐓𝐛) (plusWL X R ex) (EvenProg.scalarLedgerOps Γ k)) 𝐜𝐮𝐩𝐅 𝐜𝐚𝐩𝐅 (plusClStrandP X R ex) 𝐭𝐫𝐅 𝐅𝐖 Ks KB
      𝐓𝐋𝐔 𝐡𝐫 𝐗 letterP letter_run 𝐭𝐥 𝐭𝐥𝐏 (fun y l => routeTypedLetterProgram_run (routeKeyData X R).names (routePerm X)
        (routeDatumAt X R) y l) (plusAct X R ex) slot0 loProgram cb exprDecoP vzP kappaP marksProgram turnsProgram insP tvP
      ivProgram leafFP hlo (plusUntyped_readerCountT X R ex) (plusWord_hlo X R ex) (plusUntyped_loT X R ex)
      (plusWord_hdual X R ex)
      (plusWord_hmate X R ex) hKs vals₀ x ys (plusAlpha X R) (plusAlpha_mem X R) (plusTD X R ex).lo
      ((plusTD X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜)) (plusTD_capsForced X R ex) (fun _ _ _ => none)
      (plusLoS X R ex) (plusClStrand X R ex) (plusTrStrand X R) (plusStateTpS X R ex) (plusStateTpS_input X R ex)
      (plusStateTpS_output X R ex) (plusCouponOutS X R ex) 𝐜𝐫 𝐥𝐟 rfl rfl rfl rfl
      (plusLeafP_run X R ex 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k)) (plusLeafCol_cw X R ex 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k))
      (plusLeafCol_eq X R ex 𝐓𝐛) (plusGl_trStrand X R) (plusTrStrandP_run X R)
      (fun i _ b => plusGl_last X R ex _ i b) (fun N _ => plusClStrandP_run X R ex N) Or Ir hturnsE hir)
    hOr (plusGl_trStrand X R) (fun i _ b => plusGl_last X R ex _ i b)
    𝐅𝐁.cup 𝐅𝐁.cap
    (plusLeafP_run X R ex 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k)) (plusLeafCol_cw X R ex 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k))
    (plusLeafCol_eq X R ex 𝐓𝐛) (fun N _ => plusClStrandP_run X R ex N) (plusClStrandP_run X R ex 0)
    (plusTrStrandP_run X R) (plusGateEPS_run X R ex 𝐏𝐭 (EvenProg.scalarLedgerOps Γ k))
    (fun _ _ _ => rfl) (plw_plusGateES_le X R ex 𝐏𝐭 (EvenProg.scalarLedgerOps Γ k))
    (fun s t c => pew_le_idWB (idE := idProbeH (plusMLs X R ex) 𝐏𝐭 (EvenProg.scalarLedgerOps Γ k).wt) s t c) (fun _ _
      _ _ => rfl) (fun _ _ _ => rfl)
    (fun l h s y => (EvenProg.cw_le_letWB 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (𝐫𝐝) 𝐇 ((plusWL X R ex).idLetterE 𝐓𝐋𝐔
      (𝐫𝐝) (𝐡𝐫) (plusRD X R ex).signature (𝐦𝐚𝐭) (plusTwist X R ex) 𝐓𝐛) l h s y).trans (le_max_left _ _))
    (fun l h s => (EvenProg.cw_le_emptyWB 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) 𝐇 ((plusWL X R ex).idEmptyE 𝐓𝐋𝐔
      (𝐫𝐝) (𝐡𝐫) (plusRD X R ex).signature (𝐦𝐚𝐭) (plusTwist X R ex) 𝐓𝐛) l h s).trans (le_max_right _ _))
    hislLeaf hrtP hislP hCw hew hturnsE hbank hCwB ho hQn hQo hlay hntT stripLP stripOP kfOP hstripLP htabP
    hstripOT hkfOT

end Open

end SymPlGH.Paper.Section14Record
