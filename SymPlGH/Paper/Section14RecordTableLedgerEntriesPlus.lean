module

public import SymPlGH.Paper.Section14RecordTableLedgerEntries
public import SymPlGH.Paper.Section14RecordTableLedgerEntriesDom
public import SymPlGH.Paper.Section14RecordPlusEntryTablesLedger
public import SymPlGH.Paper.Section14RecordPlusDatumPlus
public import SymPlGH.Paper.Section14RecordTableLedgerEntriesLifts
public import SymPlGH.Paper.Section14RecordPlusEntryCouponOutputs
public import SymPlGH.Paper.Section14RecordPlusEntryEvalStates
public import SymPlGH.Paper.Section14RecordPlusEntryStrandPrograms
public import SymPlGH.Paper.Section14RecordPlusEntryGatesPlus
public import SymPlGH.Paper.Section14RecordPlusEntryEvalCarries
public import SymPlGH.Paper.Section14RecordPlusEntryStrandInputs
public import SymPlGH.Paper.Section14RecordPlusEntryEvalLift
public import SymPlGH.Paper.Section14RecordPlusEntryTablesPrograms
public import SymPlGH.Even.Direct.Route.RouteOccHandle
public import SymPlGH.Even.Direct.Route.RouteReaderHandle
public import SymPlGH.Even.Direct.Route.RouteProbeProgTD

/-!
# The data of an entry of the table of `D⁺` on a covering ledger (Lemma 14.37)

At the datum of the expansion `D⁺` (`plusDataAt`) the data of an entry on a ledger covering the factors of the tables
of the entries (`plusEntryF`) is fixed in its typed datum (the typed names `plusTDatum` with their lifted letters, the
record `plusRecord`), its lines (`plusML`), its tables (`plusTabsAt`, `plusPtAt`, `plusRdAt`), its domain
(`plusDomP`, with the vanishing of the record off it, `plusDomP_off`) and its test of the carried positions (every
tuple of the domain is carried). The rest of the data is `PlusEntryOpen`; `PlusEntryOpen.data` gives the data of the
entry (`PlusEntryLedgerData`).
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
  (R : RouteTyping) (ex : List PlusKey) {mG : ℕ} (Gx : Fin mG → Σ u v, OExpr (plusTDatum X R ex).signature u v)
  (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
  (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
  (hval : ∀ c ∈ plusEntryF X R ex Gx, ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c)
  {Ctx : Type} (cb : BitEncoding Ctx) (wsOf : Ctx → WordProgram) (cOf : Ctx → CExpr (plusRD X R ex).signature)
  (exprDecoP : Program Ctx (CExpr (plusRD X R ex).signature × DecoProgram) cb
    (prodBitEncoding compressBits decoProgramBits))
  (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = ((datumExpansionAt (plusLo X R ex) ((plusCore X R ex).lo_dual_datum
    (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (fun _ => false)
    (plusTableT X R ex)).letterOf x).val)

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
local notation "𝐝𝐨𝐦" => plusDomP (𝐓𝐋𝐔) (datumExpansionAt (plusLo X R ex) 𝐡𝐝₀ (fun _ => false) (plusTableT X R ex))
      letterP letter_run (𝐫𝐝) (𝐜𝐨𝐝𝐞)
  (fun k ρ => (𝐑𝐓).LiftNatural (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (𝐦𝐚𝐭)
    (plusTwist X R ex) ρ k) exprDecoP

/-- The typed datum of the expansion reads its principal slots. -/
instance plusTDatum_principalReaders : (plusTDatum X R ex).PrincipalReaders :=
  EvenDatumCore.principalReaders (plusTD X R ex) _ _

open Classical in
/-- **Off the domain of an entry of `D⁺` its record sums to zero over the labellings agreeing with the tuple**
(`plusDomP_off`), the decorated program of the input having the expansion of the input. -/
theorem plusEntry_off
    (hexpP0 : ∀ x, CExpr.expandVars (plusX X R ex) (eraseDecorated (exprDecoP.run x).2) (exprDecoP.run x).1 =
      CExpr.expandVars (plusX X R ex) (wsOf x) (cOf x))
    (x : Ctx) {E : OExpr (plusRD X R ex).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X R ex) (wsOf x) (cOf x) = some (⟨[], [], E⟩, ps)) (z : Fin ps.length → Fin 𝐝)
    (hd : 𝐝𝐨𝐦.run (x, List.ofFn z) = false) :
    Finset.sum (@Finset.univ _ (Expr.labelsFintype (G := 𝐑𝐓.Perms) (𝐫𝐝) E)) (fun ℓ =>
      if Agrees (𝐜𝐨𝐝𝐞) (plusReaders_le X R ex) E ℓ ps (List.ofFn z) then plusRecord X R ex E ℓ else 0) = 0 :=
  plusDomP_off (𝐓𝐋𝐔) (datumExpansionAt (plusLo X R ex) 𝐡𝐝₀ (fun _ => false) (plusTableT X R ex)) letterP letter_run
    (𝐫𝐝) (𝐜𝐨𝐝𝐞) exprDecoP (plusTD_laws X R ex) (plusTwist_laws X R ex)
    (plusTD_twistsLetters X R ex (routePerm X) (fun _ => rfl) (tablePerm_dual D DL DR C X.fixed X.finite))
    (𝐡𝐫) (plusReaders_le X R ex) x ((hexpP0 x).trans hE) z hd

section Open

attribute [local irreducible] plusCore plusTD

/-- **The data of an entry of the table of `D⁺` on a covering ledger, beyond its typed datum, lines, tables, domain
and gate**: the remaining fields of `PlusEntryLedgerData`, with the data of an entry at every tuple of the domain and
its root data. -/
structure PlusEntryOpen : Type 1 where
  s₀ : Σ a : Fin 𝐑𝐓.letters, Fin (𝐑𝐓.readerCount a)
  KT : ℕ
  Cw : ℕ
  ew : ℕ
  c₀ : Fin (plusML X R ex).blocks
  BaseP : Program (Ctx × List (Fin 𝐝)) (TDBase 𝐓𝐛 (plusGl X R))
    (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝))) (tdBaseBits 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusGl X
      R))
  tup : ∀ (x : Ctx) {E : OExpr (plusRD X R ex).signature [] []} {ps : List ℕ},
    CExpr.expandVars (plusX X R ex) (wsOf x) (cOf x) = some (⟨[], [], E⟩, ps) → ∀ z : Fin ps.length → Fin 𝐝,
      𝐝𝐨𝐦.run (x, List.ofFn z) = true →
        TDEntryTupleDataA (RT := 𝐑𝐓) (laws := plusTD_laws X R ex) (M := plusML X R ex) (hsize := plusML_size_pos X R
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
              (constant _ _ (fun _ => none)) (rtFrProgram (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusGl X R)
            (plusRD X R ex) (𝐝) (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (routeUntyped X R) (fun b => (plusUntyped_readerCountT X R ex
            b).symm) (plusAct X R ex)) ((tabOPK (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusGl X R) (plusRD X R ex) (𝐝)
                (𝐓𝐋𝐔) (routeUntyped X R) (plusClStrandP X R ex) s₀ (plusTrLabel X R) (constant _ _ false) (constant _ _
                []) (constant _ _ [])).comp (rtFrProgram (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusGl X R) (plusRD X R ex) (𝐝)
                (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (routeUntyped X R) (fun b => (plusUntyped_readerCountT X R ex b).symm) (plusAct X R
                ex))) (constant _ _ false) (fun _ => true) cb
          (plusEnvInP 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusGl X R) cb exprDecoP BaseP) (plusLo X R ex) 𝐡𝐝₀ (fun _
            => false) (plusTableT X R ex) letterP letter_run
          𝐜𝐨𝐝𝐞 (textLabelCode (plusRD X R ex)) (plusTypedImage X R ex) (plusCouponOutS X R ex) (plusClStrand X R ex)
            (plusTrStrand X R) (readerCount_le_textLabelCount (𝐑𝐓)) (fun _ => false) (plusCarriesT X R ex (plusCarries
                X R
            ex) (plusSmT X R ex)) (routeLeafTD (𝐓𝐛) (plusWL X R ex) (plusCouponOutS X R ex)) (plusGateES X R ex 𝐏𝐭
                (EvenProg.scalarLedgerOps Γ k)) (idProbeH (plusMLs
              X R ex) (𝐏𝐭) (EvenProg.scalarLedgerOps Γ k).wt)
            (routeLeafTDCol (𝐓𝐛) (plusWL X R ex)) ((plusWL X R ex).idLetterE (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusRD X R
            ex).signature (𝐦𝐚𝐭) (plusTwist X R ex) (𝐓𝐛)) ((plusWL X R ex).idEmptyE (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusRD X R
            ex).signature (𝐦𝐚𝐭) (plusTwist X R ex) (𝐓𝐛)) (plusTD X R ex).lo ((plusTD X R ex).lo_dual_datum (f := 𝐟)
            (conj := 𝐜)) (plusTD_capsForced X R ex) (plusWL X R ex) (plusTwist X R ex) (fun _ => false)
          (fun _ => false) (fun _ => false) KT Cw ew (plusReaders_le X R ex) wsOf cOf x (List.ofFn z)
  root : ∀ (x : Ctx) {E : OExpr (plusRD X R ex).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X R ex) (wsOf x) (cOf x) = some (⟨[], [], E⟩, ps)) (z : Fin ps.length → Fin 𝐝)
    (hd : 𝐝𝐨𝐦.run (x, List.ofFn z) = true),
      TDEntryRootDataA (RT := 𝐑𝐓) (laws := plusTD_laws X R ex) (M := plusML X R ex) (hsize := plusML_size_pos X R ex)
        (val := val) 𝐓𝐛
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
              (constant _ _ (fun _ => none)) (rtFrProgram (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusGl X R)
            (plusRD X R ex) (𝐝) (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (routeUntyped X R) (fun b => (plusUntyped_readerCountT X R ex
            b).symm) (plusAct X R ex)) ((tabOPK (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusGl X R) (plusRD X R ex) (𝐝)
                (𝐓𝐋𝐔) (routeUntyped X R) (plusClStrandP X R ex) s₀ (plusTrLabel X R) (constant _ _ false) (constant _ _
                []) (constant _ _ [])).comp (rtFrProgram (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusGl X R) (plusRD X R ex) (𝐝)
                (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (routeUntyped X R) (fun b => (plusUntyped_readerCountT X R ex b).symm) (plusAct X R
                ex))) (constant _ _ false) (fun _ => true) cb
          (plusEnvInP 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusGl X R) cb exprDecoP BaseP) (plusLo X R ex) 𝐡𝐝₀ (fun _
            => false) (plusTableT X R ex) letterP letter_run
          𝐜𝐨𝐝𝐞 (textLabelCode (plusRD X R ex)) (plusTypedImage X R ex) (plusCouponOutS X R ex) (plusClStrand X R ex)
            (plusTrStrand X R) (readerCount_le_textLabelCount (𝐑𝐓)) (fun _ => false) (plusCarriesT X R ex (plusCarries
                X R
            ex) (plusSmT X R ex)) (routeLeafTD (𝐓𝐛) (plusWL X R ex) (plusCouponOutS X R ex)) (plusGateES X R ex 𝐏𝐭
                (EvenProg.scalarLedgerOps Γ k)) (idProbeH (plusMLs
              X R ex) (𝐏𝐭) (EvenProg.scalarLedgerOps Γ k).wt)
            (routeLeafTDCol (𝐓𝐛) (plusWL X R ex)) ((plusWL X R ex).idLetterE (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusRD X R
            ex).signature (𝐦𝐚𝐭) (plusTwist X R ex) (𝐓𝐛)) ((plusWL X R ex).idEmptyE (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusRD X R
            ex).signature (𝐦𝐚𝐭) (plusTwist X R ex) (𝐓𝐛)) (plusTD X R ex).lo ((plusTD X R ex).lo_dual_datum (f := 𝐟)
            (conj := 𝐜)) (plusTD_capsForced X R ex) (plusWL X R ex) (plusTwist X R ex) (fun _ => false)
          (fun _ => false) (fun _ => false) KT Cw ew c₀ (plusReaders_le X R ex) wsOf cOf x z (plusRecord X R ex E)
            (tup x hE z hd)



variable {X R ex Gx Γ k val hval cb wsOf cOf exprDecoP letterP letter_run}

/-- **The data of an entry of the table of `D⁺` on a covering ledger** (Lemma 14.37): the typed names of the expansion
with their lifted letters and the record of the expansion, the lines and the chosen tables, the domain of the entry
with the vanishing of the record off it (`plusDomP_off`, the decorated program of the input having the expansion of
the input), every tuple of the domain carried, and the rest of the data. -/
def PlusEntryOpen.data (O : PlusEntryOpen X R ex Gx Γ k val hval cb wsOf cOf exprDecoP letterP letter_run)
    (hexpr : ∀ x, (exprDecoP.run x).1 = cOf x)
    (hexpP0 : ∀ x, CExpr.expandVars (plusX X R ex) (eraseDecorated (exprDecoP.run x).2) (exprDecoP.run x).1 =
      CExpr.expandVars (plusX X R ex) (wsOf x) (cOf x)) :
    PlusEntryLedgerData (plusDataAt X R ex) cb wsOf cOf Γ k val where
  RT := 𝐑𝐓
  principal := plusTDatum_principalReaders X R ex
  laws := plusTD_laws X R ex
  H := 𝐇
  T := 𝐓𝐋𝐔
  hreaders := 𝐡𝐫
  code := 𝐜𝐨𝐝𝐞
  recOf := plusRecord X R ex
  hrec _ := rfl
  lo₀ := plusLo X R ex
  hd₀ := 𝐡𝐝₀
  rail := fun _ => false
  table₀ := plusTableT X R ex
  hX := rfl
  M := plusML X R ex
  hsize := plusML_size_pos X R ex
  Tb := 𝐓𝐛
  Pt := 𝐏𝐭
  Rd := 𝐑𝐝
  exprDecoP := exprDecoP
  hexpr := hexpr
  letterP := letterP
  letter_run := letter_run
  Gl := (plusGl X R)
  un := (routeUntyped X R)
  hun := (fun b => (plusUntyped_readerCountT X R ex b).symm)
  act := plusAct X R ex
  xl := (plusLo X R ex)
  tl := (routeTypedLetter (routeKeyData X R).names (routePerm X))
  loT := (plusTD X R ex).lo
  Am := (plusTwist X R ex)
  τ := (plusTau X R ex)
  hτ := (plusSlotTwist X R ex)
  hcount := (plusUntyped_readerCountT X R ex)
  hunlo := (plusUntyped_loT X R ex)
  hlo := (plusWord_hlo X R ex)
  hdual := (plusWord_hdual X R ex)
  hmate := (plusWord_hmate X R ex)
  hS := (plusActsOnSorts X R ex)
  leafP := (routeLeafTDP (𝐓𝐛) (plusWL X R ex) (EvenProg.scalarLedgerOps Γ k))
  LK := (routeLeafTDLK (𝐓𝐛) (plusWL X R ex) (EvenProg.scalarLedgerOps Γ k))
  cupFbP := (plusCupFbP X R ex (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusCarriesT X R ex (plusCarries X R ex) (plusSmT
      X R ex)) (plusTD X R ex).lo ((plusTD X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜)) (fun _ _ _ => none))
  capFbP := (plusCapFbP X R ex (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusCarriesT X R ex (plusCarries X R ex) (plusSmT
      X R ex)) (plusTD X R ex).lo ((plusTD X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜)) (plusTD_capsForced X R ex)
      (fun _ _ _ => none))
  clP := (plusClStrandP X R ex)
  trProgram := (plusTrStrandP X R)
  gateEP := (plusGateEPS X R ex 𝐏𝐭 (EvenProg.scalarLedgerOps Γ k))
  idEP := (EvenProg.idTabProgram (𝐏𝐭) (EvenProg.scalarLedgerOps Γ k) (idProbeH (plusMLs X R ex) (𝐏𝐭)
      (EvenProg.scalarLedgerOps Γ k).wt))
  s₀ := O.s₀
  WG := (plusGateWBS X R ex 𝐏𝐭 (EvenProg.scalarLedgerOps Γ k))
  WI := (idWB (𝐏𝐭) (EvenProg.scalarLedgerOps Γ k) (idProbeH (plusMLs X R ex) (𝐏𝐭) (EvenProg.scalarLedgerOps Γ k).wt))
  trLabel := (plusTrLabel X R)
  letProgram := (EvenProg.letTabProgram (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (𝐫𝐝) 𝐇 ((plusWL X R ex).idLetterE (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫)
      (plusRD X R ex).signature (𝐦𝐚𝐭) (plusTwist X R ex) (𝐓𝐛)))
  emptyP := (EvenProg.emptyTabProgram (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) 𝐇 ((plusWL X R ex).idEmptyE (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫)
      (plusRD X R ex).signature (𝐦𝐚𝐭) (plusTwist X R ex) (𝐓𝐛)))
  LKi := (max (EvenProg.letWB (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (𝐫𝐝) 𝐇 ((plusWL X R ex).idLetterE (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫)
      (plusRD X R ex).signature (𝐦𝐚𝐭) (plusTwist X R ex) (𝐓𝐛))) (EvenProg.emptyWB (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k)
      𝐇 ((plusWL X R ex).idEmptyE (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusRD X R ex).signature (𝐦𝐚𝐭) (plusTwist X R ex) (𝐓𝐛))))
  occTP := (routeOccTP (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusRD X R ex) (𝐝) (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusCouponOutLS X R
      ex) (plusRowL X R ex) (routeOccOK (plusML X R ex) (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusCouponOutLS X R ex) (𝐦𝐚𝐭) (plusTwist X R
      ex) (plusAct X R ex)) (plusTabs_hrep X R ex Gx val hval) (𝐜𝐨𝐝𝐞) (Finset.univ.sup fun j => ((plusRD X R
      ex).signature.input j).length))
  mI := (Finset.univ.sup fun j => ((plusRD X R ex).signature.input j).length)
  rdP := (routeRdP (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusGl X R) (plusRD X R ex) (𝐝) (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (routeUntyped
      X R) (fun b => (plusUntyped_readerCountT X R ex b).symm) (plusCouponOutS X R ex) (plusCarriesT X R ex
      (plusCarries X R ex) (plusSmT X R ex)) (routeLeafTD (𝐓𝐛) (plusWL X R ex) (plusCouponOutS X R ex))
      (plusTypedImage X R ex) (plusCouponOutLS X R ex) (plusRowL X R ex) (routeOccROK (plusML X R ex) (𝐓𝐋𝐔) (𝐫𝐝)
      (𝐦𝐚𝐭) (plusTwist X R ex) (plusAct X R ex)) (plusTabs_hrepR X R ex Gx val hval) (𝐜𝐨𝐝𝐞) (couponArity (plusRD X R
      ex).signature + 1) (couponArity (plusRD X R ex).signature + 1))
  rdOP := (routeRdOP (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusGl X R) (plusRD X R ex) (𝐝) (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫)
      (routeUntyped X R) (fun b => (plusUntyped_readerCountT X R ex b).symm) (plusCouponOutLS X R ex) (𝐜𝐨𝐝𝐞)
      (couponArity (plusRD X R ex).signature + 1) (couponArity (plusRD X R ex).signature + 1))
  islP := (constant _ _ (fun _ => none))
  rtP := (rtFrProgram (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusGl X R) (plusRD X R ex) (𝐝) (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (routeUntyped X
      R) (fun b => (plusUntyped_readerCountT X R ex b).symm) (plusAct X R ex))
  tabOP := ((tabOPK (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusGl X R) (plusRD X R ex) (𝐝) (𝐓𝐋𝐔) (routeUntyped X R)
      (plusClStrandP X R ex) O.s₀ (plusTrLabel X R) (constant _ _ false) (constant _ _ []) (constant _ _ [])).comp
      (rtFrProgram (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusGl X R) (plusRD X R ex) (𝐝) (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (routeUntyped X R)
      (fun b => (plusUntyped_readerCountT X R ex b).symm) (plusAct X R ex)))
  islandTokProgram := (constant _ _ false)
  carriesC := (fun _ => true)
  d₀ := (textLabelCount (plusRD X R ex))
  code₀ := (textLabelCode (plusRD X R ex))
  mat := 𝐦𝐚𝐭
  Im := (plusTypedImage X R ex)
  couponOut := (plusCouponOutS X R ex)
  couponLetters := (plusCouponOutS_letters X R ex)
  cl := (plusClStrand X R ex)
  tr := (plusTrStrand X R)
  hr := (readerCount_le_textLabelCount (𝐑𝐓))
  stripL := (fun _ => false)
  carries := (plusCarriesT X R ex (plusCarries X R ex) (plusSmT X R ex))
  leaf := (routeLeafTD (𝐓𝐛) (plusWL X R ex) (plusCouponOutS X R ex))
  gateE := (plusGateES X R ex 𝐏𝐭 (EvenProg.scalarLedgerOps Γ k))
  idE := (idProbeH (plusMLs X R ex) (𝐏𝐭) (EvenProg.scalarLedgerOps Γ k).wt)
  leafCol := (routeLeafTDCol (𝐓𝐛) (plusWL X R ex))
  letE := ((plusWL X R ex).idLetterE (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusRD X R ex).signature (𝐦𝐚𝐭) (plusTwist X R ex) (𝐓𝐛))
  emptyE := ((plusWL X R ex).idEmptyE (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusRD X R ex).signature (𝐦𝐚𝐭) (plusTwist X R ex) (𝐓𝐛))
  lo' := (plusTD X R ex).lo
  hd' := ((plusTD X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜))
  hF' := (plusTD_capsForced X R ex)
  WL := (plusWL X R ex)
  Aw := (plusTwist X R ex)
  closeL := (fun _ => false)
  localL := (fun _ => false)
  leafL := (fun _ => false)
  KT := O.KT
  Cw := O.Cw
  ew := O.ew
  c₀ := O.c₀
  BaseP := O.BaseP
  domP := 𝐝𝐨𝐦
  zstarProgram := constant _ _ true
  off := fun x {_E} {_ps} hE z hd => plusEntry_off X R ex cb wsOf cOf exprDecoP letterP letter_run hexpP0 x hE z hd
  offZ := fun _ {_E} {_ps} _ _ _ hz => by simp [constant_run] at hz
  tup := O.tup
  root := fun x {_E} {_ps} hE z hd _ => O.root x hE z hd

end Open

end SymPlGH.Paper.Section14Record
