module

public import SymPlGH.Paper.Section14RecordTableLedgerEntriesPrivate
public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootInputsKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootLabels
public import SymPlGH.Paper.Section14RecordPlusEntryPartialSums

/-!
# The vanishing off the gate and the root data of a private entry of `D⁺` at the kit (Lemma 14.37; Section 14.10,
Lemma 14.46)

At the kit, for the data `Dt` of a private entry at a tuple of the domain:

* off the gate of the carried positions the record sums to zero over the labellings agreeing with the tuple
  (`privEntry_offZ_at`): a nonzero agreeing record gives some compatible turn tuple, every compatible turn tuple is
  the turn tuple of the chains, which is the turn tuple of the oracle, and the gate fails only when that tuple is not
  the unique compatible one;
* inside the gate the root data hold (`privEntry_root_at`): the record is the root read of its full row and nonzero
  only at consistent labellings, a consistent labelling is fixed by the tuple and the turns, the labelling with a
  nonzero record reads the turns of the oracle, and the inputs of the walk are reached at the compatible turn tuple of
  the oracle.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.UnitEquation
  SymPlGH.Record SymPlGH.Core SymPlGH.Bridge SymPlGH.Paper.Section14RecordKit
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

set_option quotPrecheck false
set_option hygiene false

local notation "𝐑" => routeTyping X
local notation "𝐱" => kitExtra X B V
local notation "𝐭𝐛𝐥" => plusIslandTableI X B V
local notation "𝐫𝐚𝐢𝐥" => routeRail X
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel

variable
    {mG : ℕ} (Gx : Fin mG → Σ u v, OExpr (plusTDatum X 𝐑 𝐱).signature u v)
  (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
  (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
  (hval : ∀ c ∈ plusEntryF X 𝐑 𝐱 Gx, ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c)
  {Ctx : Type} (cb : BitEncoding Ctx) (wsOf : Ctx → WordProgram) (cOf : Ctx → CExpr (plusRD X 𝐑 𝐱).signature)
  (exprDecoP : Program Ctx (CExpr (plusRD X 𝐑 𝐱).signature × DecoProgram) cb
    (prodBitEncoding compressBits decoProgramBits))
  (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = ((datumExpansionAt (plusLo X 𝐑 𝐱) ((plusCore X 𝐑 𝐱).lo_dual_datum
    (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) 𝐫𝐚𝐢𝐥
    𝐭𝐛𝐥).letterOf x).val)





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
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) 𝐫𝐚𝐢𝐥 𝐭𝐛𝐥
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
local notation "𝐝𝐨𝐦" => plusDomP (𝐓𝐋𝐔) (datumExpansionAt (plusLo X 𝐑 𝐱) 𝐡𝐝₀ 𝐫𝐚𝐢𝐥 𝐭𝐛𝐥)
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
  (closeL localL : ℕ → Bool)


variable (s₀ : Σ a : Fin 𝐑𝐓.letters, Fin (𝐑𝐓.readerCount a)) (KT Cw ew : ℕ)
  (BaseP : Program (Ctx × List (Fin 𝐝)) (TDBase 𝐓𝐛 (plusGl X 𝐑))
    (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝))) (tdBaseBits 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k)
      (plusGl X 𝐑)))

section Assembly

attribute [local irreducible] plusCore plusTD

/-- **The data of a private entry of the kit at a tuple.** -/
abbrev PrivTupKit (x : Ctx) (ys : List (Fin 𝐝)) : Type 1 :=
  TDEntryTupleDataA (RT := 𝐑𝐓) (laws := plusTD_laws X 𝐑 𝐱) (M := plusML X 𝐑 𝐱) (hsize := plusML_size_pos X 𝐑
          𝐱) (val := val) 𝐓𝐛
          (EvenProg.scalarLedgerOps Γ k) (plusGl X 𝐑) (plusRD X 𝐑 𝐱) 𝐇 𝐝 𝐓𝐋𝐔 𝐫𝐝 𝐡𝐫 (routeUntyped X 𝐑) (fun b =>
            (plusUntyped_readerCountT X 𝐑 𝐱 b).symm) (plusAct X 𝐑 𝐱)
          (plusLo X 𝐑 𝐱) (routeTypedLetter (routeKeyData X 𝐑).names (routePerm X)) (plusTD X 𝐑 𝐱).lo (plusSlotTwist
            X 𝐑 𝐱) (plusUntyped_readerCountT X 𝐑 𝐱) (plusUntyped_loT X 𝐑 𝐱) (plusWord_hlo X 𝐑 𝐱) (plusWord_hdual
            X 𝐑 𝐱) (plusWord_hmate X 𝐑 𝐱) (plusActsOnSorts X 𝐑 𝐱) (routeLeafTDP (𝐓𝐛) (plusWL X 𝐑 𝐱)
            (EvenProg.scalarLedgerOps Γ k)) (routeLeafTDLK (𝐓𝐛) (plusWL X 𝐑 𝐱) (EvenProg.scalarLedgerOps Γ k))
            (plusCupFbP X 𝐑 𝐱 (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusCarriesT X 𝐑 𝐱 (plusCarries X 𝐑 𝐱) (plusSmT
            X 𝐑 𝐱)) (plusTD X 𝐑 𝐱).lo ((plusTD X 𝐑 𝐱).lo_dual_datum (f := 𝐟) (conj := 𝐜)) (fun _ _ _ => none))
            (plusCapFbP X 𝐑 𝐱 (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusCarriesT X 𝐑 𝐱 (plusCarries X 𝐑 𝐱) (plusSmT
            X 𝐑 𝐱)) (plusTD X 𝐑 𝐱).lo ((plusTD X 𝐑 𝐱).lo_dual_datum (f := 𝐟) (conj := 𝐜)) (plusTD_capsForced X 𝐑
            𝐱) (fun _ _ _ => none)) 𝐏𝐭 𝐑𝐝 (plusClStrandP X 𝐑 𝐱) (plusTrStrandP X 𝐑) (plusGateEPS X 𝐑 𝐱 𝐏𝐭
                (EvenProg.scalarLedgerOps Γ k)) (EvenProg.idTabProgram (𝐏𝐭)
              (EvenProg.scalarLedgerOps Γ k) (idProbeH (plusMLs X 𝐑 𝐱) (𝐏𝐭) (EvenProg.scalarLedgerOps Γ k).wt)) s₀
              (plusGateWBS X 𝐑 𝐱 𝐏𝐭 (EvenProg.scalarLedgerOps Γ k)) (idWB (𝐏𝐭) (EvenProg.scalarLedgerOps Γ k)
                  (idProbeH (plusMLs X 𝐑 𝐱) (𝐏𝐭) (EvenProg.scalarLedgerOps
              Γ k).wt))
          (plusTrLabel X 𝐑) (EvenProg.letTabProgram (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (𝐫𝐝) 𝐇 ((plusWL X 𝐑 𝐱).idLetterE
            (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusRD X 𝐑 𝐱).signature (𝐦𝐚𝐭) (plusTwist X 𝐑 𝐱) (𝐓𝐛))) (EvenProg.emptyTabProgram (𝐓𝐛)
            (EvenProg.scalarLedgerOps Γ k) 𝐇 ((plusWL X 𝐑 𝐱).idEmptyE (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusRD X 𝐑 𝐱).signature
            (𝐦𝐚𝐭) (plusTwist X 𝐑 𝐱) (𝐓𝐛))) (max (EvenProg.letWB (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (𝐫𝐝) 𝐇 ((plusWL
            X 𝐑 𝐱).idLetterE (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusRD X 𝐑 𝐱).signature (𝐦𝐚𝐭) (plusTwist X 𝐑 𝐱) (𝐓𝐛)))
            (EvenProg.emptyWB (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) 𝐇 ((plusWL X 𝐑 𝐱).idEmptyE (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusRD
            X 𝐑 𝐱).signature (𝐦𝐚𝐭) (plusTwist X 𝐑 𝐱) (𝐓𝐛)))) (routeOccTP (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k)
              (plusRD X 𝐑 𝐱) (𝐝) (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusCouponOutLS X 𝐑 𝐱) (plusRowL X 𝐑 𝐱) (routeOccOK (plusML X 𝐑
              𝐱) (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusCouponOutLS X 𝐑 𝐱) (𝐦𝐚𝐭) (plusTwist X 𝐑 𝐱) (plusAct X 𝐑 𝐱)) (plusTabs_hrep
              X 𝐑 𝐱 Gx val hval) (𝐜𝐨𝐝𝐞) (Finset.univ.sup fun j => ((plusRD X 𝐑 𝐱).signature.input j).length))
              (Finset.univ.sup fun j => ((plusRD X 𝐑
            𝐱).signature.input j).length) (routeRdP (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusGl X 𝐑) (plusRD X 𝐑 𝐱)
              (𝐝) (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (routeUntyped X 𝐑) (fun b => (plusUntyped_readerCountT X 𝐑 𝐱 b).symm)
              (plusCouponOutS X 𝐑 𝐱) (plusCarriesT X 𝐑 𝐱 (plusCarries X 𝐑 𝐱) (plusSmT X 𝐑 𝐱)) (routeLeafTD (𝐓𝐛)
              (plusWL X 𝐑 𝐱) (plusCouponOutS X 𝐑 𝐱)) (plusTypedImage X 𝐑 𝐱) (plusCouponOutLS X 𝐑 𝐱) (plusRowL X 𝐑
              𝐱) (routeOccROK (plusML X 𝐑 𝐱) (𝐓𝐋𝐔) (𝐫𝐝) (𝐦𝐚𝐭) (plusTwist X 𝐑 𝐱) (plusAct X 𝐑 𝐱)) (plusTabs_hrepR
              X 𝐑 𝐱 Gx val hval) (𝐜𝐨𝐝𝐞) (couponArity (plusRD X 𝐑 𝐱).signature + 1) (couponArity (plusRD X 𝐑
              𝐱).signature + 1)) (routeRdOP (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusGl X 𝐑) (plusRD X 𝐑 𝐱) (𝐝)
              (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (routeUntyped X 𝐑) (fun b => (plusUntyped_readerCountT X 𝐑 𝐱 b).symm) (plusCouponOutLS
              X 𝐑 𝐱) (𝐜𝐨𝐝𝐞) (couponArity (plusRD X 𝐑 𝐱).signature + 1) (couponArity (plusRD X 𝐑 𝐱).signature + 1))
              islP (rtFrProgram (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusGl X 𝐑)
            (plusRD X 𝐑 𝐱) (𝐝) (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (routeUntyped X 𝐑) (fun b => (plusUntyped_readerCountT X 𝐑 𝐱
            b).symm) (plusAct X 𝐑 𝐱)) tabOP islandTokProgram (fun _ => false) cb
          (plusEnvInP 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusGl X 𝐑) cb exprDecoP BaseP) (plusLo X 𝐑 𝐱) 𝐡𝐝₀ 𝐫𝐚𝐢𝐥
            𝐭𝐛𝐥 letterP letter_run
          𝐜𝐨𝐝𝐞 (textLabelCode (plusRD X 𝐑 𝐱)) (plusTypedImage X 𝐑 𝐱) (plusCouponOutS X 𝐑 𝐱) (plusClStrand X 𝐑 𝐱)
            (plusTrStrand X 𝐑) (readerCount_le_textLabelCount (𝐑𝐓)) (coreStripL 𝐤) (plusCarriesT X 𝐑 𝐱 (plusCarries
                X 𝐑
            𝐱) (plusSmT X 𝐑 𝐱)) (routeLeafTD (𝐓𝐛) (plusWL X 𝐑 𝐱) (plusCouponOutS X 𝐑 𝐱)) (plusGateES X 𝐑 𝐱 𝐏𝐭
                (EvenProg.scalarLedgerOps Γ k)) (idProbeH (plusMLs
              X 𝐑 𝐱) (𝐏𝐭) (EvenProg.scalarLedgerOps Γ k).wt)
            (routeLeafTDCol (𝐓𝐛) (plusWL X 𝐑 𝐱)) ((plusWL X 𝐑 𝐱).idLetterE (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusRD X 𝐑
            𝐱).signature (𝐦𝐚𝐭) (plusTwist X 𝐑 𝐱) (𝐓𝐛)) ((plusWL X 𝐑 𝐱).idEmptyE (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusRD X 𝐑
            𝐱).signature (𝐦𝐚𝐭) (plusTwist X 𝐑 𝐱) (𝐓𝐛)) (plusTD X 𝐑 𝐱).lo ((plusTD X 𝐑 𝐱).lo_dual_datum (f := 𝐟)
            (conj := 𝐜)) (plusTD_capsForced X 𝐑 𝐱) (plusWL X 𝐑 𝐱) (plusTwist X 𝐑 𝐱) closeL
          localL (coreLeafL 𝐤) KT Cw ew (plusReaders_le X 𝐑 𝐱) wsOf cOf x ys

/-- **The root data of a private entry of the kit at a tuple of the domain.** -/
abbrev PrivRootKit (x : Ctx) {E : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps : List ℕ} (z : Fin ps.length → Fin 𝐝)
    (Dt : PrivTupKit X B V Gx Γ k val hval cb wsOf cOf exprDecoP letterP letter_run islP tabOP islandTokProgram closeL localL
      s₀ KT Cw ew BaseP x (List.ofFn z)) : Prop :=
  TDEntryRootDataA (RT := 𝐑𝐓) (laws := plusTD_laws X 𝐑 𝐱) (M := plusML X 𝐑 𝐱) (hsize := plusML_size_pos X 𝐑 𝐱)
        (val := val) 𝐓𝐛
          (EvenProg.scalarLedgerOps Γ k) (plusGl X 𝐑) (plusRD X 𝐑 𝐱) 𝐇 𝐝 𝐓𝐋𝐔 𝐫𝐝 𝐡𝐫 (routeUntyped X 𝐑) (fun b =>
            (plusUntyped_readerCountT X 𝐑 𝐱 b).symm) (plusAct X 𝐑 𝐱)
          (plusLo X 𝐑 𝐱) (routeTypedLetter (routeKeyData X 𝐑).names (routePerm X)) (plusTD X 𝐑 𝐱).lo (plusSlotTwist
            X 𝐑 𝐱) (plusUntyped_readerCountT X 𝐑 𝐱) (plusUntyped_loT X 𝐑 𝐱) (plusWord_hlo X 𝐑 𝐱) (plusWord_hdual
            X 𝐑 𝐱) (plusWord_hmate X 𝐑 𝐱) (plusActsOnSorts X 𝐑 𝐱) (routeLeafTDP (𝐓𝐛) (plusWL X 𝐑 𝐱)
            (EvenProg.scalarLedgerOps Γ k)) (routeLeafTDLK (𝐓𝐛) (plusWL X 𝐑 𝐱) (EvenProg.scalarLedgerOps Γ k))
            (plusCupFbP X 𝐑 𝐱 (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusCarriesT X 𝐑 𝐱 (plusCarries X 𝐑 𝐱) (plusSmT
            X 𝐑 𝐱)) (plusTD X 𝐑 𝐱).lo ((plusTD X 𝐑 𝐱).lo_dual_datum (f := 𝐟) (conj := 𝐜)) (fun _ _ _ => none))
            (plusCapFbP X 𝐑 𝐱 (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusCarriesT X 𝐑 𝐱 (plusCarries X 𝐑 𝐱) (plusSmT
            X 𝐑 𝐱)) (plusTD X 𝐑 𝐱).lo ((plusTD X 𝐑 𝐱).lo_dual_datum (f := 𝐟) (conj := 𝐜)) (plusTD_capsForced X 𝐑
            𝐱) (fun _ _ _ => none)) 𝐏𝐭 𝐑𝐝 (plusClStrandP X 𝐑 𝐱) (plusTrStrandP X 𝐑) (plusGateEPS X 𝐑 𝐱 𝐏𝐭
                (EvenProg.scalarLedgerOps Γ k)) (EvenProg.idTabProgram (𝐏𝐭)
              (EvenProg.scalarLedgerOps Γ k) (idProbeH (plusMLs X 𝐑 𝐱) (𝐏𝐭) (EvenProg.scalarLedgerOps Γ k).wt)) s₀
              (plusGateWBS X 𝐑 𝐱 𝐏𝐭 (EvenProg.scalarLedgerOps Γ k)) (idWB (𝐏𝐭) (EvenProg.scalarLedgerOps Γ k)
                  (idProbeH (plusMLs X 𝐑 𝐱) (𝐏𝐭) (EvenProg.scalarLedgerOps
              Γ k).wt))
          (plusTrLabel X 𝐑) (EvenProg.letTabProgram (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (𝐫𝐝) 𝐇 ((plusWL X 𝐑 𝐱).idLetterE
            (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusRD X 𝐑 𝐱).signature (𝐦𝐚𝐭) (plusTwist X 𝐑 𝐱) (𝐓𝐛))) (EvenProg.emptyTabProgram (𝐓𝐛)
            (EvenProg.scalarLedgerOps Γ k) 𝐇 ((plusWL X 𝐑 𝐱).idEmptyE (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusRD X 𝐑 𝐱).signature
            (𝐦𝐚𝐭) (plusTwist X 𝐑 𝐱) (𝐓𝐛))) (max (EvenProg.letWB (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (𝐫𝐝) 𝐇 ((plusWL
            X 𝐑 𝐱).idLetterE (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusRD X 𝐑 𝐱).signature (𝐦𝐚𝐭) (plusTwist X 𝐑 𝐱) (𝐓𝐛)))
            (EvenProg.emptyWB (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) 𝐇 ((plusWL X 𝐑 𝐱).idEmptyE (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusRD
            X 𝐑 𝐱).signature (𝐦𝐚𝐭) (plusTwist X 𝐑 𝐱) (𝐓𝐛)))) (routeOccTP (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k)
              (plusRD X 𝐑 𝐱) (𝐝) (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusCouponOutLS X 𝐑 𝐱) (plusRowL X 𝐑 𝐱) (routeOccOK (plusML X 𝐑
              𝐱) (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusCouponOutLS X 𝐑 𝐱) (𝐦𝐚𝐭) (plusTwist X 𝐑 𝐱) (plusAct X 𝐑 𝐱)) (plusTabs_hrep
              X 𝐑 𝐱 Gx val hval) (𝐜𝐨𝐝𝐞) (Finset.univ.sup fun j => ((plusRD X 𝐑 𝐱).signature.input j).length))
              (Finset.univ.sup fun j => ((plusRD X 𝐑
            𝐱).signature.input j).length) (routeRdP (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusGl X 𝐑) (plusRD X 𝐑 𝐱)
              (𝐝) (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (routeUntyped X 𝐑) (fun b => (plusUntyped_readerCountT X 𝐑 𝐱 b).symm)
              (plusCouponOutS X 𝐑 𝐱) (plusCarriesT X 𝐑 𝐱 (plusCarries X 𝐑 𝐱) (plusSmT X 𝐑 𝐱)) (routeLeafTD (𝐓𝐛)
              (plusWL X 𝐑 𝐱) (plusCouponOutS X 𝐑 𝐱)) (plusTypedImage X 𝐑 𝐱) (plusCouponOutLS X 𝐑 𝐱) (plusRowL X 𝐑
              𝐱) (routeOccROK (plusML X 𝐑 𝐱) (𝐓𝐋𝐔) (𝐫𝐝) (𝐦𝐚𝐭) (plusTwist X 𝐑 𝐱) (plusAct X 𝐑 𝐱)) (plusTabs_hrepR
              X 𝐑 𝐱 Gx val hval) (𝐜𝐨𝐝𝐞) (couponArity (plusRD X 𝐑 𝐱).signature + 1) (couponArity (plusRD X 𝐑
              𝐱).signature + 1)) (routeRdOP (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusGl X 𝐑) (plusRD X 𝐑 𝐱) (𝐝)
              (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (routeUntyped X 𝐑) (fun b => (plusUntyped_readerCountT X 𝐑 𝐱 b).symm) (plusCouponOutLS
              X 𝐑 𝐱) (𝐜𝐨𝐝𝐞) (couponArity (plusRD X 𝐑 𝐱).signature + 1) (couponArity (plusRD X 𝐑 𝐱).signature + 1))
              islP (rtFrProgram (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusGl X 𝐑)
            (plusRD X 𝐑 𝐱) (𝐝) (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (routeUntyped X 𝐑) (fun b => (plusUntyped_readerCountT X 𝐑 𝐱
            b).symm) (plusAct X 𝐑 𝐱)) tabOP islandTokProgram (fun _ => false) cb
          (plusEnvInP 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusGl X 𝐑) cb exprDecoP BaseP) (plusLo X 𝐑 𝐱) 𝐡𝐝₀ 𝐫𝐚𝐢𝐥
            𝐭𝐛𝐥 letterP letter_run
          𝐜𝐨𝐝𝐞 (textLabelCode (plusRD X 𝐑 𝐱)) (plusTypedImage X 𝐑 𝐱) (plusCouponOutS X 𝐑 𝐱) (plusClStrand X 𝐑 𝐱)
            (plusTrStrand X 𝐑) (readerCount_le_textLabelCount (𝐑𝐓)) (coreStripL 𝐤) (plusCarriesT X 𝐑 𝐱 (plusCarries
                X 𝐑
            𝐱) (plusSmT X 𝐑 𝐱)) (routeLeafTD (𝐓𝐛) (plusWL X 𝐑 𝐱) (plusCouponOutS X 𝐑 𝐱)) (plusGateES X 𝐑 𝐱 𝐏𝐭
                (EvenProg.scalarLedgerOps Γ k)) (idProbeH (plusMLs
              X 𝐑 𝐱) (𝐏𝐭) (EvenProg.scalarLedgerOps Γ k).wt)
            (routeLeafTDCol (𝐓𝐛) (plusWL X 𝐑 𝐱)) ((plusWL X 𝐑 𝐱).idLetterE (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusRD X 𝐑
            𝐱).signature (𝐦𝐚𝐭) (plusTwist X 𝐑 𝐱) (𝐓𝐛)) ((plusWL X 𝐑 𝐱).idEmptyE (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusRD X 𝐑
            𝐱).signature (𝐦𝐚𝐭) (plusTwist X 𝐑 𝐱) (𝐓𝐛)) (plusTD X 𝐑 𝐱).lo ((plusTD X 𝐑 𝐱).lo_dual_datum (f := 𝐟)
            (conj := 𝐜)) (plusTD_capsForced X 𝐑 𝐱) (plusWL X 𝐑 𝐱) (plusTwist X 𝐑 𝐱) closeL
          localL (coreLeafL 𝐤) KT Cw ew (plusML X 𝐑 𝐱).readingBlock (plusReaders_le X 𝐑 𝐱) wsOf cOf x z (plusRecord X 𝐑 𝐱 E)
             Dt

/-- **The inputs of the walk of a private entry of the kit at a tuple of the domain.** -/
abbrev PrivRootInKit (x : Ctx) {ps : List ℕ} (z : Fin ps.length → Fin 𝐝)
    (Dt : PrivTupKit X B V Gx Γ k val hval cb wsOf cOf exprDecoP letterP letter_run islP tabOP islandTokProgram closeL localL
      s₀ KT Cw ew BaseP x (List.ofFn z)) : Prop :=
  TDEntryRootInA (RT := 𝐑𝐓) (laws := plusTD_laws X 𝐑 𝐱) (M := plusML X 𝐑 𝐱) (hsize := plusML_size_pos X 𝐑 𝐱)
        (val := val) 𝐓𝐛
          (EvenProg.scalarLedgerOps Γ k) (plusGl X 𝐑) (plusRD X 𝐑 𝐱) 𝐇 𝐝 𝐓𝐋𝐔 𝐫𝐝 𝐡𝐫 (routeUntyped X 𝐑) (fun b =>
            (plusUntyped_readerCountT X 𝐑 𝐱 b).symm) (plusAct X 𝐑 𝐱)
          (plusLo X 𝐑 𝐱) (routeTypedLetter (routeKeyData X 𝐑).names (routePerm X)) (plusTD X 𝐑 𝐱).lo (plusSlotTwist
            X 𝐑 𝐱) (plusUntyped_readerCountT X 𝐑 𝐱) (plusUntyped_loT X 𝐑 𝐱) (plusWord_hlo X 𝐑 𝐱) (plusWord_hdual
            X 𝐑 𝐱) (plusWord_hmate X 𝐑 𝐱) (plusActsOnSorts X 𝐑 𝐱) (routeLeafTDP (𝐓𝐛) (plusWL X 𝐑 𝐱)
            (EvenProg.scalarLedgerOps Γ k)) (routeLeafTDLK (𝐓𝐛) (plusWL X 𝐑 𝐱) (EvenProg.scalarLedgerOps Γ k))
            (plusCupFbP X 𝐑 𝐱 (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusCarriesT X 𝐑 𝐱 (plusCarries X 𝐑 𝐱) (plusSmT
            X 𝐑 𝐱)) (plusTD X 𝐑 𝐱).lo ((plusTD X 𝐑 𝐱).lo_dual_datum (f := 𝐟) (conj := 𝐜)) (fun _ _ _ => none))
            (plusCapFbP X 𝐑 𝐱 (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusCarriesT X 𝐑 𝐱 (plusCarries X 𝐑 𝐱) (plusSmT
            X 𝐑 𝐱)) (plusTD X 𝐑 𝐱).lo ((plusTD X 𝐑 𝐱).lo_dual_datum (f := 𝐟) (conj := 𝐜)) (plusTD_capsForced X 𝐑
            𝐱) (fun _ _ _ => none)) 𝐏𝐭 𝐑𝐝 (plusClStrandP X 𝐑 𝐱) (plusTrStrandP X 𝐑) (plusGateEPS X 𝐑 𝐱 𝐏𝐭
                (EvenProg.scalarLedgerOps Γ k)) (EvenProg.idTabProgram (𝐏𝐭)
              (EvenProg.scalarLedgerOps Γ k) (idProbeH (plusMLs X 𝐑 𝐱) (𝐏𝐭) (EvenProg.scalarLedgerOps Γ k).wt)) s₀
              (plusGateWBS X 𝐑 𝐱 𝐏𝐭 (EvenProg.scalarLedgerOps Γ k)) (idWB (𝐏𝐭) (EvenProg.scalarLedgerOps Γ k)
                  (idProbeH (plusMLs X 𝐑 𝐱) (𝐏𝐭) (EvenProg.scalarLedgerOps
              Γ k).wt))
          (plusTrLabel X 𝐑) (EvenProg.letTabProgram (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (𝐫𝐝) 𝐇 ((plusWL X 𝐑 𝐱).idLetterE
            (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusRD X 𝐑 𝐱).signature (𝐦𝐚𝐭) (plusTwist X 𝐑 𝐱) (𝐓𝐛))) (EvenProg.emptyTabProgram (𝐓𝐛)
            (EvenProg.scalarLedgerOps Γ k) 𝐇 ((plusWL X 𝐑 𝐱).idEmptyE (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusRD X 𝐑 𝐱).signature
            (𝐦𝐚𝐭) (plusTwist X 𝐑 𝐱) (𝐓𝐛))) (max (EvenProg.letWB (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (𝐫𝐝) 𝐇 ((plusWL
            X 𝐑 𝐱).idLetterE (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusRD X 𝐑 𝐱).signature (𝐦𝐚𝐭) (plusTwist X 𝐑 𝐱) (𝐓𝐛)))
            (EvenProg.emptyWB (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) 𝐇 ((plusWL X 𝐑 𝐱).idEmptyE (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusRD
            X 𝐑 𝐱).signature (𝐦𝐚𝐭) (plusTwist X 𝐑 𝐱) (𝐓𝐛)))) (routeOccTP (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k)
              (plusRD X 𝐑 𝐱) (𝐝) (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusCouponOutLS X 𝐑 𝐱) (plusRowL X 𝐑 𝐱) (routeOccOK (plusML X 𝐑
              𝐱) (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusCouponOutLS X 𝐑 𝐱) (𝐦𝐚𝐭) (plusTwist X 𝐑 𝐱) (plusAct X 𝐑 𝐱)) (plusTabs_hrep
              X 𝐑 𝐱 Gx val hval) (𝐜𝐨𝐝𝐞) (Finset.univ.sup fun j => ((plusRD X 𝐑 𝐱).signature.input j).length))
              (Finset.univ.sup fun j => ((plusRD X 𝐑
            𝐱).signature.input j).length) (routeRdP (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusGl X 𝐑) (plusRD X 𝐑 𝐱)
              (𝐝) (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (routeUntyped X 𝐑) (fun b => (plusUntyped_readerCountT X 𝐑 𝐱 b).symm)
              (plusCouponOutS X 𝐑 𝐱) (plusCarriesT X 𝐑 𝐱 (plusCarries X 𝐑 𝐱) (plusSmT X 𝐑 𝐱)) (routeLeafTD (𝐓𝐛)
              (plusWL X 𝐑 𝐱) (plusCouponOutS X 𝐑 𝐱)) (plusTypedImage X 𝐑 𝐱) (plusCouponOutLS X 𝐑 𝐱) (plusRowL X 𝐑
              𝐱) (routeOccROK (plusML X 𝐑 𝐱) (𝐓𝐋𝐔) (𝐫𝐝) (𝐦𝐚𝐭) (plusTwist X 𝐑 𝐱) (plusAct X 𝐑 𝐱)) (plusTabs_hrepR
              X 𝐑 𝐱 Gx val hval) (𝐜𝐨𝐝𝐞) (couponArity (plusRD X 𝐑 𝐱).signature + 1) (couponArity (plusRD X 𝐑
              𝐱).signature + 1)) (routeRdOP (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusGl X 𝐑) (plusRD X 𝐑 𝐱) (𝐝)
              (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (routeUntyped X 𝐑) (fun b => (plusUntyped_readerCountT X 𝐑 𝐱 b).symm) (plusCouponOutLS
              X 𝐑 𝐱) (𝐜𝐨𝐝𝐞) (couponArity (plusRD X 𝐑 𝐱).signature + 1) (couponArity (plusRD X 𝐑 𝐱).signature + 1))
              islP (rtFrProgram (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusGl X 𝐑)
            (plusRD X 𝐑 𝐱) (𝐝) (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (routeUntyped X 𝐑) (fun b => (plusUntyped_readerCountT X 𝐑 𝐱
            b).symm) (plusAct X 𝐑 𝐱)) tabOP islandTokProgram (fun _ => false) cb
          (plusEnvInP 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusGl X 𝐑) cb exprDecoP BaseP) (plusLo X 𝐑 𝐱) 𝐡𝐝₀ 𝐫𝐚𝐢𝐥
            𝐭𝐛𝐥 letterP letter_run
          𝐜𝐨𝐝𝐞 (textLabelCode (plusRD X 𝐑 𝐱)) (plusTypedImage X 𝐑 𝐱) (plusCouponOutS X 𝐑 𝐱) (plusClStrand X 𝐑 𝐱)
            (plusTrStrand X 𝐑) (readerCount_le_textLabelCount (𝐑𝐓)) (coreStripL 𝐤) (plusCarriesT X 𝐑 𝐱 (plusCarries
                X 𝐑
            𝐱) (plusSmT X 𝐑 𝐱)) (routeLeafTD (𝐓𝐛) (plusWL X 𝐑 𝐱) (plusCouponOutS X 𝐑 𝐱)) (plusGateES X 𝐑 𝐱 𝐏𝐭
                (EvenProg.scalarLedgerOps Γ k)) (idProbeH (plusMLs
              X 𝐑 𝐱) (𝐏𝐭) (EvenProg.scalarLedgerOps Γ k).wt)
            (routeLeafTDCol (𝐓𝐛) (plusWL X 𝐑 𝐱)) ((plusWL X 𝐑 𝐱).idLetterE (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusRD X 𝐑
            𝐱).signature (𝐦𝐚𝐭) (plusTwist X 𝐑 𝐱) (𝐓𝐛)) ((plusWL X 𝐑 𝐱).idEmptyE (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusRD X 𝐑
            𝐱).signature (𝐦𝐚𝐭) (plusTwist X 𝐑 𝐱) (𝐓𝐛)) (plusTD X 𝐑 𝐱).lo ((plusTD X 𝐑 𝐱).lo_dual_datum (f := 𝐟)
            (conj := 𝐜)) (plusTD_capsForced X 𝐑 𝐱) (plusWL X 𝐑 𝐱) (plusTwist X 𝐑 𝐱) closeL
          localL (coreLeafL 𝐤) KT Cw ew (plusReaders_le X 𝐑 𝐱) wsOf cOf x z
             Dt

set_option hygiene false in
local notation "𝐖" => eraseDecorated Dt.P₀
set_option hygiene false in
local notation "𝐏𝐓" => typedDecoProgram (𝐓𝐋𝐔) (plusLo X 𝐑 𝐱) (routeTypedLetter (routeKeyData X 𝐑).names (routePerm X))
  Dt.P₁
set_option hygiene false in
local notation "𝐃𝐓" => tdReading Dt.D₀ (plusTD X 𝐑 𝐱).lo (routeUntyped X 𝐑) (plusUntyped_readerCountT X 𝐑 𝐱) Dt.vz
  Dt.P₁ (plusAct X 𝐑 𝐱) Dt.κ
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X 𝐑 𝐱) (plusLo X 𝐑 𝐱) (𝐡𝐝₀)
set_option hygiene false in
local notation "𝐈𝐏" => EvenProg.inPC (𝐓𝐋𝐔) (𝐗) (𝐖)
set_option hygiene false in
local notation "𝐎𝐏" => EvenProg.outPC (𝐓𝐋𝐔) (𝐗) (𝐖)
set_option hygiene false in
local notation "𝐓𝐂" => privTabC X 𝐑 𝐱 (routeRail X) (plusIslandTableI X B V) (coreLeafL (𝐤)) (coreStripL (𝐤)) (𝐖)
  (d := 𝐝)
set_option hygiene false in
local notation "𝐓𝐅" => privTabF X 𝐑 𝐱 (routeRail X) (plusIslandTableI X B V) (𝐖) (d := 𝐝)
set_option hygiene false in
local notation "𝐏𝐒" => privPasses X 𝐑 (coreLeafL (𝐤)) (𝐖)
set_option hygiene false in
local notation "𝐓𝐓" => privTabTurns (plusTrLabel X 𝐑) (coreStripL (𝐤)) (coreLeafL (𝐤)) (𝐖)
set_option hygiene false in
local notation "𝐎𝐓" => oracleTurns (readerCount_le_textLabelCount (𝐑𝐓)) (decoAlg (𝐏𝐓) (𝐃𝐓)) Dt.Or Dt.c 0
set_option hygiene false in
local notation "𝐖𝐂" => wordCoords (𝐖) (𝐗) (turnCoords (𝐗) (𝐜𝐮) (𝐖)) Dt.c
set_option hygiene false in
local notation "𝐙" => (𝐓𝐋𝐔).ZStarCL (𝐡𝐫) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐈𝐏) (𝐎𝐏) (𝐗) (𝐖) (𝐜𝐮) (plusCouponOutLS X 𝐑 𝐱)
  (fun _ => false) (𝐓𝐂) (𝐓𝐅) 1 Dt.c (List.ofFn z)
set_option hygiene false in
local notation "𝐂𝐌" t => (𝐓𝐋𝐔).StrandCompatibleCL (𝐡𝐫) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐈𝐏) (𝐎𝐏) (𝐗) (𝐖) (𝐜𝐮)
  (plusCouponOutLS X 𝐑 𝐱) (fun _ => false) (𝐓𝐂) (𝐓𝐅) 1 Dt.c (List.ofFn z) t []
set_option hygiene false in
local notation "𝐂𝐎𝐍𝐒" => (plusTDatum X 𝐑 𝐱).LiftConsistentNode (plusTD_laws X 𝐑 𝐱) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
  ((𝐓𝐋𝐔).passage (plusTD_laws X 𝐑 𝐱)) (𝐦𝐚𝐭) (plusTwist X 𝐑 𝐱) (plusAct X 𝐑 𝐱) (𝐫𝐝) 1
set_option hygiene false in
local notation "𝐅𝐋" => flowTurnsS (𝐓𝐋𝐔) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐈𝐏) (𝐎𝐏) (𝐗) (𝐖) (𝐜𝐮) 1 Dt.c
set_option hygiene false in
local notation "𝐈𝐍𝐏" => fun k => untypeSel (fun a => (plusRD X 𝐑 𝐱).readerCount a) (routeUntyped X 𝐑)
  (fun b => (plusUntyped_readerCountT X 𝐑 𝐱 b).symm) (DecoSel.den (𝐏𝐓) (𝐃𝐓) (Dt.Ir k))
set_option hygiene false in
local notation "𝐃𝐓𝐀" => PrivTupKit X B V Gx Γ k val hval cb wsOf cOf exprDecoP letterP letter_run islP tabOP
  islandTokProgram closeL localL s₀ KT Cw ew BaseP x (List.ofFn z)

/-- **Every compatible turn tuple is the turn tuple of the oracle** at the data of a private entry of the kit, when
the oracle reads the turn tuple of a family of chains with share steps with unsummed starts and the text tuple is in
range. -/
theorem privEntry_uniq_at (x : Ctx) {E : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (𝐗) (wsOf x) (cOf x) = some (⟨[], [], E⟩, ps)) (z : Fin ps.length → Fin (𝐝))
    (Dt : 𝐃𝐓𝐀) (hLN : LeafNodesAt (coreLeafL (𝐤)) (plusIslandI_Zs X B) (𝐖) Dt.c)
    (Ch : ℕ → ℕ × List (Option FlowStep × Bool))
    (hCh : ChainsOKS (plusSm X 𝐑 𝐱) (𝐗) (𝐖) (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) Dt.c Ch)
    (hvar : StartsUnsummedS (plusSm X 𝐑 𝐱) (𝐗) (𝐖) (𝐜𝐮) Dt.c Ch)
    (hO : 𝐎𝐓 = 𝐅𝐋 Ch (List.ofFn z)) (hy : ReadsRange Dt.c (List.ofFn z)) :
    ∀ t : List (Fin (𝐝)), t.length = (𝐖𝐂).length → (𝐂𝐌 t) → t = 𝐎𝐓 := by
  intro t hl hc
  have h : CExpr.expandVars (𝐗) (𝐖) Dt.c = some (⟨[], [], E⟩, ps) := Dt.hexp.trans hE
  have hP := privTablesPassL_kit (routeRail X) (𝐖) (d := 𝐝) (fun _ => false) Dt.c h hLN
  have hV := privTablesValL_kit (routeRail X) (𝐖) (d := 𝐝) Dt.c h hP
  have hin : inLettersC (𝐗) (𝐖) Dt.c = [] := (EvenProg.inLettersC_spec (𝐗) (𝐖) Dt.c h).symm
  have hout : outLettersC (𝐗) (𝐖) Dt.c = [] := (outLettersC_spec (𝐗) (𝐖) Dt.c h).symm
  rw [hO]
  exact (eq_flowTurnsS_of_compatibleSm (plusCouponOutLS_letters X 𝐑 𝐱) (plusSm_dual X 𝐑 𝐱) Dt.c
    (letTyped_of_expandVars (𝐗) (𝐖) Dt.c h) hV hP (privCapsReadSm X 𝐑 𝐱 (plusIslandTableI X B V) (𝐖) Dt.c)
    (privCrossMask_kit (routeRail X) (𝐖) Dt.c h) hin hout 1 Ch hCh hvar (List.ofFn z) t hy hl hc).symm

open Classical in
/-- **Off the gate of the carried positions the record of a private entry of the kit sums to zero over the labellings
agreeing with the tuple** (the field `offZ`): when the gate fails only if the turn tuple of the oracle
is not the unique compatible turn tuple (`hgate`), and an agreeing labelling with a nonzero record gives a compatible
turn tuple (`hrec`). -/
theorem privEntry_offZ_at (x : Ctx) {E : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (𝐗) (wsOf x) (cOf x) = some (⟨[], [], E⟩, ps)) (z : Fin ps.length → Fin (𝐝))
    (Dt : 𝐃𝐓𝐀) (hLN : LeafNodesAt (coreLeafL (𝐤)) (plusIslandI_Zs X B) (𝐖) Dt.c)
    (Ch : ℕ → ℕ × List (Option FlowStep × Bool))
    (hCh : ChainsOKS (plusSm X 𝐑 𝐱) (𝐗) (𝐖) (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) Dt.c Ch)
    (hvar : StartsUnsummedS (plusSm X 𝐑 𝐱) (𝐗) (𝐖) (𝐜𝐮) Dt.c Ch)
    (hO : 𝐎𝐓 = 𝐅𝐋 Ch (List.ofFn z))
    (hgate : (∀ t : List (Fin (𝐝)), t.length = (𝐖𝐂).length → (𝐂𝐌 t) → t = 𝐎𝐓) → ¬ 𝐙)
    (hrec : ∀ ℓ, Agrees (𝐜𝐨𝐝𝐞) (plusReaders_le X 𝐑 𝐱) E ℓ ps (List.ofFn z) → plusRecord X 𝐑 𝐱 E ℓ ≠ 0 → 𝐙) :
    Finset.sum (@Finset.univ _ (Expr.labelsFintype (G := 𝐑𝐓.Perms) (𝐫𝐝) E)) (fun ℓ =>
      if Agrees (𝐜𝐨𝐝𝐞) (plusReaders_le X 𝐑 𝐱) E ℓ ps (List.ofFn z) then plusRecord X 𝐑 𝐱 E ℓ else 0) = 0 := by
  refine Finset.sum_eq_zero fun ℓ _ => ?_
  by_cases ha : Agrees (𝐜𝐨𝐝𝐞) (plusReaders_le X 𝐑 𝐱) E ℓ ps (List.ofFn z)
  · rw [if_pos ha]
    by_contra hne
    have h : CExpr.expandVars (𝐗) (𝐖) Dt.c = some (⟨[], [], E⟩, ps) := Dt.hexp.trans hE
    have hy := readsRange_of_agrees (𝐜𝐨𝐝𝐞) (plusReaders_le X 𝐑 𝐱) (𝐗) (𝐖) h ℓ (List.ofFn z) ha
    exact hgate (privEntry_uniq_at X B V Gx Γ k val hval cb wsOf cOf exprDecoP letterP letter_run islP tabOP
      islandTokProgram closeL localL s₀ KT Cw ew BaseP x hE z Dt hLN Ch hCh hvar hO hy) (hrec ℓ ha hne)
  · rw [if_neg ha]

/-- **The root data of a private entry of the kit at a tuple of the domain inside the gate** (Lemma 14.37; the field
`root`): the record is the root read of its full row (`privRoot_hroot`) and nonzero only at consistent labellings
(`privRoot_hcons`), a consistent labelling is fixed by the tuple and the turns (`privRoot_huniq`), a labelling with a
nonzero record reads the turns of the oracle (`privRoot_hlive`), and inside the gate the turn tuple of the oracle is
compatible (`privRoot_hcomp`) and carries the inputs of the transports (`privRoot_hinp`), from which the inputs of the
walk are reached (`hIn`). -/
theorem privEntry_root_at (x : Ctx) {E : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (𝐗) (wsOf x) (cOf x) = some (⟨[], [], E⟩, ps)) (z : Fin ps.length → Fin (𝐝))
    (Dt : 𝐃𝐓𝐀)
    (hvis : ∀ g, RouteWalkNode (fun _ => false) Dt.isIslandC Dt.c g → IsEvalLeaf (fun _ => false) Dt.isIslandC g →
      ∀ {E' : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v} {qs : List ℕ}, CExpr.expandVars (𝐗) (𝐖) g = some (E', qs) →
        (CExpr.OccReadOI (fun _ => false) Dt.isIslandC g → (𝐓𝐋𝐔).KeepsSelL (𝐫𝐝) (𝐡𝐫) (plusCouponOutLS X 𝐑 𝐱)
          (plusTD_laws X 𝐑 𝐱) (𝐦𝐚𝐭) (plusTwist X 𝐑 𝐱) (plusAct X 𝐑 𝐱) E'.2.2) ∧
          (∀ a ∈ E'.1, ∀ l, (plusML X 𝐑 𝐱).isLine ((𝐓𝐋𝐔).lo l a)) ∧
            ∀ a ∈ E'.2.1, ∀ l, (plusML X 𝐑 𝐱).isLine ((𝐓𝐋𝐔).lo l a))
    (hfit : OracleFits (turnCoords (𝐗) (𝐜𝐮) (𝐖)) (decoAlg (𝐏𝐓) (𝐃𝐓)) Dt.Or Dt.Qr Dt.c 0)
    (hdef : ∃ ℓ, (𝐂𝐎𝐍𝐒) E ℓ ∧ Agrees (𝐜𝐨𝐝𝐞) (plusReaders_le X 𝐑 𝐱) E ℓ ps (List.ofFn z) ∧
      Agrees (𝐜𝐨𝐝𝐞) (plusReaders_le X 𝐑 𝐱) E ℓ (𝐖𝐂) (𝐎𝐓))
    (hLN : LeafNodesAt (coreLeafL (𝐤)) (plusIslandI_Zs X B) (𝐖) Dt.c)
    (Ch : ℕ → ℕ × List (Option FlowStep × Bool))
    (hCh : ChainsOKS (plusSm X 𝐑 𝐱) (𝐗) (𝐖) (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) Dt.c Ch)
    (hvar : StartsUnsummedS (plusSm X 𝐑 𝐱) (𝐗) (𝐖) (𝐜𝐮) Dt.c Ch)
    (hO : 𝐎𝐓 = 𝐅𝐋 Ch (List.ofFn z))
    (hgate : (𝐎𝐓).length = (𝐖𝐂).length → 𝐙)
    (hI : ∀ u o l s t', (u, o, CExpr.table l s t') ∈ wordNodesFrom Dt.c 0 0 → l = plusTrLabel X 𝐑 →
      TSel.letters ((𝐈𝐍𝐏) u) = (portWordAt (𝐖) s).map (𝐗).letterOf ∧
        ∀ k < (portWordAt (𝐖) s).length, ((o, k), ((𝐈𝐍𝐏) u).pos k) ∈
          letterVals (𝐓𝐋𝐔) (𝐡𝐫) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐈𝐏) (𝐎𝐏) (𝐗) (𝐖) (𝐜𝐮) (plusCouponOutLS X 𝐑 𝐱) (𝐓𝐅) 1 Dt.c
            0 0 0 (List.ofFn z) (𝐎𝐓) [])
    (hIn : ∀ ℓ, (𝐂𝐎𝐍𝐒) E ℓ → Agrees (𝐜𝐨𝐝𝐞) (plusReaders_le X 𝐑 𝐱) E ℓ ps (List.ofFn z) →
      Agrees (𝐜𝐨𝐝𝐞) (plusReaders_le X 𝐑 𝐱) E ℓ (𝐖𝐂) (𝐎𝐓) → (𝐂𝐌 (𝐎𝐓)) →
      (𝐓𝐋𝐔).FlowInputsL (𝐡𝐫) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐈𝐏) (𝐎𝐏) (𝐗) (𝐖) (𝐜𝐮) (plusCouponOutLS X 𝐑 𝐱)
        (fun _ => false) (𝐓𝐅) (plusTrLabel X 𝐑) (𝐈𝐍𝐏) 1 Dt.c (List.ofFn z) (𝐎𝐓) 0 [] →
      PrivRootInKit X B V Gx Γ k val hval cb wsOf cOf exprDecoP letterP letter_run islP tabOP islandTokProgram closeL localL
        s₀ KT Cw ew BaseP x z Dt) :
    PrivRootKit X B V Gx Γ k val hval cb wsOf cOf exprDecoP letterP letter_run islP tabOP islandTokProgram closeL localL
      s₀ KT Cw ew BaseP x (E := E) z Dt := by
  have h : CExpr.expandVars (𝐗) (𝐖) Dt.c = some (⟨[], [], E⟩, ps) := Dt.hexp.trans hE
  obtain ⟨ℓ, hc, hy, hw⟩ := hdef
  have hR := readsRange_of_agrees (𝐜𝐨𝐝𝐞) (plusReaders_le X 𝐑 𝐱) (𝐗) (𝐖) h ℓ (List.ofFn z) hy
  have hl : (𝐎𝐓).length = (𝐖𝐂).length := (List.Forall₂.length_eq hw).symm
  have hcomp := privRoot_hcomp X B V (𝐜𝐨𝐝𝐞) (𝐖) h hLN Ch hCh hvar (List.ofFn z) hR _ hO
    (hgate hl)
  have hinp := privRoot_hinp X B V (𝐜𝐨𝐝𝐞) (𝐖) h hLN (plusTrLabel X 𝐑) (𝐈𝐍𝐏) (List.ofFn z)
    (𝐎𝐓) hR hl hcomp hI
  exact ⟨hvis, fun ℓ _ => privRoot_hroot X 𝐑 𝐱 E ℓ, fun ℓ h' => privRoot_hcons X 𝐑 𝐱 E ℓ h',
    fun ℓ ℓ' y τ => privRoot_huniq X 𝐑 𝐱 (routeRail X) (plusIslandTableI X B V) (plusIslandI_forced X B V) (𝐖) Dt.c h
      ℓ ℓ' y τ, hfit, ⟨ℓ, hc, hy, hw⟩,
    privRoot_hlive X B V (𝐜𝐨𝐝𝐞) (plusReaders_le X 𝐑 𝐱) (𝐖) h
      (privTablesPassL_kit (routeRail X) (𝐖) (d := 𝐝) (fun _ => false) Dt.c h hLN) Ch hCh hvar (List.ofFn z)
      (readerCount_le_textLabelCount (𝐑𝐓)) (decoAlg (𝐏𝐓) (𝐃𝐓)) Dt.Or hO,
    hIn ℓ hc hy hw hcomp hinp⟩

open Classical in
/-- **The marginal of the record of a private entry of the kit is the root read of the partial sum of its lifted
terms** (`liftSum`): the record is the root read of the lifted term at the root lift, and the root read is linear. -/
theorem privEntry_marginal_eq {E : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps : List ℕ} (y : List (Fin (𝐝))) :
    Finset.sum (@Finset.univ _ (Expr.labelsFintype (G := 𝐑𝐓.Perms) (𝐫𝐝) E)) (fun ℓ =>
      if Agrees (𝐜𝐨𝐝𝐞) (plusReaders_le X 𝐑 𝐱) E ℓ ps y then plusRecord X 𝐑 𝐱 E ℓ else 0) =
      Expr.readRoot (𝐑𝐓).comul (𝐑𝐓).root (𝐑𝐓).reading
        (liftSum ((𝐑𝐓).regAlgebra (plusTD_laws X 𝐑 𝐱)) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (plusTD_laws X 𝐑 𝐱)) (𝐦𝐚𝐭)
          (twistedResolution (𝐑𝐓) (plusTwist X 𝐑 𝐱)) (𝐫𝐝) ((𝐓𝐋𝐔).liftedReader (𝐫𝐝) (𝐡𝐫)) (𝐜𝐨𝐝𝐞)
          (plusReaders_le X 𝐑 𝐱) 1 E ps y) := by
  unfold liftSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1 h2
  · exact absurd h2 h1
  · exact (map_zero _).symm

open Classical in
/-- **The marginal of the record of a private entry of the kit vanishes where the partial sum of its lifted terms
vanishes** (the field `offZ` from the vanishing of the evaluation expression off the printed values,
`liftSum_evalWith_eq_zero_of_chains`). -/
theorem privEntry_offZ_of_liftSum {E : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps : List ℕ} (y : List (Fin (𝐝)))
    (h0 : liftSum ((𝐑𝐓).regAlgebra (plusTD_laws X 𝐑 𝐱)) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (plusTD_laws X 𝐑 𝐱))
      (𝐦𝐚𝐭) (twistedResolution (𝐑𝐓) (plusTwist X 𝐑 𝐱)) (𝐫𝐝) ((𝐓𝐋𝐔).liftedReader (𝐫𝐝) (𝐡𝐫)) (𝐜𝐨𝐝𝐞)
      (plusReaders_le X 𝐑 𝐱) 1 E ps y = 0) :
    Finset.sum (@Finset.univ _ (Expr.labelsFintype (G := 𝐑𝐓.Perms) (𝐫𝐝) E)) (fun ℓ =>
      if Agrees (𝐜𝐨𝐝𝐞) (plusReaders_le X 𝐑 𝐱) E ℓ ps y then plusRecord X 𝐑 𝐱 E ℓ else 0) = 0 := by
  rw [privEntry_marginal_eq X B V y, h0, map_zero]

/-- **The rest of the data of a private entry of the kit** (Lemma 14.37; `PrivateEntryOpen` at the kit): the data at
every tuple of the domain `tup`, the gate of the carried positions `zstarProgram`, the vanishing of the record off the gate
from the vanishing of the partial sums of the lifted terms there (`privEntry_offZ_of_liftSum`, the partial sums
vanishing off the printed values by `liftSum_evalWith_eq_zero_of_chains`), and the root data inside the gate. -/
def privateEntryOpenKit
    (tup : ∀ (x : Ctx) {E : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps : List ℕ},
      CExpr.expandVars (𝐗) (wsOf x) (cOf x) = some (⟨[], [], E⟩, ps) → ∀ z : Fin ps.length → Fin (𝐝),
        (𝐝𝐨𝐦).run (x, List.ofFn z) = true →
          PrivTupKit X B V Gx Γ k val hval cb wsOf cOf exprDecoP letterP letter_run islP tabOP islandTokProgram closeL
            localL s₀ KT Cw ew BaseP x (List.ofFn z))
    (zstarProgram : Program (Ctx × List (Fin (𝐝))) Bool (prodBitEncoding cb (listBitEncoding (finBitEncoding (𝐝)))) BB)
    (hlift0 : ∀ (x : Ctx) {E : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps : List ℕ},
      CExpr.expandVars (𝐗) (wsOf x) (cOf x) = some (⟨[], [], E⟩, ps) → ∀ z : Fin ps.length → Fin (𝐝),
        (𝐝𝐨𝐦).run (x, List.ofFn z) = true → zstarProgram.run (x, List.ofFn z) = false →
          liftSum ((𝐑𝐓).regAlgebra (plusTD_laws X 𝐑 𝐱)) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (plusTD_laws X 𝐑 𝐱))
            (𝐦𝐚𝐭) (twistedResolution (𝐑𝐓) (plusTwist X 𝐑 𝐱)) (𝐫𝐝) ((𝐓𝐋𝐔).liftedReader (𝐫𝐝) (𝐡𝐫)) (𝐜𝐨𝐝𝐞)
            (plusReaders_le X 𝐑 𝐱) 1 E ps (List.ofFn z) = 0)
    (root : ∀ (x : Ctx) {E : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps : List ℕ}
      (hE : CExpr.expandVars (𝐗) (wsOf x) (cOf x) = some (⟨[], [], E⟩, ps)) (z : Fin ps.length → Fin (𝐝))
      (hd : (𝐝𝐨𝐦).run (x, List.ofFn z) = true), zstarProgram.run (x, List.ofFn z) = true →
        PrivRootKit X B V Gx Γ k val hval cb wsOf cOf exprDecoP letterP letter_run islP tabOP islandTokProgram closeL localL
          s₀ KT Cw ew BaseP x (E := E) z (tup x hE z hd)) :
    PrivateEntryOpen X 𝐑 𝐱 (plusIslandTableI X B V) (routeRail X) Gx Γ k val hval cb wsOf cOf exprDecoP letterP
      letter_run islP tabOP islandTokProgram (fun _ => false) (coreStripL (𝐤)) closeL localL (coreLeafL (𝐤)) where
  s₀ := s₀
  KT := KT
  Cw := Cw
  ew := ew
  c₀ := (plusML X 𝐑 𝐱).readingBlock
  BaseP := BaseP
  zstarProgram := zstarProgram
  offZ := fun x _ _ hE z hd hz => privEntry_offZ_of_liftSum X B V (List.ofFn z) (hlift0 x hE z hd hz)
  tup := tup
  root := root

end Assembly

end SymPlGH.Paper.Section14Record
