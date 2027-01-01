module

public import SymPlGH.Paper.Section14RecordPlusEntryTupleKitCore
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslPPlus
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslandsKept
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkSFields
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkSIsland
public import SymPlGH.Even.Direct.TD.TDCoreOutputs
public import SymPlGH.Even.Direct.TD.TDStripProg
public import SymPlGH.Even.Direct.TD.TDKfOutputs
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslandsBank
public import SymPlGH.Even.Direct.Route.RouteLocLabelsP

/-!
# The program of the hook of the island cores of an entry of `D⁺` at the coupon matrix of the islands (Lemma 14.43)

At the kit, the program of the hook of the island cores of the walk of an entry of `D⁺` is the program of the hook at
the caps of the probe fold (`routeIslPLK`) over the island data of the kit, at the coupon matrix of the islands
`plusMatP` and the labels of the gates of the strips there (`plusIslPI`): the matrix at which
the probe rows at the lifts lie in one finite bank.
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


/-- The untyped letter of a typed slot. -/
local notation "𝐔𝐋" => untypeLetter (R := plusTDatum X 𝐑 𝐱) (R₀ := plusRD X 𝐑 𝐱) 𝐫𝐝 (routeUntyped X 𝐑)
  (fun b => (plusUntyped_readerCountT X 𝐑 𝐱 b).symm)
/-- The coupon matrix of the islands. -/
local notation "𝐦𝐏" => plusMatP X 𝐑 𝐱
/-- The gate labels of the strips at the coupon matrix of the islands. -/
local notation "𝐠𝐥" => fun a Q => plusGateLabelsAt X 𝐑 𝐱 (plusMatP X 𝐑 𝐱) a Q
/-- The weight of the ledger. -/
local notation "𝐰𝐭" => (EvenProg.scalarLedgerOps Γ k).wt
/-- The consistent labellings at the lifts. -/
local notation "𝐂𝐨𝐧𝐬" => (𝐓𝐋𝐔).consTL (plusTD_laws X 𝐑 𝐱) 𝐦𝐏 (plusTwist X 𝐑 𝐱) (plusAct X 𝐑 𝐱) 𝐫𝐝
/-- The local matrices at the lifts. -/
local notation "𝐥𝐦𝐚𝐭" => (𝐓𝐋𝐔).lmatTL (plusTD_laws X 𝐑 𝐱) 𝐦𝐏 (plusTwist X 𝐑 𝐱) 𝐫𝐝 𝐡𝐫 (plusMLs X 𝐑 𝐱)
/-- The probe rows at the lifts. -/
local notation "𝐩𝐫𝐨𝐰" => (𝐓𝐋𝐔).prowTL (plusTD_laws X 𝐑 𝐱) 𝐦𝐏 (plusTwist X 𝐑 𝐱) 𝐫𝐝 𝐡𝐫 (plusMLs X 𝐑 𝐱)
/-- **The program of the hook of the island cores of an entry of `D⁺` at the coupon matrix of the islands** (Lemma 14.43): `routeIslPLK` at the datum, the tables and the lifted letters of `D⁺`, the island data of the
kit, the label programs of the closure, local and strip labels of the island cores of the route, the coupon matrix of
the islands `plusMatP` and the labels of the gates of the strips there (`plusGateLabelsAt`). -/
def plusIslPI := routeIslPLK (D := 𝐃𝐩) (railT := routeRail X) (Tb := 𝐓𝐛) (LB := EvenProg.scalarLedgerOps Γ k)
    (Gl := plusGl X 𝐑) (d := 𝐝) (readers := 𝐫𝐝) (hreaders := 𝐡𝐫) (un := routeUntyped X 𝐑)
    (hun := fun b => (plusUntyped_readerCountT X 𝐑 𝐱 b).symm) (act := plusAct X 𝐑 𝐱) (Pt := 𝐏𝐭) (Rd := 𝐑𝐝)
    (code₀ := textLabelCode (plusRD X 𝐑 𝐱)) (locLP := routeLocLP (𝕋) (𝕋).islandLabel)
    (stripLP := routeStripLP (𝕋) (𝕋).islandLabel) (hr := readerCount_le_textLabelCount (𝐑𝐓))
    (code := 𝐜𝐨𝐝𝐞) (hrL := plusReaders_le X 𝐑 𝐱) (wt := 𝐰𝐭) (Cons := 𝐂𝐨𝐧𝐬) (lift := (𝐓𝐋𝐔).σ)
    (ty := fun w l => (𝐓𝐋𝐔).word w l) (lmatL := 𝐥𝐦𝐚𝐭) (prowL := 𝐩𝐫𝐨𝐰)
    (eS := EvenProg.slotLBits (plusRD X 𝐑 𝐱).letters (𝐫𝐝)) (sF := 𝐔𝐋) (sD := 𝐔𝐋) (mat := 𝐦𝐏) (A := plusTwist X 𝐑 𝐱)
    (ML := plusMLs X 𝐑 𝐱) (gl := 𝐠𝐥)

end Open

end SymPlGH.Paper.Section14Record
