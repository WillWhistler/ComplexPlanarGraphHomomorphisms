module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivTupRec
public import SymPlGH.Paper.Section14RecordPlusEntryPrivTupWindows
public import SymPlGH.Even.Direct.Route.RouteTableWords
public import SymPlGH.Paper.Section14RecordPlusEntryDetachedKit

/-!
# The windows of the oracle table of the evaluation expression at the kit (Section 14.10, Lemma 14.47)

At the kit the oracle table of the evaluation expression of a covered record is printed on windows of the key bound
`K` of the island data: every cap of the expression is off the rails or caps the dual port of a colour letter, a port of
one letter (`kit_hcapWin`, from `privEvalCapsAt`), and the target of every leaf of the island cores is a word of the
leaves, of at most `K - 2` letters (`kit_hleafWin`, from `kit_privEvalShapeAt`).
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
/-- The catalogue of the kit. -/
local notation "𝐂𝐚𝐭" => plusCatalogue X B V
/-- The evaluation data of the kit. -/
local notation "𝐄𝐯" => kitEvalData X B V
/-- The evaluation expression of the record. -/
local notation "𝐜𝐄" => (Record.evalWithG 𝐂𝐚𝐭 𝐄𝐯 K ((𝐂𝐚𝐭).stdLegS r.program sel starts) r).2

/-- **Every cap of the evaluation expression of a covered record at the kit is off the rails or on a word of one
letter**, within the key bound of the island data (the window hypothesis `hcap` of `privTurnsP_run`). -/
theorem kit_hcapWin (K : RecordKit) (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K)
    (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hinP : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (sel starts : ℕ → ℕ → ℕ → Bool) (ws' : WordProgram) (hws : ∃ m, ws' = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r ++ m) :
    ∀ e ∈ wordNodesFrom 𝐜𝐄 0 0, ∀ q, e.2.2 = .cap q →
      (ws'.word q.1).length ≤ 𝐃𝐩.K ∨ railWord (routeRail X) (portWordAt ws' q) = false := by
  intro e he q hq
  have h := privEvalCapsAt 𝐄𝐯 K r hcov ws' (kit_portWord_pre X B V K r ws' hws) (routeRail X)
    (routeRail_oldName X B V) hold (kitWiresOld X B V) hinP _ (one_le_couponArity_kit X B V)
    (kit_fixed_le X B V r.program) sel starts (coreCloseL 𝐤)
    (fun i t w sg hi hsg => kitDetached_closeL X B V NT K r hcov t w sg (List.mem_of_getElem? hi) hsg)
    e.2.2 (cOccurs_of_mem_wordNodes _ 0 0 e he) q hq
  rcases h with h | ⟨b, rfl⟩
  · exact Or.inr (railWord_eq_false_of_forall h)
  · left
    have hx : (𝐂𝐚𝐭).colourLetter b true ∈ (𝐂𝐚𝐭).letters := (𝐂𝐚𝐭).colourLetter_mem b true
    show (ws'.word ((𝐂𝐚𝐭).leafAddr r.program (((𝐂𝐚𝐭).colourLetter b false).1,
      !((𝐂𝐚𝐭).colourLetter b false).2))).length ≤ 𝐃𝐩.K
    have hcl : (((𝐂𝐚𝐭).colourLetter b false).1, !((𝐂𝐚𝐭).colourLetter b false).2) = (𝐂𝐚𝐭).colourLetter b true := by
      simp [PlusCatalogue.colourLetter]
    rw [hcl, kit_word_pre X B V K r ws' hws _ (leafAddr_lt_plusProgram 𝐂𝐚𝐭 r.program _),
      (𝐂𝐚𝐭).word_leafAddr r.program _ hx]
    exact 𝐃𝐩.one_le_K

/-- **The target of every leaf of the island cores of the evaluation expression of a covered record at the kit is a
word of the leaves**, within the key bound of the island data (the window hypothesis `hleaf` of `privTurnsP_run`). -/
theorem kit_hleafWin (K : RecordKit) (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K)
    (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hinP : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (hdec : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree), r.exprs[i]? = some (.detached t w) →
      evalDetached 𝐂𝐚𝐭 𝐄𝐯 K r.program t w = some sg → ∀ d ∈ sg.2.2.decs, d ∈ B.decs sg.1)
    (sel starts : ℕ → ℕ → ℕ → Bool) (ws' : WordProgram) (hws : ∃ m, ws' = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r ++ m) :
    ∀ e ∈ wordNodesFrom 𝐜𝐄 0 0, ∀ l s t, e.2.2 = .table l s t → l ≠ plusTrLabel X 𝐑 → coreStripL 𝐤 l = false →
      coreLeafL 𝐤 l = true → (ws'.word t.1).length ≤ 𝐃𝐩.K := by
  intro e he l s t hJ hl _ hleaf
  have SH := kit_privEvalShapeAt X B V K NT r hcov hold hinP hdec sel starts ws' hws
  have hocc := cOccurs_of_mem_wordNodes _ 0 0 e he
  rw [hJ] at hocc
  obtain ⟨J, hJo, hJi, hJt⟩ := exists_island_of_coreTablesIn (decide_eq_true hl) _ SH.1 hocc
  obtain ⟨-, hk | ⟨-, hZ⟩⟩ := SH.2.2.1 J hJo hJi _ hJt
  · have hd := coreLeaf_disj _ l hleaf
    rw [hd.2, Bool.or_false, hd.1] at hk
    cases hk
  · have hK := 𝐃𝐩.K_leaf _ hZ
    have : (portWordAt ws' t).length = (ws'.word t.1).length := by
      unfold portWordAt; split <;> simp [WordNode.dualWord]
    omega

end SymPlGH.Paper.Section14Record
