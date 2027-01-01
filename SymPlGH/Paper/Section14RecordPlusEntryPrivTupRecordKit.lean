module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivTupNodesKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivTupWindowsKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivTupRecordData
public import SymPlGH.Paper.Section14RecordPlusEntryPrivTupInputs
public import SymPlGH.Paper.Section14RecordPlusEntryPrivTupPrograms
public import SymPlGH.Paper.Section14RecordPlusEvalKitPortsBelow
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoTurnsP
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoInputsKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripWordsRecord

/-!
# The oracle facts of the walk of an entry of `D⁺` at the evaluation expression of a record (Lemma 14.37)

At the kit, when the input prints the evaluation expression of a covered well-typed record with the decorated program
of its walk with the input references (`Record.privP0I`), the oracle table of the tuple is the oracle table of the
evaluation expression over the copies (`privTurns` at `Record.privCopyBase`) and the input table is the table of the
input references (`inTurns`), the oracle facts of the walk hold: every transport reads from a port of `D⁺` and a bank
current (`kit_trShape`), so its source node is a concatenation and the input oracle reads the typed source words
(`kit_htrI`); and the premises `hN`, `hCap`, `hSR`, `hlet`, `hone` of the data of an entry hold
(`rec_hN`, `rec_hCap`, `rec_hSR`, `rec_hlet`, `rec_hone`).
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


section LeavesCases

variable {n : ℕ} {S : CouponSignature n} {island : CExpr S → Bool} {Lf Core : CExpr S → Prop}

/-- **A node occurring in an expression with its leaves outside the cores** is a leaf outside the cores, a composite
or a tensor product, or a node of a composite passing the island test. -/
theorem LeavesOut.cases_of_occurs : ∀ {c : CExpr S}, LeavesOut island Lf Core c → ∀ {g : CExpr S}, COccurs g c →
    Lf g ∨ (∃ f h, g = .comp f h ∨ g = .tensor f h) ∨ ∃ J, COccurs J c ∧ island J = true ∧ COccurs g J
  | .comp f g', h, g, hg => by
      rcases h with h | h
      · exact Or.inr (Or.inr ⟨_, .refl, h.1, hg⟩)
      · cases hg with
        | refl => exact Or.inr (Or.inl ⟨f, g', Or.inl rfl⟩)
        | compL hg =>
            rcases LeavesOut.cases_of_occurs h.1 hg with h' | h' | ⟨J, hJ, hi, hgJ⟩
            · exact Or.inl h'
            · exact Or.inr (Or.inl h')
            · exact Or.inr (Or.inr ⟨J, .compL hJ, hi, hgJ⟩)
        | compR hg =>
            rcases LeavesOut.cases_of_occurs h.2 hg with h' | h' | ⟨J, hJ, hi, hgJ⟩
            · exact Or.inl h'
            · exact Or.inr (Or.inl h')
            · exact Or.inr (Or.inr ⟨J, .compR hJ, hi, hgJ⟩)
  | .tensor f g', h, g, hg => by
      cases hg with
      | refl => exact Or.inr (Or.inl ⟨f, g', Or.inr rfl⟩)
      | tens_l hg =>
          rcases LeavesOut.cases_of_occurs h.1 hg with h' | h' | ⟨J, hJ, hi, hgJ⟩
          · exact Or.inl h'
          · exact Or.inr (Or.inl h')
          · exact Or.inr (Or.inr ⟨J, .tens_l hJ, hi, hgJ⟩)
      | tens_r hg =>
          rcases LeavesOut.cases_of_occurs h.2 hg with h' | h' | ⟨J, hJ, hi, hgJ⟩
          · exact Or.inl h'
          · exact Or.inr (Or.inl h')
          · exact Or.inr (Or.inr ⟨J, .tens_r hJ, hi, hgJ⟩)
  | .occ _, h, _, hg => by cases hg; exact Or.inl h
  | .read _, h, _, hg => by cases hg; exact Or.inl h
  | .select _, h, _, hg => by cases hg; exact Or.inl h
  | .table _ _ _, h, _, hg => by cases hg; exact Or.inl h
  | .identity _, h, _, hg => by cases hg; exact Or.inl h
  | .cup _, h, _, hg => by cases hg; exact Or.inl h
  | .cap _, h, _, hg => by cases hg; exact Or.inl h

end LeavesCases

/-- The catalogue of the kit. -/
local notation "𝐂𝐚𝐭" => plusCatalogue X B V
/-- The evaluation data of the kit. -/
local notation "𝐄𝐯" => kitEvalData X B V

/-- **Every transport table of the evaluation expression of a covered record reads from a port of `D⁺` and a bank
current** (`leavesOut_privOutMem` outside the cores, no transport inside them, `kit_privEvalShapeAt`). -/
theorem kit_trShape (NT : NodeTables (plusRD X 𝐑 𝐱).signature) (K : RecordKit) (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K)
    (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hinP : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (hdec : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree), r.exprs[i]? = some (.detached t w) →
      evalDetached 𝐂𝐚𝐭 𝐄𝐯 K r.program t w = some sg → ∀ d ∈ sg.2.2.decs, d ∈ B.decs sg.1)
    (sel starts : ℕ → ℕ → ℕ → Bool) (ws' : WordProgram) (hws : ∃ m, ws' = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r ++ m) :
    ∀ g, COccurs g (Record.evalWithG 𝐂𝐚𝐭 𝐄𝐯 K ((𝐂𝐚𝐭).stdLegS r.program sel starts) r).2 → ∀ l a b,
      g = .table l a b → l = plusTrLabel X 𝐑 → ∃ (a' : ℕ × Bool) (M : ℕ) (N : Letter), (𝐂𝐚𝐭).PortOK r.program a' ∧
        (𝐂𝐚𝐭).bank M ∧ g = .table (𝐂𝐚𝐭).transLabel ((𝐂𝐚𝐭).transAddr r.program a'.1 a'.2 (M, false) true, false)
          ((𝐂𝐚𝐭).transAddr r.program a'.1 a'.2 N false, false) := by
  have hLO := leavesOut_privOutMem 𝐄𝐯 K r hcov ws' (kit_portWord_pre X B V K r ws' hws) (routeRail X)
    (routeRail_oldName X B V) hold (kitWiresOld X B V) hinP
    (fun g => ∃ (a' : ℕ × Bool) (M : ℕ) (N : Letter), (𝐂𝐚𝐭).PortOK r.program a' ∧ (𝐂𝐚𝐭).bank M ∧
      g = .table (𝐂𝐚𝐭).transLabel ((𝐂𝐚𝐭).transAddr r.program a'.1 a'.2 (M, false) true, false)
        ((𝐂𝐚𝐭).transAddr r.program a'.1 a'.2 N false, false))
    (fun a M N ha hM => ⟨a, M, N, ha, hM, rfl⟩) _ (one_le_couponArity_kit X B V) (kit_fixed_le X B V r.program)
    sel starts (island := isIslandC (coreCloseL 𝐤)) (Core := fun _ => True)
    (fun i t w sg core hm hsg hc => by
      refine ⟨?_, trivial⟩
      unfold islandCore at hc
      obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.mp hc
      exact kitDetached_closeL X B V NT K r hcov t w sg (List.mem_of_getElem? hm) hsg)
  intro g hg l a b hgt hl
  rcases hLO.cases_of_occurs hg with h | ⟨f, h, hfh | hfh⟩ | ⟨J, hJ, hJi, hgJ⟩
  · exact (h.1 l a b hgt).2
  · rw [hgt] at hfh; cases hfh
  · rw [hgt] at hfh; cases hfh
  · have SH := kit_privEvalShapeAt X B V K NT r hcov hold hinP hdec sel starts ws' hws
    have hct := SH.2.2.1 J hJ hJi g hgJ
    rw [hgt] at hct
    exact absurd hl hct.1

/-- **The source node of every transport of the evaluation expression of a covered record is the concatenation of a
port node and the leaf of a current** in the erased decorated program with the copies (`transNode_privP0C` at
`kit_trShape`; the hypothesis of `inputs_htrI`). -/
theorem kit_hnode (NT : NodeTables (plusRD X 𝐑 𝐱).signature) (wl : ℕ → Word) (K : RecordKit) (starts : ℕ → ℕ → ℕ → Bool) (varOf : ℕ → ℕ) (r : Record)
    (hcov : r.Covered 𝐂𝐚𝐭 K) (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hinP : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (hdec : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree), r.exprs[i]? = some (.detached t w) →
      evalDetached 𝐂𝐚𝐭 𝐄𝐯 K r.program t w = some sg → ∀ d ∈ sg.2.2.decs, d ∈ B.decs sg.1)
    (hflat : (𝐂𝐚𝐭).flat r.program = flatD wl r.program) :
    ∀ u o s t, (u, o, CExpr.table (plusTrLabel X 𝐑) s t) ∈ wordNodesFrom (Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2 0 0 →
      s.2 = false ∧ s.1 < (eraseDecorated (Record.privP0C 𝐂𝐚𝐭 𝐄𝐯 wl K starts (coreStripL 𝐤) (coreLeafL 𝐤) varOf r)).length ∧
      ∃ x y, (eraseDecorated (Record.privP0C 𝐂𝐚𝐭 𝐄𝐯 wl K starts (coreStripL 𝐤) (coreLeafL 𝐤) varOf r)).getD s.1 .empty =
          .cat x y ∧ x < (Record.privP0C 𝐂𝐚𝐭 𝐄𝐯 wl K starts (coreStripL 𝐤) (coreLeafL 𝐤) varOf r).length ∧
        (eraseDecorated (Record.privP0C 𝐂𝐚𝐭 𝐄𝐯 wl K starts (coreStripL 𝐤) (coreLeafL 𝐤) varOf r)).word y =
          [((eraseDecorated (Record.privP0C 𝐂𝐚𝐭 𝐄𝐯 wl K starts (coreStripL 𝐤) (coreLeafL 𝐤) varOf r)).word y).headD
            (0, false)] ∧
        (eraseDecorated (Record.privP0C 𝐂𝐚𝐭 𝐄𝐯 wl K starts (coreStripL 𝐤) (coreLeafL 𝐤) varOf r)).word s.1 =
          (eraseDecorated (Record.privP0C 𝐂𝐚𝐭 𝐄𝐯 wl K starts (coreStripL 𝐤) (coreLeafL 𝐤) varOf r)).word x ++
            (eraseDecorated (Record.privP0C 𝐂𝐚𝐭 𝐄𝐯 wl K starts (coreStripL 𝐤) (coreLeafL 𝐤) varOf r)).word y := by
  intro u o s t he
  obtain ⟨a', M, N, ha, hM, heq⟩ := kit_trShape X B V NT K r hcov hold hinP hdec (Record.fwdOut 𝐂𝐚𝐭 K r) starts
    (Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r) ⟨[], (List.append_nil _).symm⟩ _ (cOccurs_of_mem_wordNodes _ 0 0 _ he) _ _ _
    rfl rfl
  injection heq with _ hs _
  exact transNode_privP0C 𝐂𝐚𝐭 𝐄𝐯 wl K starts _ _ varOf r hflat
    ⟨a', M, ha.1, mem_nameLetters.mpr (bank_name X 𝐑 hM), hs⟩

section Open

attribute [local irreducible] plusCore plusTD

/-- The typed letters. -/
local notation "𝐭𝐥" => routeTypedLetter (routeKeyData X 𝐑).names (routePerm X)
/-- The word program of the decorated program of the input. -/
local notation "𝐖𝐒" => eraseDecorated (exprDecoP.run x).2
/-- The typed decorated program of the input. -/
local notation "𝐏𝐓" => typedDecoProgram 𝐓𝐋𝐔 (plusLo X 𝐑 𝐱) 𝐭𝐥 (exprDecoP.run x).2
/-- The reading at the typed datum of the input and the tuple. -/
local notation "𝐃𝐓" => tdReading (marksReading (plusLo X 𝐑 𝐱) slot0 (marksProgram.run (x, ys)) ys vals₀)
  (plusTD X 𝐑 𝐱).lo (routeUntyped X 𝐑) (plusUntyped_readerCountT X 𝐑 𝐱) (fun h => (vzP.run (x, ys)).getD h 1)
  (exprDecoP.run x).2 (plusAct X 𝐑 𝐱) (fun i => (kappaP.run (x, ys)).getD i 1)
/-- The turn oracle of the tuple. -/
local notation "𝐎𝐫" => plusTupOr X 𝐑 𝐱 (plusIslandTableI X B V) (routeRail X) cb exprDecoP turnsProgram tvP leafFP x ys
/-- The input oracle of the tuple. -/
local notation "𝐈𝐫" => plusTupIr X 𝐑 𝐱 (plusIslandTableI X B V) (routeRail X) cb exprDecoP insP ivProgram x ys
/-- The word coordinates of the turns. -/
local notation "𝐰𝐩" => turnCoords 𝐗 (letterCupOf (plusLo X 𝐑 𝐱) 𝐡𝐝₀) 𝐖𝐒
/-- The output permutations of the nodes. -/
local notation "𝐎𝐏" => EvenProg.outPC 𝐓𝐋𝐔 𝐗 𝐖𝐒
/-- The condition of the oracle at the word nodes: strip pairs read by reference at the strips. -/
local notation "𝐐𝐰" => fun (g : CExpr (plusRD X 𝐑 𝐱).signature) (σ : DecoSel 𝐑𝐓 𝐑𝐓.Perms) =>
  StripPairW 𝐖𝐒 𝐃𝐩.stripL g (DecoSel.den 𝐏𝐓 𝐃𝐓 σ) ∧
    StripRefAt 𝐖𝐒 𝐏𝐓 (fun y => routeUntyped X 𝐑 (𝐃𝐓.lo y)) 𝐃𝐩.stripL 𝐃𝐩.stripOf g σ
/-- The strips of the route. -/
local notation "𝐬𝐥" => coreStripL 𝐤
/-- The leaves of the route. -/
local notation "𝐝𝐥" => coreLeafL 𝐤
/-- The label of the transports. -/
local notation "𝐭𝐫" => plusTrLabel X 𝐑


/-- **The input oracle of the tuple reads the typed source words at every transport** (the premise `htrI` of the
oracle facts of the walk), when the input prints the evaluation expression of a covered record with the decorated
program with the input references and the input table is the table of the input references (`inputs_htrI` at
`kit_hnode`). -/
theorem kit_htrI (NT : NodeTables (plusRD X 𝐑 𝐱).signature) (wl : ℕ → Word) (K : RecordKit) (starts : ℕ → ℕ → ℕ → Bool) (varOf : ℕ → ℕ) (r : Record)
    (hcov : r.Covered 𝐂𝐚𝐭 K) (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hinP : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (hdec : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree), r.exprs[i]? = some (.detached t w) →
      evalDetached 𝐂𝐚𝐭 𝐄𝐯 K r.program t w = some sg → ∀ d ∈ sg.2.2.decs, d ∈ B.decs sg.1)
    (hflat : (𝐂𝐚𝐭).flat r.program = flatD wl r.program)
    (insP : Program (Ctx × List (Fin 𝐝)) (List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X 𝐑 𝐱) NB))))
    (ivProgram : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓)))) (x : Ctx) (ys : List (Fin 𝐝))
    (hrun : exprDecoP.run x = ((Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2,
      Record.privP0I 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r))
    (hins : insP.run (x, ys) = inTurns (eraseDecorated (Record.privP0C 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r)) 𝐭𝐫
      (Record.privP0C 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r).length (Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2) :
    WordNodesFit 𝐓𝐋𝐔 𝐗 𝐖𝐒 (fun ρ J off => ∀ l s t, J = .table l s t → l = 𝐭𝐫 →
      ∃ i g fb, 𝐈𝐫 off = .ref i g fb ∧
        pw (eraseDecorated 𝐏𝐓) i (!fb) = typedWordAt 𝐓𝐋𝐔 (plusLo X 𝐑 𝐱) 𝐭𝐥 (portWordAt 𝐖𝐒 s)
          (leftLift (𝐓𝐋𝐔).σ ((portWordAt 𝐖𝐒 s).map (plusLo X 𝐑 𝐱)) ρ)) 1 (exprDecoP.run x).1 0 := by
  have h := inputs_htrI 𝐓𝐋𝐔 𝐗 𝐡𝐫 𝐭𝐥 (Record.privP0C 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r)
    (Record.privInLab 𝐂𝐚𝐭 𝐄𝐯 wl K starts varOf r) 𝐭𝐫 (Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2
    (plusWord_hmate X 𝐑 𝐱) (plusWord_hdual X 𝐑 𝐱) (fun k => (ivProgram.run (x, ys)).getD k 1)
    (kit_hnode X B V NT wl K starts varOf r hcov hold hinP hdec hflat)
  unfold plusTupIr
  rw [hins]
  simp only [hrun]
  exact h

/-- The decorated prefix of the walk of a record. -/
local notation "𝐏𝐝" => privDecoPrefix (Record.privPlusDeco 𝐂𝐚𝐭 wl K varOf r) (Record.privIsl 𝐂𝐚𝐭 𝐄𝐯 K r)
/-- The copies and the input nodes of the walk of a record. -/
local notation "𝐐𝐜" => Record.privLeafCopies 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r ++
  stripsFrom (Record.privStripBase 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r) (Record.privStripCores 𝐂𝐚𝐭 𝐄𝐯 K starts 𝐬𝐥 r) ++
  Record.privInNodes 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r

theorem rec_hP0 (wl : ℕ → Word) (K : RecordKit) (starts : ℕ → ℕ → ℕ → Bool) (varOf : ℕ → ℕ) (r : Record) (x : Ctx)
    (hrun : exprDecoP.run x = ((Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2,
      Record.privP0I 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r)) :
    (exprDecoP.run x).2 = 𝐏𝐝 ++ wordExtras (Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r)
      (Record.privExtraLab 𝐂𝐚𝐭 𝐄𝐯 K starts varOf r) (exprDecoP.run x).1 ++ 𝐐𝐜 := by
  rw [hrun]
  exact privP0I_split 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r

theorem rec_hturns (turnsProgram : Program (Ctx × List (Fin 𝐝)) (List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X 𝐑 𝐱) NB))))
    (wl : ℕ → Word) (K : RecordKit) (starts : ℕ → ℕ → ℕ → Bool) (varOf : ℕ → ℕ) (r : Record) (x : Ctx)
    (ys : List (Fin 𝐝))
    (hrun : exprDecoP.run x = ((Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2,
      Record.privP0I 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r))
    (hturnsR : turnsProgram.run (x, ys) = privTurns (Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r) (routeRail X) 𝐭𝐫 𝐬𝐥 𝐝𝐥
      (Record.privCopyBase 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r) 𝐏𝐝.length (Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2) :
    turnsProgram.run (x, ys) = privTurns (Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r) (routeRail X) 𝐭𝐫 𝐬𝐥 𝐝𝐥
      (Record.privCopyBase 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r) 𝐏𝐝.length (exprDecoP.run x).1 := by
  rw [hturnsR, hrun]
  rfl

theorem rec_hports (K : RecordKit) (starts : ℕ → ℕ → ℕ → Bool) (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K)
    (hwt : r.WellTyped K) (x : Ctx) {P0 : DecoProgram}
    (hrun : exprDecoP.run x = ((Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2, P0)) :
    (exprDecoP.run x).1.PortsBelow (Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r).length := by
  rw [hrun]
  exact Record.evalWith_portsBelow_kit X B V K starts r hwt hcov

theorem rec_hlp (wl : ℕ → Word) (K : RecordKit) (starts : ℕ → ℕ → ℕ → Bool) (varOf : ℕ → ℕ) (r : Record) (x : Ctx)
    (hY : ∀ e ∈ wordNodesFrom (Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2 0 0, ∀ l s t, e.2.2 = .table l s t →
      l ≠ (𝐂𝐚𝐭).transLabel → 𝐬𝐥 l = true → ∃ hh o q, Record.privStripSite 𝐂𝐚𝐭 𝐄𝐯 K starts 𝐬𝐥 r e.1 = some (hh, o, .cup q) ∧
        q.1 < (Record.plusDecoProgram 𝐂𝐚𝐭 wl K r).length ∧
        portWordAt (eraseDecorated (Record.plusDecoProgram 𝐂𝐚𝐭 wl K r)) q =
          stripWord (portWordAt (Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r) t))
    (hrun : exprDecoP.run x = ((Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2,
      Record.privP0I 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r)) :
    ∀ e ∈ wordNodesFrom (exprDecoP.run x).1 0 0, ∀ l s t, e.2.2 = .table l s t → l ≠ 𝐭𝐫 →
      IslNodes (Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r) 𝐬𝐥 𝐝𝐥 (Record.privCopyBase 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r)
        (exprDecoP.run x).2 e.1 l t := by
  rw [hrun]
  intro e he l s t hJ hl
  exact islNodes_privP0I 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r hY he hJ hl

/-- **The premise `hCap` of the walk at the evaluation expression of a record** (`kit_hCap`). -/
theorem rec_hCap (NT : NodeTables (plusRD X 𝐑 𝐱).signature) (wl : ℕ → Word) (K : RecordKit) (starts : ℕ → ℕ → ℕ → Bool)
    (varOf : ℕ → ℕ) (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K) (hwt : r.WellTyped K)
    (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hinP : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (hdec : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree), r.exprs[i]? = some (.detached t w) →
      evalDetached 𝐂𝐚𝐭 𝐄𝐯 K r.program t w = some sg → ∀ d ∈ sg.2.2.decs, d ∈ B.decs sg.1)
    (hflat : (𝐂𝐚𝐭).flat r.program = flatD wl r.program)
    (hY : ∀ e ∈ wordNodesFrom (Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2 0 0, ∀ l s t, e.2.2 = .table l s t →
      l ≠ (𝐂𝐚𝐭).transLabel → 𝐬𝐥 l = true → ∃ hh o q, Record.privStripSite 𝐂𝐚𝐭 𝐄𝐯 K starts 𝐬𝐥 r e.1 = some (hh, o, .cup q) ∧
        q.1 < (Record.plusDecoProgram 𝐂𝐚𝐭 wl K r).length ∧
        portWordAt (eraseDecorated (Record.plusDecoProgram 𝐂𝐚𝐭 wl K r)) q =
          stripWord (portWordAt (Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r) t))
    (slot0 : (a : Fin (plusRD X 𝐑 𝐱).letters) → Fin ((plusRD X 𝐑 𝐱).readerCount a))
    (vzP : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (kappaP : Program (Ctx × List (Fin 𝐝)) (List 𝐇) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (liftBits 𝐇)))
    (marksProgram : Program (Ctx × List (Fin 𝐝)) (List ((ℕ × ℕ) × ℕ)) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
    (turnsProgram insP : Program (Ctx × List (Fin 𝐝)) (List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X 𝐑 𝐱) NB))))
    (tvP ivProgram : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (leafFP : Program ℕ Bool NB BB) (hleafC : ∀ l, leafFP.run l = coreLeafL 𝐤 l) (vals₀ : ℕ → (plusRD X 𝐑 𝐱).Perms)
    (x : Ctx) (ys : List (Fin 𝐝))
    (hrun : exprDecoP.run x = ((Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2,
      Record.privP0I 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r))
    (hturnsR : turnsProgram.run (x, ys) = privTurns (Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r) (routeRail X) 𝐭𝐫 𝐬𝐥 𝐝𝐥
      (Record.privCopyBase 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r) 𝐏𝐝.length (Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2)
    {E₀ : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps₀ : List ℕ}
    (hE₀ : CExpr.expandVars 𝐗 (eraseDecorated (exprDecoP.run x).2) (exprDecoP.run x).1 = some (⟨[], [], E₀⟩, ps₀)) 
    (hins : insP.run (x, ys) = inTurns (eraseDecorated (Record.privP0C 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r)) 𝐭𝐫
      (Record.privP0C 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r).length (Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2) :
    NodesFit 𝐎𝐏 (CapShapeQ 𝐓𝐋𝐔 𝐖𝐒 (plusLo X 𝐑 𝐱) 𝐭𝐥 𝐏𝐓 𝐭𝐫 (routeRail X) 𝐎𝐫 𝐈𝐫) (exprDecoP.run x).1 ys 0 1 :=
  kit_hCap X B V cb exprDecoP slot0 vzP kappaP marksProgram turnsProgram insP tvP ivProgram leafFP hleafC vals₀ x ys 𝐏𝐝 (Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r) (Record.privExtraLab 𝐂𝐚𝐭 𝐄𝐯 K starts varOf r) 𝐐𝐜 (Record.privCopyBase 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r)
      (rec_hP0 X B V cb exprDecoP wl K starts varOf r x hrun) (rec_hturns X B V cb exprDecoP turnsProgram wl K starts varOf r x ys hrun hturnsR)
      (eraseDecorated_privPd 𝐂𝐚𝐭 𝐄𝐯 wl K varOf r hflat) (rec_hports X B V cb exprDecoP K starts r hcov hwt x hrun)
      (rec_hlp X B V cb exprDecoP wl K starts varOf r x hY hrun) hE₀
    (kit_htrI X B V cb exprDecoP NT wl K starts varOf r hcov hold hinP hdec hflat insP ivProgram x ys hrun hins)

/-- **The premise `hSR` of the walk at the evaluation expression of a record** (`kit_hSR` at `kit_hfit`). -/
theorem rec_hSR (NT : NodeTables (plusRD X 𝐑 𝐱).signature) (wl : ℕ → Word) (K : RecordKit) (starts : ℕ → ℕ → ℕ → Bool)
    (varOf : ℕ → ℕ) (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K) (hwt : r.WellTyped K)
    (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hinP : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (hdec : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree), r.exprs[i]? = some (.detached t w) →
      evalDetached 𝐂𝐚𝐭 𝐄𝐯 K r.program t w = some sg → ∀ d ∈ sg.2.2.decs, d ∈ B.decs sg.1)
    (hflat : (𝐂𝐚𝐭).flat r.program = flatD wl r.program)
    (hY : ∀ e ∈ wordNodesFrom (Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2 0 0, ∀ l s t, e.2.2 = .table l s t →
      l ≠ (𝐂𝐚𝐭).transLabel → 𝐬𝐥 l = true → ∃ hh o q, Record.privStripSite 𝐂𝐚𝐭 𝐄𝐯 K starts 𝐬𝐥 r e.1 = some (hh, o, .cup q) ∧
        q.1 < (Record.plusDecoProgram 𝐂𝐚𝐭 wl K r).length ∧
        portWordAt (eraseDecorated (Record.plusDecoProgram 𝐂𝐚𝐭 wl K r)) q =
          stripWord (portWordAt (Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r) t))
    (slot0 : (a : Fin (plusRD X 𝐑 𝐱).letters) → Fin ((plusRD X 𝐑 𝐱).readerCount a))
    (vzP : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (kappaP : Program (Ctx × List (Fin 𝐝)) (List 𝐇) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (liftBits 𝐇)))
    (marksProgram : Program (Ctx × List (Fin 𝐝)) (List ((ℕ × ℕ) × ℕ)) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
    (turnsProgram insP : Program (Ctx × List (Fin 𝐝)) (List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X 𝐑 𝐱) NB))))
    (tvP ivProgram : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (leafFP : Program ℕ Bool NB BB) (hleafC : ∀ l, leafFP.run l = coreLeafL 𝐤 l) (vals₀ : ℕ → (plusRD X 𝐑 𝐱).Perms)
    (x : Ctx) (ys : List (Fin 𝐝))
    (hrun : exprDecoP.run x = ((Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2,
      Record.privP0I 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r))
    (hturnsR : turnsProgram.run (x, ys) = privTurns (Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r) (routeRail X) 𝐭𝐫 𝐬𝐥 𝐝𝐥
      (Record.privCopyBase 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r) 𝐏𝐝.length (Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2)
    {E₀ : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps₀ : List ℕ}
    (hE₀ : CExpr.expandVars 𝐗 (eraseDecorated (exprDecoP.run x).2) (exprDecoP.run x).1 = some (⟨[], [], E₀⟩, ps₀)) (hslot0 : ∀ a, (slot0 a : ℕ) = 0) :
    NodesFit 𝐎𝐏 (fun t _ off _ => IsWordNode t → StripPairW 𝐖𝐒 𝐃𝐩.stripL t (DecoSel.den 𝐏𝐓 𝐃𝐓 (𝐎𝐫 off)) ∧
      StripRefAt 𝐖𝐒 𝐏𝐓 (fun y => routeUntyped X 𝐑 (𝐃𝐓.lo y)) 𝐃𝐩.stripL 𝐃𝐩.stripOf t (𝐎𝐫 off))
      (exprDecoP.run x).1 ys 0 (1 : 𝐇) :=
  kit_hSR X B V cb exprDecoP NT slot0 vzP kappaP marksProgram turnsProgram tvP leafFP vals₀ x ys
    (kit_hfit X B V cb exprDecoP NT slot0 vzP kappaP marksProgram turnsProgram insP tvP ivProgram leafFP hleafC vals₀ x ys hslot0
      𝐏𝐝 (Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r) (Record.privExtraLab 𝐂𝐚𝐭 𝐄𝐯 K starts varOf r) 𝐐𝐜 (Record.privCopyBase 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r)
      (rec_hP0 X B V cb exprDecoP wl K starts varOf r x hrun) (rec_hturns X B V cb exprDecoP turnsProgram wl K starts varOf r x ys hrun hturnsR)
      (eraseDecorated_privPd 𝐂𝐚𝐭 𝐄𝐯 wl K varOf r hflat) (rec_hports X B V cb exprDecoP K starts r hcov hwt x hrun)
      (rec_hlp X B V cb exprDecoP wl K starts varOf r x hY hrun) hE₀)

/-- **The premise `hlet` of the data of an entry at the evaluation expression of a record** (`kit_hlet`). -/
theorem rec_hlet (NT : NodeTables (plusRD X 𝐑 𝐱).signature) (wl : ℕ → Word) (K : RecordKit) (starts : ℕ → ℕ → ℕ → Bool)
    (varOf : ℕ → ℕ) (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K) (hwt : r.WellTyped K)
    (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hinP : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (hdec : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree), r.exprs[i]? = some (.detached t w) →
      evalDetached 𝐂𝐚𝐭 𝐄𝐯 K r.program t w = some sg → ∀ d ∈ sg.2.2.decs, d ∈ B.decs sg.1)
    (hflat : (𝐂𝐚𝐭).flat r.program = flatD wl r.program)
    (hY : ∀ e ∈ wordNodesFrom (Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2 0 0, ∀ l s t, e.2.2 = .table l s t →
      l ≠ (𝐂𝐚𝐭).transLabel → 𝐬𝐥 l = true → ∃ hh o q, Record.privStripSite 𝐂𝐚𝐭 𝐄𝐯 K starts 𝐬𝐥 r e.1 = some (hh, o, .cup q) ∧
        q.1 < (Record.plusDecoProgram 𝐂𝐚𝐭 wl K r).length ∧
        portWordAt (eraseDecorated (Record.plusDecoProgram 𝐂𝐚𝐭 wl K r)) q =
          stripWord (portWordAt (Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r) t))
    (slot0 : (a : Fin (plusRD X 𝐑 𝐱).letters) → Fin ((plusRD X 𝐑 𝐱).readerCount a))
    (vzP : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (kappaP : Program (Ctx × List (Fin 𝐝)) (List 𝐇) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (liftBits 𝐇)))
    (marksProgram : Program (Ctx × List (Fin 𝐝)) (List ((ℕ × ℕ) × ℕ)) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
    (turnsProgram insP : Program (Ctx × List (Fin 𝐝)) (List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X 𝐑 𝐱) NB))))
    (tvP ivProgram : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (leafFP : Program ℕ Bool NB BB) (hleafC : ∀ l, leafFP.run l = coreLeafL 𝐤 l) (vals₀ : ℕ → (plusRD X 𝐑 𝐱).Perms)
    (x : Ctx) (ys : List (Fin 𝐝))
    (hrun : exprDecoP.run x = ((Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2,
      Record.privP0I 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r))
    (hturnsR : turnsProgram.run (x, ys) = privTurns (Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r) (routeRail X) 𝐭𝐫 𝐬𝐥 𝐝𝐥
      (Record.privCopyBase 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r) 𝐏𝐝.length (Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2)
    {E₀ : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps₀ : List ℕ}
    (hE₀ : CExpr.expandVars 𝐗 (eraseDecorated (exprDecoP.run x).2) (exprDecoP.run x).1 = some (⟨[], [], E₀⟩, ps₀)) :
    WordNodesFit 𝐓𝐋𝐔 𝐗 𝐖𝐒 (fun _ J off =>
      NodeLetterFit 𝐗 𝐖𝐒 𝐰𝐩 (turnsProgram.run (x, ys)) (exprDecoP.run x).2 J off) 1 (exprDecoP.run x).1 0 :=
  kit_hlet X B V cb exprDecoP turnsProgram x ys 𝐏𝐝 (Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r) (Record.privExtraLab 𝐂𝐚𝐭 𝐄𝐯 K starts varOf r) 𝐐𝐜 (Record.privCopyBase 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r)
      (rec_hP0 X B V cb exprDecoP wl K starts varOf r x hrun) (rec_hturns X B V cb exprDecoP turnsProgram wl K starts varOf r x ys hrun hturnsR)
      (eraseDecorated_privPd 𝐂𝐚𝐭 𝐄𝐯 wl K varOf r hflat) (rec_hports X B V cb exprDecoP K starts r hcov hwt x hrun)
      (rec_hlp X B V cb exprDecoP wl K starts varOf r x hY hrun)

/-- **The premise `hone` of the data of an entry at the evaluation expression of a record** (`kit_hone`). -/
theorem rec_hone (NT : NodeTables (plusRD X 𝐑 𝐱).signature) (wl : ℕ → Word) (K : RecordKit) (starts : ℕ → ℕ → ℕ → Bool)
    (varOf : ℕ → ℕ) (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K) (hwt : r.WellTyped K)
    (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hinP : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (hdec : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree), r.exprs[i]? = some (.detached t w) →
      evalDetached 𝐂𝐚𝐭 𝐄𝐯 K r.program t w = some sg → ∀ d ∈ sg.2.2.decs, d ∈ B.decs sg.1)
    (hflat : (𝐂𝐚𝐭).flat r.program = flatD wl r.program)
    (hY : ∀ e ∈ wordNodesFrom (Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2 0 0, ∀ l s t, e.2.2 = .table l s t →
      l ≠ (𝐂𝐚𝐭).transLabel → 𝐬𝐥 l = true → ∃ hh o q, Record.privStripSite 𝐂𝐚𝐭 𝐄𝐯 K starts 𝐬𝐥 r e.1 = some (hh, o, .cup q) ∧
        q.1 < (Record.plusDecoProgram 𝐂𝐚𝐭 wl K r).length ∧
        portWordAt (eraseDecorated (Record.plusDecoProgram 𝐂𝐚𝐭 wl K r)) q =
          stripWord (portWordAt (Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r) t))
    (slot0 : (a : Fin (plusRD X 𝐑 𝐱).letters) → Fin ((plusRD X 𝐑 𝐱).readerCount a))
    (vzP : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (kappaP : Program (Ctx × List (Fin 𝐝)) (List 𝐇) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (liftBits 𝐇)))
    (marksProgram : Program (Ctx × List (Fin 𝐝)) (List ((ℕ × ℕ) × ℕ)) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
    (turnsProgram insP : Program (Ctx × List (Fin 𝐝)) (List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X 𝐑 𝐱) NB))))
    (tvP ivProgram : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (leafFP : Program ℕ Bool NB BB) (hleafC : ∀ l, leafFP.run l = coreLeafL 𝐤 l) (vals₀ : ℕ → (plusRD X 𝐑 𝐱).Perms)
    (x : Ctx) (ys : List (Fin 𝐝))
    (hrun : exprDecoP.run x = ((Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2,
      Record.privP0I 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r))
    (hturnsR : turnsProgram.run (x, ys) = privTurns (Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r) (routeRail X) 𝐭𝐫 𝐬𝐥 𝐝𝐥
      (Record.privCopyBase 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r) 𝐏𝐝.length (Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2)
    {E₀ : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps₀ : List ℕ}
    (hE₀ : CExpr.expandVars 𝐗 (eraseDecorated (exprDecoP.run x).2) (exprDecoP.run x).1 = some (⟨[], [], E₀⟩, ps₀)) :
    WordNodesFit 𝐓𝐋𝐔 𝐗 𝐖𝐒 (fun _ J off => ∀ l s t, J = .table l s t → 𝐬𝐥 l = false →
      RefsOneLetter (exprDecoP.run x).2 (((turnsProgram.run (x, ys)).lookup off).getD (.lit []))) 1 (exprDecoP.run x).1 0 :=
  kit_hone X B V cb exprDecoP turnsProgram x ys 𝐏𝐝 (Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r)
    (Record.privExtraLab 𝐂𝐚𝐭 𝐄𝐯 K starts varOf r) 𝐐𝐜 (Record.privCopyBase 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r)
    (rec_hP0 X B V cb exprDecoP wl K starts varOf r x hrun)
    (rec_hturns X B V cb exprDecoP turnsProgram wl K starts varOf r x ys hrun hturnsR)
    (rec_hlp X B V cb exprDecoP wl K starts varOf r x hY hrun)

/-- **The premise `hN` of the walk at the evaluation expression of a record, at a tuple of the domain**
(`kit_hN_privTurns`). -/
theorem rec_hN (NT : NodeTables (plusRD X 𝐑 𝐱).signature) (wl : ℕ → Word) (K : RecordKit) (starts : ℕ → ℕ → ℕ → Bool)
    (varOf : ℕ → ℕ) (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K) (hwt : r.WellTyped K)
    (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hinP : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (hdec : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree), r.exprs[i]? = some (.detached t w) →
      evalDetached 𝐂𝐚𝐭 𝐄𝐯 K r.program t w = some sg → ∀ d ∈ sg.2.2.decs, d ∈ B.decs sg.1)
    (hflat : (𝐂𝐚𝐭).flat r.program = flatD wl r.program)
    (hY : ∀ e ∈ wordNodesFrom (Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2 0 0, ∀ l s t, e.2.2 = .table l s t →
      l ≠ (𝐂𝐚𝐭).transLabel → 𝐬𝐥 l = true → ∃ hh o q, Record.privStripSite 𝐂𝐚𝐭 𝐄𝐯 K starts 𝐬𝐥 r e.1 = some (hh, o, .cup q) ∧
        q.1 < (Record.plusDecoProgram 𝐂𝐚𝐭 wl K r).length ∧
        portWordAt (eraseDecorated (Record.plusDecoProgram 𝐂𝐚𝐭 wl K r)) q =
          stripWord (portWordAt (Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r) t))
    (slot0 : (a : Fin (plusRD X 𝐑 𝐱).letters) → Fin ((plusRD X 𝐑 𝐱).readerCount a))
    (vzP : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (kappaP : Program (Ctx × List (Fin 𝐝)) (List 𝐇) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (liftBits 𝐇)))
    (marksProgram : Program (Ctx × List (Fin 𝐝)) (List ((ℕ × ℕ) × ℕ)) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
    (turnsProgram insP : Program (Ctx × List (Fin 𝐝)) (List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X 𝐑 𝐱) NB))))
    (tvP ivProgram : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (leafFP : Program ℕ Bool NB BB) (hleafC : ∀ l, leafFP.run l = coreLeafL 𝐤 l) (vals₀ : ℕ → (plusRD X 𝐑 𝐱).Perms)
    (x : Ctx) (ys : List (Fin 𝐝))
    (hrun : exprDecoP.run x = ((Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2,
      Record.privP0I 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r))
    (hturnsR : turnsProgram.run (x, ys) = privTurns (Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r) (routeRail X) 𝐭𝐫 𝐬𝐥 𝐝𝐥
      (Record.privCopyBase 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r) 𝐏𝐝.length (Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2)
    {E₀ : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps₀ : List ℕ}
    (hE₀ : CExpr.expandVars 𝐗 (eraseDecorated (exprDecoP.run x).2) (exprDecoP.run x).1 = some (⟨[], [], E₀⟩, ps₀)) 
    (hins : insP.run (x, ys) = inTurns (eraseDecorated (Record.privP0C 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r)) 𝐭𝐫
      (Record.privP0C 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r).length (Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2) (hslot0 : ∀ a, (slot0 a : ℕ) = 0) (z : Fin ps₀.length → Fin 𝐝) (hys : ys = List.ofFn z)
    (hd : (𝐝𝐨𝐦).run (x, ys) = true) :
    NodesFit 𝐎𝐏 (privQS 𝐃𝐩 𝐫𝐝 (plusAct X 𝐑 𝐱) 𝐏𝐓 𝐃𝐓 𝐡𝐝₀ 𝐖𝐒 𝐭𝐫 (readerCount_le_textLabelCount 𝐑𝐓)
      𝐜𝐨𝐝𝐞 (plusTwist X 𝐑 𝐱) (plusTD X 𝐑 𝐱).lo 𝐭𝐥 (plusReaders_le X 𝐑 𝐱) 𝐰𝐩 𝐎𝐫 𝐈𝐫) (exprDecoP.run x).1 ys 0 1 :=
  kit_hN_privTurns X B V cb exprDecoP letterP letter_run NT slot0 vzP kappaP marksProgram turnsProgram insP tvP ivProgram leafFP hleafC
    vals₀ x ys hslot0 𝐏𝐝 (Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r) (Record.privExtraLab 𝐂𝐚𝐭 𝐄𝐯 K starts varOf r) 𝐐𝐜 (Record.privCopyBase 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r)
      (rec_hP0 X B V cb exprDecoP wl K starts varOf r x hrun) (rec_hturns X B V cb exprDecoP turnsProgram wl K starts varOf r x ys hrun hturnsR)
      (eraseDecorated_privPd 𝐂𝐚𝐭 𝐄𝐯 wl K varOf r hflat) (rec_hports X B V cb exprDecoP K starts r hcov hwt x hrun)
      (rec_hlp X B V cb exprDecoP wl K starts varOf r x hY hrun) hE₀
    (kit_htrI X B V cb exprDecoP NT wl K starts varOf r hcov hold hinP hdec hflat insP ivProgram x ys hrun hins) z hys hd

/-- **The oracle table of the evaluation expression of a covered record, printed on the windows of the key bound of
the island data** (`privTurnsP_run` at the windows `kit_hcapWin` and `kit_hleafWin`): the oracle table of the
evaluation expression over the copies (the hypothesis `hturnsR` of the record-level premises). -/
theorem rec_turnsP (NT : NodeTables (plusRD X 𝐑 𝐱).signature) (wl : ℕ → Word) (K : RecordKit)
    (starts : ℕ → ℕ → ℕ → Bool) (varOf : ℕ → ℕ) (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K)
    (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hinP : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (hdec : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree), r.exprs[i]? = some (.detached t w) →
      evalDetached 𝐂𝐚𝐭 𝐄𝐯 K r.program t w = some sg → ∀ d ∈ sg.2.2.decs, d ∈ B.decs sg.1)
    (wsP : Program (Ctx × List (Fin 𝐝)) WordProgram (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding wordNodeBits))
    (BaseP : Program (Ctx × List (Fin 𝐝)) ℕ (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝))) NB)
    (railP : Program Letter Bool PB BB) (slLP dlLP : Program ℕ Bool NB BB)
    (cbP : Program (ℕ × (Ctx × List (Fin 𝐝))) ℕ (prodBitEncoding NB (prodBitEncoding cb
      (listBitEncoding (finBitEncoding 𝐝)))) NB)
    (tokP : Program (Ctx × List (Fin 𝐝)) (List CToken) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding ctokenBits)) (x : Ctx) (ys : List (Fin 𝐝))
    (hwsP : wsP.run (x, ys) = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r) (hbase : BaseP.run (x, ys) = 𝐏𝐝.length)
    (hrail : ∀ a, railP.run a = routeRail X a) (hsl : ∀ l, slLP.run l = 𝐬𝐥 l) (hdl : ∀ l, dlLP.run l = 𝐝𝐥 l)
    (hcb : ∀ off, cbP.run (off, (x, ys)) = Record.privCopyBase 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r off)
    (htok : tokP.run (x, ys) = (Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2.tokens) :
    (privTurnsP (R₀ := plusRD X 𝐑 𝐱) wsP BaseP railP 𝐭𝐫 slLP dlLP cbP 𝐃𝐩.K tokP).run (x, ys) =
      privTurns (Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r) (routeRail X) 𝐭𝐫 𝐬𝐥 𝐝𝐥
        (Record.privCopyBase 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r) 𝐏𝐝.length (Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2 := by
  have hr : railP.run = routeRail X := funext hrail
  have hs : slLP.run = 𝐬𝐥 := funext hsl
  have hd : dlLP.run = 𝐝𝐥 := funext hdl
  have hc : (fun off => cbP.run (off, (x, ys))) = Record.privCopyBase 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r :=
    funext hcb
  have hcap : ∀ e ∈ wordNodesFrom (Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2 0 0, ∀ q, e.2.2 = .cap q →
      ((wsP.run (x, ys)).word q.1).length ≤ 𝐃𝐩.K ∨
        railWord railP.run (portWordAt (wsP.run (x, ys)) q) = false := by
    intro e he q hq
    rw [hwsP, hr]
    exact kit_hcapWin X B V NT K r hcov hold hinP (Record.fwdOut 𝐂𝐚𝐭 K r) starts _ ⟨[], (List.append_nil _).symm⟩
      e he q hq
  have hleaf : ∀ e ∈ wordNodesFrom (Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2 0 0, ∀ l s t, e.2.2 = .table l s t →
      l ≠ 𝐭𝐫 → slLP.run l = false → dlLP.run l = true → ((wsP.run (x, ys)).word t.1).length ≤ 𝐃𝐩.K := by
    intro e he l s t hJ hl hs' hd'
    rw [hwsP]
    rw [hsl] at hs'
    rw [hdl] at hd'
    exact kit_hleafWin X B V NT K r hcov hold hinP hdec (Record.fwdOut 𝐂𝐚𝐭 K r) starts _ ⟨[], (List.append_nil _).symm⟩
      e he l s t hJ hl hs' hd'
  rw [privTurnsP_run (R₀ := plusRD X 𝐑 𝐱) wsP BaseP railP 𝐭𝐫 slLP dlLP cbP 𝐃𝐩.K tokP _ (x, ys) htok hcap hleaf,
    hwsP, hbase, hr, hs, hd, hc]
  rfl

/-- **The expression read off the input is the evaluation expression of the record** (the premise `hc`). -/
theorem rec_hc (K : RecordKit) (starts : ℕ → ℕ → ℕ → Bool) (r : Record) (x : Ctx) {P0 : DecoProgram}
    (hrun : exprDecoP.run x = ((Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2, P0)) :
    (exprDecoP.run x).1 = (Record.evalWithG 𝐂𝐚𝐭 𝐄𝐯 K ((𝐂𝐚𝐭).stdLegS r.program (Record.fwdOut 𝐂𝐚𝐭 K r) starts) r).2 := by
  rw [hrun]
  rfl

/-- **The word program of the decorated program of the input extends the evaluation program** (the premise
`hws`, `eraseDecorated_privP0I`). -/
theorem rec_hws (wl : ℕ → Word) (K : RecordKit) (starts : ℕ → ℕ → ℕ → Bool) (varOf : ℕ → ℕ) (r : Record)
    (hflat : (𝐂𝐚𝐭).flat r.program = flatD wl r.program) (x : Ctx)
    (hrun : exprDecoP.run x = ((Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2,
      Record.privP0I 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r)) :
    ∃ m, eraseDecorated (exprDecoP.run x).2 = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r ++ m := by
  rw [hrun]
  exact eraseDecorated_privP0I 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r hflat

/-- **The decorated program of the input keeps the expansion of the evaluation expression** (the premise `hexpP0`,
`expandVars_privP0I_kit`). -/
theorem rec_hexpP0 (wl : ℕ → Word) (K : RecordKit) (starts : ℕ → ℕ → ℕ → Bool) (varOf : ℕ → ℕ) (r : Record)
    (hflat : (𝐂𝐚𝐭).flat r.program = flatD wl r.program) (hwt : r.WellTyped K) (hcov : r.Covered 𝐂𝐚𝐭 K) (x : Ctx)
    (hrun : exprDecoP.run x = ((Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2,
      Record.privP0I 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r)) :
    CExpr.expandVars 𝐗 (eraseDecorated (exprDecoP.run x).2) (exprDecoP.run x).1 =
      CExpr.expandVars 𝐗 (Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r) (Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2 := by
  rw [hrun]
  exact expandVars_privP0I_kit X B V wl K starts varOf 𝐬𝐥 𝐝𝐥 r hflat hwt hcov 𝐗

/-- **The closed expansion of the expression read off the input** (the premise `hE₀`), from the closed expansion of
the evaluation expression over the evaluation program. -/
theorem rec_hE₀ (wl : ℕ → Word) (K : RecordKit) (starts : ℕ → ℕ → ℕ → Bool) (varOf : ℕ → ℕ) (r : Record)
    (hflat : (𝐂𝐚𝐭).flat r.program = flatD wl r.program) (hwt : r.WellTyped K) (hcov : r.Covered 𝐂𝐚𝐭 K) (x : Ctx)
    (hrun : exprDecoP.run x = ((Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2,
      Record.privP0I 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r))
    {E : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars 𝐗 (Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r) (Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2 =
      some (⟨[], [], E⟩, ps)) :
    CExpr.expandVars 𝐗 (eraseDecorated (exprDecoP.run x).2) (exprDecoP.run x).1 = some (⟨[], [], E⟩, ps) :=
  (rec_hexpP0 X B V cb exprDecoP wl K starts varOf r hflat hwt hcov x hrun).trans hE

/-- **The premise `hN` at the evaluation expression of a record whose run outcomes are reached**: `rec_hN` at the
strip words of the island cores (`kit_privStripWords`). -/
theorem rec_hN_outcomes (NT : NodeTables (plusRD X 𝐑 𝐱).signature) (wl : ℕ → Word) (K : RecordKit) (starts : ℕ → ℕ → ℕ → Bool)
    (varOf : ℕ → ℕ) (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K) (hwt : r.WellTyped K)
    (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hinP : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (hdec : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree), r.exprs[i]? = some (.detached t w) →
      evalDetached 𝐂𝐚𝐭 𝐄𝐯 K r.program t w = some sg → ∀ d ∈ sg.2.2.decs, d ∈ B.decs sg.1)
    (hflat : (𝐂𝐚𝐭).flat r.program = flatD wl r.program)
    (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false) (hb : Backward r.program)
    (hst : starts = Record.runStarts 𝐂𝐚𝐭 K r)
    (hsome : ∀ i, Record.specNode r i = true →
      ((𝐂𝐚𝐭.nodePlus r.program (𝐂𝐚𝐭.stdLegS r.program (Record.fwdOut 𝐂𝐚𝐭 K r) starts) K (r.exprLegs K)
          (fun _ => none) i (r.exprs.getD i (.cup 0))).isSome ↔
        (evalNode 𝐂𝐚𝐭 𝐄𝐯 K (𝐂𝐚𝐭.stdLegS r.program (Record.fwdOut 𝐂𝐚𝐭 K r) starts) r (r.exprLegs K) (fun _ => none) i
          (r.exprs.getD i (.cup 0))).isSome))
    (hsP : ((evalFrom 𝐂𝐚𝐭 𝐄𝐯 K (𝐂𝐚𝐭.stdLegS r.program (Record.fwdOut 𝐂𝐚𝐭 K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hsQ : ((𝐂𝐚𝐭.plusFrom r.program (𝐂𝐚𝐭.stdLegS r.program (Record.fwdOut 𝐂𝐚𝐭 K r) (Record.runStarts 𝐂𝐚𝐭 K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hbelow : (r.below (r.exprs.length + 1) r.rootNode).Nodup)
    (slot0 : (a : Fin (plusRD X 𝐑 𝐱).letters) → Fin ((plusRD X 𝐑 𝐱).readerCount a))
    (vzP : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (kappaP : Program (Ctx × List (Fin 𝐝)) (List 𝐇) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (liftBits 𝐇)))
    (marksProgram : Program (Ctx × List (Fin 𝐝)) (List ((ℕ × ℕ) × ℕ)) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
    (turnsProgram insP : Program (Ctx × List (Fin 𝐝)) (List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X 𝐑 𝐱) NB))))
    (tvP ivProgram : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (leafFP : Program ℕ Bool NB BB) (hleafC : ∀ l, leafFP.run l = coreLeafL 𝐤 l) (vals₀ : ℕ → (plusRD X 𝐑 𝐱).Perms)
    (x : Ctx) (ys : List (Fin 𝐝))
    (hrun : exprDecoP.run x = ((Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2,
      Record.privP0I 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r))
    (hturnsR : turnsProgram.run (x, ys) = privTurns (Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r) (routeRail X) 𝐭𝐫 𝐬𝐥 𝐝𝐥
      (Record.privCopyBase 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r) 𝐏𝐝.length (Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2)
    {E₀ : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps₀ : List ℕ}
    (hE₀ : CExpr.expandVars 𝐗 (eraseDecorated (exprDecoP.run x).2) (exprDecoP.run x).1 = some (⟨[], [], E₀⟩, ps₀)) 
    (hins : insP.run (x, ys) = inTurns (eraseDecorated (Record.privP0C 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r)) 𝐭𝐫
      (Record.privP0C 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r).length (Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2) (hslot0 : ∀ a, (slot0 a : ℕ) = 0) (z : Fin ps₀.length → Fin 𝐝) (hys : ys = List.ofFn z)
    (hd : (𝐝𝐨𝐦).run (x, ys) = true) :
    NodesFit 𝐎𝐏 (privQS 𝐃𝐩 𝐫𝐝 (plusAct X 𝐑 𝐱) 𝐏𝐓 𝐃𝐓 𝐡𝐝₀ 𝐖𝐒 𝐭𝐫 (readerCount_le_textLabelCount 𝐑𝐓)
      𝐜𝐨𝐝𝐞 (plusTwist X 𝐑 𝐱) (plusTD X 𝐑 𝐱).lo 𝐭𝐥 (plusReaders_le X 𝐑 𝐱) 𝐰𝐩 𝐎𝐫 𝐈𝐫) (exprDecoP.run x).1 ys 0 1 := by
  have hY := kit_privStripWords X B V wl K hK r hb hcov hflat starts hst hsome hsP hsQ hbelow
  apply rec_hN (hY := hY)
  all_goals assumption

/-- **The premise `hCap` at the evaluation expression of a record whose run outcomes are reached**: `rec_hCap` at the
strip words of the island cores (`kit_privStripWords`). -/
theorem rec_hCap_outcomes (NT : NodeTables (plusRD X 𝐑 𝐱).signature) (wl : ℕ → Word) (K : RecordKit) (starts : ℕ → ℕ → ℕ → Bool)
    (varOf : ℕ → ℕ) (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K) (hwt : r.WellTyped K)
    (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hinP : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (hdec : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree), r.exprs[i]? = some (.detached t w) →
      evalDetached 𝐂𝐚𝐭 𝐄𝐯 K r.program t w = some sg → ∀ d ∈ sg.2.2.decs, d ∈ B.decs sg.1)
    (hflat : (𝐂𝐚𝐭).flat r.program = flatD wl r.program)
    (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false) (hb : Backward r.program)
    (hst : starts = Record.runStarts 𝐂𝐚𝐭 K r)
    (hsome : ∀ i, Record.specNode r i = true →
      ((𝐂𝐚𝐭.nodePlus r.program (𝐂𝐚𝐭.stdLegS r.program (Record.fwdOut 𝐂𝐚𝐭 K r) starts) K (r.exprLegs K)
          (fun _ => none) i (r.exprs.getD i (.cup 0))).isSome ↔
        (evalNode 𝐂𝐚𝐭 𝐄𝐯 K (𝐂𝐚𝐭.stdLegS r.program (Record.fwdOut 𝐂𝐚𝐭 K r) starts) r (r.exprLegs K) (fun _ => none) i
          (r.exprs.getD i (.cup 0))).isSome))
    (hsP : ((evalFrom 𝐂𝐚𝐭 𝐄𝐯 K (𝐂𝐚𝐭.stdLegS r.program (Record.fwdOut 𝐂𝐚𝐭 K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hsQ : ((𝐂𝐚𝐭.plusFrom r.program (𝐂𝐚𝐭.stdLegS r.program (Record.fwdOut 𝐂𝐚𝐭 K r) (Record.runStarts 𝐂𝐚𝐭 K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hbelow : (r.below (r.exprs.length + 1) r.rootNode).Nodup)
    (slot0 : (a : Fin (plusRD X 𝐑 𝐱).letters) → Fin ((plusRD X 𝐑 𝐱).readerCount a))
    (vzP : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (kappaP : Program (Ctx × List (Fin 𝐝)) (List 𝐇) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (liftBits 𝐇)))
    (marksProgram : Program (Ctx × List (Fin 𝐝)) (List ((ℕ × ℕ) × ℕ)) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
    (turnsProgram insP : Program (Ctx × List (Fin 𝐝)) (List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X 𝐑 𝐱) NB))))
    (tvP ivProgram : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (leafFP : Program ℕ Bool NB BB) (hleafC : ∀ l, leafFP.run l = coreLeafL 𝐤 l) (vals₀ : ℕ → (plusRD X 𝐑 𝐱).Perms)
    (x : Ctx) (ys : List (Fin 𝐝))
    (hrun : exprDecoP.run x = ((Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2,
      Record.privP0I 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r))
    (hturnsR : turnsProgram.run (x, ys) = privTurns (Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r) (routeRail X) 𝐭𝐫 𝐬𝐥 𝐝𝐥
      (Record.privCopyBase 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r) 𝐏𝐝.length (Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2)
    {E₀ : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps₀ : List ℕ}
    (hE₀ : CExpr.expandVars 𝐗 (eraseDecorated (exprDecoP.run x).2) (exprDecoP.run x).1 = some (⟨[], [], E₀⟩, ps₀)) 
    (hins : insP.run (x, ys) = inTurns (eraseDecorated (Record.privP0C 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r)) 𝐭𝐫
      (Record.privP0C 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r).length (Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2) :
    NodesFit 𝐎𝐏 (CapShapeQ 𝐓𝐋𝐔 𝐖𝐒 (plusLo X 𝐑 𝐱) 𝐭𝐥 𝐏𝐓 𝐭𝐫 (routeRail X) 𝐎𝐫 𝐈𝐫) (exprDecoP.run x).1 ys 0 1 := by
  have hY := kit_privStripWords X B V wl K hK r hb hcov hflat starts hst hsome hsP hsQ hbelow
  apply rec_hCap (hY := hY)
  all_goals assumption

/-- **The premise `hSR` at the evaluation expression of a record whose run outcomes are reached**: `rec_hSR` at the
strip words of the island cores (`kit_privStripWords`). -/
theorem rec_hSR_outcomes (NT : NodeTables (plusRD X 𝐑 𝐱).signature) (wl : ℕ → Word) (K : RecordKit) (starts : ℕ → ℕ → ℕ → Bool)
    (varOf : ℕ → ℕ) (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K) (hwt : r.WellTyped K)
    (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hinP : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (hdec : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree), r.exprs[i]? = some (.detached t w) →
      evalDetached 𝐂𝐚𝐭 𝐄𝐯 K r.program t w = some sg → ∀ d ∈ sg.2.2.decs, d ∈ B.decs sg.1)
    (hflat : (𝐂𝐚𝐭).flat r.program = flatD wl r.program)
    (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false) (hb : Backward r.program)
    (hst : starts = Record.runStarts 𝐂𝐚𝐭 K r)
    (hsome : ∀ i, Record.specNode r i = true →
      ((𝐂𝐚𝐭.nodePlus r.program (𝐂𝐚𝐭.stdLegS r.program (Record.fwdOut 𝐂𝐚𝐭 K r) starts) K (r.exprLegs K)
          (fun _ => none) i (r.exprs.getD i (.cup 0))).isSome ↔
        (evalNode 𝐂𝐚𝐭 𝐄𝐯 K (𝐂𝐚𝐭.stdLegS r.program (Record.fwdOut 𝐂𝐚𝐭 K r) starts) r (r.exprLegs K) (fun _ => none) i
          (r.exprs.getD i (.cup 0))).isSome))
    (hsP : ((evalFrom 𝐂𝐚𝐭 𝐄𝐯 K (𝐂𝐚𝐭.stdLegS r.program (Record.fwdOut 𝐂𝐚𝐭 K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hsQ : ((𝐂𝐚𝐭.plusFrom r.program (𝐂𝐚𝐭.stdLegS r.program (Record.fwdOut 𝐂𝐚𝐭 K r) (Record.runStarts 𝐂𝐚𝐭 K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hbelow : (r.below (r.exprs.length + 1) r.rootNode).Nodup)
    (slot0 : (a : Fin (plusRD X 𝐑 𝐱).letters) → Fin ((plusRD X 𝐑 𝐱).readerCount a))
    (vzP : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (kappaP : Program (Ctx × List (Fin 𝐝)) (List 𝐇) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (liftBits 𝐇)))
    (marksProgram : Program (Ctx × List (Fin 𝐝)) (List ((ℕ × ℕ) × ℕ)) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
    (turnsProgram insP : Program (Ctx × List (Fin 𝐝)) (List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X 𝐑 𝐱) NB))))
    (tvP ivProgram : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (leafFP : Program ℕ Bool NB BB) (hleafC : ∀ l, leafFP.run l = coreLeafL 𝐤 l) (vals₀ : ℕ → (plusRD X 𝐑 𝐱).Perms)
    (x : Ctx) (ys : List (Fin 𝐝))
    (hrun : exprDecoP.run x = ((Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2,
      Record.privP0I 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r))
    (hturnsR : turnsProgram.run (x, ys) = privTurns (Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r) (routeRail X) 𝐭𝐫 𝐬𝐥 𝐝𝐥
      (Record.privCopyBase 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r) 𝐏𝐝.length (Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2)
    {E₀ : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps₀ : List ℕ}
    (hE₀ : CExpr.expandVars 𝐗 (eraseDecorated (exprDecoP.run x).2) (exprDecoP.run x).1 = some (⟨[], [], E₀⟩, ps₀)) (hslot0 : ∀ a, (slot0 a : ℕ) = 0) :
    NodesFit 𝐎𝐏 (fun t _ off _ => IsWordNode t → StripPairW 𝐖𝐒 𝐃𝐩.stripL t (DecoSel.den 𝐏𝐓 𝐃𝐓 (𝐎𝐫 off)) ∧
      StripRefAt 𝐖𝐒 𝐏𝐓 (fun y => routeUntyped X 𝐑 (𝐃𝐓.lo y)) 𝐃𝐩.stripL 𝐃𝐩.stripOf t (𝐎𝐫 off))
      (exprDecoP.run x).1 ys 0 (1 : 𝐇) := by
  have hY := kit_privStripWords X B V wl K hK r hb hcov hflat starts hst hsome hsP hsQ hbelow
  apply rec_hSR (hY := hY)
  all_goals assumption

/-- **The premise `hlet` at the evaluation expression of a record whose run outcomes are reached**: `rec_hlet` at the
strip words of the island cores (`kit_privStripWords`). -/
theorem rec_hlet_outcomes (NT : NodeTables (plusRD X 𝐑 𝐱).signature) (wl : ℕ → Word) (K : RecordKit) (starts : ℕ → ℕ → ℕ → Bool)
    (varOf : ℕ → ℕ) (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K) (hwt : r.WellTyped K)
    (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hinP : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (hdec : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree), r.exprs[i]? = some (.detached t w) →
      evalDetached 𝐂𝐚𝐭 𝐄𝐯 K r.program t w = some sg → ∀ d ∈ sg.2.2.decs, d ∈ B.decs sg.1)
    (hflat : (𝐂𝐚𝐭).flat r.program = flatD wl r.program)
    (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false) (hb : Backward r.program)
    (hst : starts = Record.runStarts 𝐂𝐚𝐭 K r)
    (hsome : ∀ i, Record.specNode r i = true →
      ((𝐂𝐚𝐭.nodePlus r.program (𝐂𝐚𝐭.stdLegS r.program (Record.fwdOut 𝐂𝐚𝐭 K r) starts) K (r.exprLegs K)
          (fun _ => none) i (r.exprs.getD i (.cup 0))).isSome ↔
        (evalNode 𝐂𝐚𝐭 𝐄𝐯 K (𝐂𝐚𝐭.stdLegS r.program (Record.fwdOut 𝐂𝐚𝐭 K r) starts) r (r.exprLegs K) (fun _ => none) i
          (r.exprs.getD i (.cup 0))).isSome))
    (hsP : ((evalFrom 𝐂𝐚𝐭 𝐄𝐯 K (𝐂𝐚𝐭.stdLegS r.program (Record.fwdOut 𝐂𝐚𝐭 K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hsQ : ((𝐂𝐚𝐭.plusFrom r.program (𝐂𝐚𝐭.stdLegS r.program (Record.fwdOut 𝐂𝐚𝐭 K r) (Record.runStarts 𝐂𝐚𝐭 K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hbelow : (r.below (r.exprs.length + 1) r.rootNode).Nodup)
    (slot0 : (a : Fin (plusRD X 𝐑 𝐱).letters) → Fin ((plusRD X 𝐑 𝐱).readerCount a))
    (vzP : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (kappaP : Program (Ctx × List (Fin 𝐝)) (List 𝐇) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (liftBits 𝐇)))
    (marksProgram : Program (Ctx × List (Fin 𝐝)) (List ((ℕ × ℕ) × ℕ)) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
    (turnsProgram insP : Program (Ctx × List (Fin 𝐝)) (List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X 𝐑 𝐱) NB))))
    (tvP ivProgram : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (leafFP : Program ℕ Bool NB BB) (hleafC : ∀ l, leafFP.run l = coreLeafL 𝐤 l) (vals₀ : ℕ → (plusRD X 𝐑 𝐱).Perms)
    (x : Ctx) (ys : List (Fin 𝐝))
    (hrun : exprDecoP.run x = ((Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2,
      Record.privP0I 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r))
    (hturnsR : turnsProgram.run (x, ys) = privTurns (Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r) (routeRail X) 𝐭𝐫 𝐬𝐥 𝐝𝐥
      (Record.privCopyBase 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r) 𝐏𝐝.length (Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2)
    {E₀ : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps₀ : List ℕ}
    (hE₀ : CExpr.expandVars 𝐗 (eraseDecorated (exprDecoP.run x).2) (exprDecoP.run x).1 = some (⟨[], [], E₀⟩, ps₀)) :
    WordNodesFit 𝐓𝐋𝐔 𝐗 𝐖𝐒 (fun _ J off =>
      NodeLetterFit 𝐗 𝐖𝐒 𝐰𝐩 (turnsProgram.run (x, ys)) (exprDecoP.run x).2 J off) 1 (exprDecoP.run x).1 0 := by
  have hY := kit_privStripWords X B V wl K hK r hb hcov hflat starts hst hsome hsP hsQ hbelow
  apply rec_hlet (hY := hY)
  all_goals assumption

/-- **The premise `hone` at the evaluation expression of a record whose run outcomes are reached**: `rec_hone` at the
strip words of the island cores (`kit_privStripWords`). -/
theorem rec_hone_outcomes (NT : NodeTables (plusRD X 𝐑 𝐱).signature) (wl : ℕ → Word) (K : RecordKit) (starts : ℕ → ℕ → ℕ → Bool)
    (varOf : ℕ → ℕ) (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K) (hwt : r.WellTyped K)
    (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hinP : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (hdec : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree), r.exprs[i]? = some (.detached t w) →
      evalDetached 𝐂𝐚𝐭 𝐄𝐯 K r.program t w = some sg → ∀ d ∈ sg.2.2.decs, d ∈ B.decs sg.1)
    (hflat : (𝐂𝐚𝐭).flat r.program = flatD wl r.program)
    (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false) (hb : Backward r.program)
    (hst : starts = Record.runStarts 𝐂𝐚𝐭 K r)
    (hsome : ∀ i, Record.specNode r i = true →
      ((𝐂𝐚𝐭.nodePlus r.program (𝐂𝐚𝐭.stdLegS r.program (Record.fwdOut 𝐂𝐚𝐭 K r) starts) K (r.exprLegs K)
          (fun _ => none) i (r.exprs.getD i (.cup 0))).isSome ↔
        (evalNode 𝐂𝐚𝐭 𝐄𝐯 K (𝐂𝐚𝐭.stdLegS r.program (Record.fwdOut 𝐂𝐚𝐭 K r) starts) r (r.exprLegs K) (fun _ => none) i
          (r.exprs.getD i (.cup 0))).isSome))
    (hsP : ((evalFrom 𝐂𝐚𝐭 𝐄𝐯 K (𝐂𝐚𝐭.stdLegS r.program (Record.fwdOut 𝐂𝐚𝐭 K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hsQ : ((𝐂𝐚𝐭.plusFrom r.program (𝐂𝐚𝐭.stdLegS r.program (Record.fwdOut 𝐂𝐚𝐭 K r) (Record.runStarts 𝐂𝐚𝐭 K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hbelow : (r.below (r.exprs.length + 1) r.rootNode).Nodup)
    (slot0 : (a : Fin (plusRD X 𝐑 𝐱).letters) → Fin ((plusRD X 𝐑 𝐱).readerCount a))
    (vzP : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (kappaP : Program (Ctx × List (Fin 𝐝)) (List 𝐇) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (liftBits 𝐇)))
    (marksProgram : Program (Ctx × List (Fin 𝐝)) (List ((ℕ × ℕ) × ℕ)) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
    (turnsProgram insP : Program (Ctx × List (Fin 𝐝)) (List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X 𝐑 𝐱) NB))))
    (tvP ivProgram : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (leafFP : Program ℕ Bool NB BB) (hleafC : ∀ l, leafFP.run l = coreLeafL 𝐤 l) (vals₀ : ℕ → (plusRD X 𝐑 𝐱).Perms)
    (x : Ctx) (ys : List (Fin 𝐝))
    (hrun : exprDecoP.run x = ((Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2,
      Record.privP0I 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r))
    (hturnsR : turnsProgram.run (x, ys) = privTurns (Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r) (routeRail X) 𝐭𝐫 𝐬𝐥 𝐝𝐥
      (Record.privCopyBase 𝐂𝐚𝐭 𝐄𝐯 wl K starts 𝐬𝐥 𝐝𝐥 varOf r) 𝐏𝐝.length (Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K starts r).2)
    {E₀ : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps₀ : List ℕ}
    (hE₀ : CExpr.expandVars 𝐗 (eraseDecorated (exprDecoP.run x).2) (exprDecoP.run x).1 = some (⟨[], [], E₀⟩, ps₀)) :
    WordNodesFit 𝐓𝐋𝐔 𝐗 𝐖𝐒 (fun _ J off => ∀ l s t, J = .table l s t → 𝐬𝐥 l = false →
      RefsOneLetter (exprDecoP.run x).2 (((turnsProgram.run (x, ys)).lookup off).getD (.lit []))) 1 (exprDecoP.run x).1 0 := by
  have hY := kit_privStripWords X B V wl K hK r hb hcov hflat starts hst hsome hsP hsQ hbelow
  apply rec_hone (hY := hY)
  all_goals assumption

end Open

end SymPlGH.Paper.Section14Record
