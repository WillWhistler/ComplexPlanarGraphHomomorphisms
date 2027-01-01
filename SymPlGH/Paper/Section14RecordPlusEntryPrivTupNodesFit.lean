module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivTupRec
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootFit
public import SymPlGH.Paper.Section14RecordTableLedgerEntriesDom

/-!
# The conditions at every node of the walk of an entry of `D⁺` at a tuple of the domain (Lemma 14.37)

At the evaluation expression of a covered record, the walk of an entry of `D⁺` meets its conditions at every node
from the root:

* every transport table reads line letters (`kit_hTL`, from the shape of the evaluation expression,
  `kit_privEvalShapeAt`, read at every node by `nodesFit_of_cOccurs`);
* at every word node the oracle value is a strip pair read by reference at the strips (`kit_hSR`, from the fit of the
  oracle, `nodesFit_oracleFits`);
* at a tuple of the domain, `privQS` holds at every node (`kit_hN`): a labelling consistent at the lift `1` agrees
  with the tuple and the turns of the oracle (`privRoot_hdef_kinds`, the domain read by `plusDomP_run`), and
  `privQS_nodesFit` gives the condition at every node.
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

section Generic

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {d : ℕ} (outP : CExpr S → H)

/-- **A condition of the nodes holding at every subterm holds at every node**, read at every part of the tuple, offset
and right lift. -/
theorem nodesFit_of_cOccurs (Q : CExpr S → Prop) :
    ∀ (c : CExpr S), (∀ g, COccurs g c → Q g) → ∀ (y : List (Fin d)) (off : ℕ) (ρ : H),
      NodesFit outP (fun t _ _ _ => Q t) c y off ρ
  | .comp f g, h, _, _, _ => ⟨h _ .refl, nodesFit_of_cOccurs Q f (fun g' hg => h g' (.compL hg)) _ _ _,
      nodesFit_of_cOccurs Q g (fun g' hg => h g' (.compR hg)) _ _ _⟩
  | .tensor f g, h, _, _, _ => ⟨h _ .refl, nodesFit_of_cOccurs Q f (fun g' hg => h g' (.tens_l hg)) _ _ _,
      nodesFit_of_cOccurs Q g (fun g' hg => h g' (.tens_r hg)) _ _ _⟩
  | .occ _, h, _, _, _ => h _ .refl
  | .read _, h, _, _, _ => h _ .refl
  | .select _, h, _, _, _ => h _ .refl
  | .table _ _ _, h, _, _, _ => h _ .refl
  | .identity _, h, _, _, _ => h _ .refl
  | .cup _, h, _, _, _ => h _ .refl
  | .cap _, h, _, _, _ => h _ .refl

end Generic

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
/-- The catalogue of the kit. -/
local notation "𝐂𝐚𝐭" => plusCatalogue X B V
/-- The evaluation data of the kit. -/
local notation "𝐄𝐯" => kitEvalData X B V
/-- The evaluation expression of the record. -/
local notation "𝐜𝐄" => (Record.evalWithG 𝐂𝐚𝐭 𝐄𝐯 K ((𝐂𝐚𝐭).stdLegS r.program sel starts) r).2
/-- The shape of the evaluation expression of the record over the word program of the input. -/
local notation "𝐒𝐇" => kit_privEvalShapeAt X B V K NT r hcov hold hinP hdec sel starts
  (eraseDecorated (exprDecoP.run x).2) hws
/-- The condition of the oracle at the word nodes: strip pairs read by reference at the strips. -/
local notation "𝐐𝐰" => fun (g : CExpr (plusRD X 𝐑 𝐱).signature) (σ : DecoSel 𝐑𝐓 𝐑𝐓.Perms) =>
  StripPairW 𝐖𝐒 𝐃𝐩.stripL g (DecoSel.den 𝐏𝐓 𝐃𝐓 σ) ∧
    StripRefAt 𝐖𝐒 𝐏𝐓 (fun y => routeUntyped X 𝐑 (𝐃𝐓.lo y)) 𝐃𝐩.stripL 𝐃𝐩.stripOf g σ

/-- **Every transport table of the evaluation expression of a covered record reads line letters, at every node**
(the premise `hTL` of `privTDWalkC_root`): the transport tables of the expression
are read from ports of old letters and bank currents (`kit_privEvalShapeAt`), read at every node by
`nodesFit_of_cOccurs`. -/
theorem kit_hTL (K : RecordKit) (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K)
    (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hinP : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (hdec : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree), r.exprs[i]? = some (.detached t w) →
      evalDetached 𝐂𝐚𝐭 𝐄𝐯 K r.program t w = some sg → ∀ d ∈ sg.2.2.decs, d ∈ B.decs sg.1)
    (sel starts : ℕ → ℕ → ℕ → Bool) (x : Ctx) (ys : List (Fin 𝐝))
    (hc : (exprDecoP.run x).1 = 𝐜𝐄)
    (hws : ∃ m, eraseDecorated (exprDecoP.run x).2 = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r ++ m) :
    NodesFit 𝐎𝐏 (fun t _ _ _ => privTransLine 𝐡𝐝₀ 𝐖𝐒 (plusTrLabel X 𝐑) 𝐃𝐩 t) (exprDecoP.run x).1 ys 0 (1 : 𝐇) := by
  refine nodesFit_of_cOccurs 𝐎𝐏 (fun t => privTransLine 𝐡𝐝₀ 𝐖𝐒 (plusTrLabel X 𝐑) 𝐃𝐩 t) _ ?_ ys 0 1
  intro g hg l a b hgt hl
  rw [hc] at hg
  exact (𝐒𝐇).2.2.2.2 g hg l a b hgt hl l a b hgt hl

/-- **At every word node the oracle value of the tuple is a strip pair read by reference at the strips, at every
node** (the premise `hSR` of `privTDWalkC_root`), from the fit of the oracle under these conditions
(`nodesFit_oracleFits`). -/
theorem kit_hSR (slot0 : (a : Fin (plusRD X 𝐑 𝐱).letters) → Fin ((plusRD X 𝐑 𝐱).readerCount a))
    (vzP : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (kappaP : Program (Ctx × List (Fin 𝐝)) (List 𝐇) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (liftBits 𝐇)))
    (marksProgram : Program (Ctx × List (Fin 𝐝)) (List ((ℕ × ℕ) × ℕ)) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
    (turnsProgram : Program (Ctx × List (Fin 𝐝)) (List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X 𝐑 𝐱) NB))))
    (tvP : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (leafFP : Program ℕ Bool NB BB) (vals₀ : ℕ → (plusRD X 𝐑 𝐱).Perms) (x : Ctx) (ys : List (Fin 𝐝))
    (hfit : OracleFits 𝐰𝐩 (decoAlg 𝐏𝐓 𝐃𝐓) 𝐎𝐫 𝐐𝐰 (exprDecoP.run x).1 0) :
    NodesFit 𝐎𝐏 (fun t _ off _ => IsWordNode t → StripPairW 𝐖𝐒 𝐃𝐩.stripL t (DecoSel.den 𝐏𝐓 𝐃𝐓 (𝐎𝐫 off)) ∧
      StripRefAt 𝐖𝐒 𝐏𝐓 (fun y => routeUntyped X 𝐑 (𝐃𝐓.lo y)) 𝐃𝐩.stripL 𝐃𝐩.stripOf t (𝐎𝐫 off))
      (exprDecoP.run x).1 ys 0 (1 : 𝐇) :=
  nodesFit_oracleFits 𝐎𝐏 (exprDecoP.run x).1 ys 0 1 hfit

/-- **`privQS` holds at every node at a tuple of the domain** (the premise `hN` of
`privTDWalkC_root`): the domain of the entry read by `plusDomP_run` and the kinds of the oracle table fitting give a
labelling consistent at the lift `1` agreeing with the tuple and with the turns of the oracle (`privRoot_hdef_kinds`),
and with the fit of the oracle, its typed values at the word nodes and the strip oracle values, `privQS_nodesFit`. -/
theorem kit_hN (NT : NodeTables (plusRD X 𝐑 𝐱).signature)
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
    (leafFP : Program ℕ Bool NB BB) (vals₀ : ℕ → (plusRD X 𝐑 𝐱).Perms) (x : Ctx)
    {E₀ : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps₀ : List ℕ}
    (hE₀ : CExpr.expandVars 𝐗 (eraseDecorated (exprDecoP.run x).2) (exprDecoP.run x).1 = some (⟨[], [], E₀⟩, ps₀))
    (z : Fin ps₀.length → Fin 𝐝) (ys : List (Fin 𝐝)) (hys : ys = List.ofFn z)
    (hd : (𝐝𝐨𝐦).run (x, ys) = true)
    (hkind : KindsFitC 𝐓𝐋𝐔 𝐗 𝐖𝐒 𝐰𝐩 𝐭𝐥 (plusTD X 𝐑 𝐱).lo 𝐡𝐫 (turnsProgram.run (x, ys)) (exprDecoP.run x).2 1
      (exprDecoP.run x).1 0)
    (hfit : OracleFits 𝐰𝐩 (decoAlg 𝐏𝐓 𝐃𝐓) 𝐎𝐫 𝐐𝐰 (exprDecoP.run x).1 0)
    (hO : RouteOracleTyped 𝐓𝐋𝐔 𝐏𝐓 𝐃𝐓 (plusLo X 𝐑 𝐱) 𝐡𝐝₀ (routeRail X) (plusIslandTableI X B V) 𝐖𝐒 (plusTrLabel X 𝐑)
      (plusTD X 𝐑 𝐱).lo 𝐭𝐥 𝐎𝐫 𝐈𝐫 1 (exprDecoP.run x).1 0)
    (hSO : WordNodesFit 𝐓𝐋𝐔 𝐗 𝐖𝐒 (routeStripOracle 𝐃𝐩 𝐖𝐒 (plusTrLabel X 𝐑) 𝐏𝐓 𝐃𝐓 𝐎𝐫) 1 (exprDecoP.run x).1 0) :
    NodesFit 𝐎𝐏 (privQS 𝐃𝐩 𝐫𝐝 (plusAct X 𝐑 𝐱) 𝐏𝐓 𝐃𝐓 𝐡𝐝₀ 𝐖𝐒 (plusTrLabel X 𝐑) (readerCount_le_textLabelCount 𝐑𝐓)
      𝐜𝐨𝐝𝐞 (plusTwist X 𝐑 𝐱) (plusTD X 𝐑 𝐱).lo 𝐭𝐥 (plusReaders_le X 𝐑 𝐱) 𝐰𝐩 𝐎𝐫 𝐈𝐫) (exprDecoP.run x).1 ys 0 1 := by
  have hz := (plusDomP_run 𝐓𝐋𝐔 𝐗 letterP letter_run 𝐫𝐝 𝐜𝐨𝐝𝐞 _ exprDecoP x ys).mp hd
  rw [hys] at hz
  obtain ⟨ℓ, hc, hy, hw⟩ := privRoot_hdef_kinds X 𝐑 𝐱 (routeRail X) (plusIslandTableI X B V) 𝐖𝐒
    (exprDecoP.run x).2 (turnsProgram.run (x, ys)) (fun k => (tvP.run (x, ys)).getD k 1) (fun l => leafFP.run l)
    (exprDecoP.run x).1 𝐭𝐥 (plusTD X 𝐑 𝐱).lo 𝐃𝐓 rfl hE₀ hkind z hz
  rw [← hys] at hy
  exact privQS_nodesFit (D := 𝐃𝐩) (readers := 𝐫𝐝) (act := plusAct X 𝐑 𝐱) (PT := 𝐏𝐓) (DT := 𝐃𝐓) (hd₀ := 𝐡𝐝₀)
    (ws := 𝐖𝐒) (trLabel := plusTrLabel X 𝐑) (hr := readerCount_le_textLabelCount 𝐑𝐓) (code := 𝐜𝐨𝐝𝐞)
    (A := plusTwist X 𝐑 𝐱) (lo' := (plusTD X 𝐑 𝐱).lo) (tl := 𝐭𝐥) (hrL := plusReaders_le X 𝐑 𝐱) (wp := 𝐰𝐩)
    (turnCoords_lt (fun _ => rfl)) 𝐎𝐫 𝐈𝐫 hE₀ ys ℓ hc hy hfit hw hO hSO

end Open

end SymPlGH.Paper.Section14Record
