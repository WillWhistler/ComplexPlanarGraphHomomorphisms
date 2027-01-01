module

public import SymPlGH.Paper.Section14PlusDiscRootSimRun
public import SymPlGH.Paper.Section14PlusDiscVarKappa
public import SymPlGH.Paper.Section14PlusDiscFamilyTurnHelp
public import SymPlGH.Paper.Section14PlusDiscSeamFamily
public import SymPlGH.Paper.Section14PlusDiscRootTopRun
public import SymPlGH.Paper.Section14PlusDiscKeyedCodes

/-!
# The letters of `D⁺` corresponding in the disc of the root at an outcome of the run (Section 14.10, Lemma 14.47)

At the closed record of an outcome of the run, with the disc of its root a closed text of a disc and the bridge
`plusRunBridge'` of the two texts, the matching of the steps of the chains of `D⁺` on the runs
(`letterStepSimOnS_run`) holds at the codes of every tuple of a set of tuples of `T` and of its tuple of the disc
(`letterStepSimOnS_admOn`, the input `hsim` of `plusTurnName_witOn`). With the readers of the variables
(`hvar_letterMap_run_final`) and the chains from the readers (`c1TurnReach_concrete`, Lemma 14.47), every letter off the
colour wires of an occurrence has a corresponding letter of the disc at the admissible pairs on `Inv`
(`totalA_run_inv`) and at the admissible pairs of the support (`totalA_run`, the input of `plusTurnName_cup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.MovingNames SymPlGH.Evaluation.Summation
open SymPlGH.Problem.CaiChen SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.WireSystemRoute
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

/-- **The pairs of codes of a set `Z` of tuples of `T`**: the codes of the tuple `B.tuple zT` of the disc and of the
tuple `zT` of the expansion, for a tuple `zT` of `Z`. -/
def plusAdmOn {r : Record} {t : PlusClosedText X Cp r} {tD : PlusDiscText X Cp r} (B : PlusTextBridge t.hE tD.hE)
    (Z : plusTextTupleOf t.hE → Prop)
    (y yT : List (Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X))))) : Prop :=
  ∃ zT : plusTextTupleOf t.hE, Z zT ∧ y = List.ofFn (plusCodes (runWs X Cp r) tD.hE (B.tuple zT)) ∧
    yT = List.ofFn (plusCodes (runWs X Cp r) t.hE zT)

/-- The admissible pairs on `Inv` are the pairs of codes of `Inv`. -/
theorem plusAdmInv_iff_admOn (words : List GroupWordNode) {r : Record} {t : PlusClosedText X Cp r}
    {tD : PlusDiscText X Cp r} (B : PlusTextBridge t.hE tD.hE) (y yT) :
    plusAdmInv X words B y yT ↔
      plusAdmOn X B (plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words) y yT :=
  Iff.rfl

/-- A tuple of `Z` gives a pair of codes of `Z`. -/
theorem plusAdmOn_of_mem {r : Record} {t : PlusClosedText X Cp r} {tD : PlusDiscText X Cp r}
    (B : PlusTextBridge t.hE tD.hE) {Z : plusTextTupleOf t.hE → Prop} {zT : plusTextTupleOf t.hE} (hz : Z zT) :
    plusAdmOn X B Z (List.ofFn (plusCodes (runWs X Cp r) tD.hE (B.tuple zT)))
      (List.ofFn (plusCodes (runWs X Cp r) t.hE zT)) :=
  ⟨zT, hz, rfl, rfl⟩

set_option quotPrecheck false
set_option hygiene false

/-- The catalogue of the expansion. -/
local notation "𝐂" => concreteCat X
/-- The kit of the records. -/
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The legs of the discs. -/
local notation "𝐋" => Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r
/-- The legs of the expansion. -/
local notation "rleg" => (concreteCat X).stdLegS r.program (Record.fwdOut (concreteCat X) (recordKit X Cp.tagPeriod) r)
  (Record.runStarts (concreteCat X) (recordKit X Cp.tagPeriod) r)
/-- The keys of the maps of rotated forms in the expansion. -/
local notation "𝐫𝐓" => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))
/-- The keys of the maps of rotated forms in the discs with the seams. -/
local notation "𝐫𝐃" => rotDiscKeysS (concreteCat X) r.program
  (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod)
  (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI
/-- The text of the record. -/
local notation "𝐜𝐭" => runText X Cp r
/-- The flattened term of the disc of a closed text of a disc. -/
local notation "𝐜𝐃" => flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))
/-- The entries of the nodes read at their own. -/
local notation "𝐄𝐱" => Record.c1Ext (concreteCat X) (recordKit X Cp.tagPeriod) r
  (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (plusSeamCands X)
/-- The map of the entries of the nodes read at their own. -/
local notation "𝐌𝐱" => extMapAll rotateM closeM detachedM
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The typed datum. -/
local notation "𝐃𝐓" => plusTDatum X (routeTyping X) (concExtra X)
/-- The expansion. -/
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
/-- The word program of the record. -/
local notation "𝐰" => runWs X Cp r
/-- The action of the lifts. -/
local notation "𝐀𝐜" => plusAct X (routeTyping X) (concExtra X)
/-- The kinds of the pieces. -/
local notation "𝐊𝐝" => plusKinds (concreteCat X) r.program
/-- The keys of the disc of the root. -/
local notation "𝐤𝐃" => Record.discKeys' 𝐂 𝐊 (plusSeamCands X) r (𝐫𝐃) r.rootNode
/-- The seats. -/
local notation "𝐒𝐊" => Record.SeatK 𝐂 𝐊 r (plusSeamCands X) 𝐄𝐱 tD.Δ 𝐤𝐃 (𝐫𝐃)
/-- The invariant of a node. -/
local notation "𝐈𝐧𝐯" => Record.NodeInv 𝐂 𝐊 r 𝐋 (plusSeamCands X) 𝐄𝐱 𝐌𝐱 (𝐓𝐋𝐔) (textLabelCode (𝐃𝐓)) (𝐀𝐜)
  (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (plusPasses (𝐰)) (Record.labRun 𝐂 𝐊 r) yT yD tD.Δ
/-- The invariants of the earlier nodes standing in `D⁺` at their seats. -/
local notation "𝐏𝐫𝐞" i => ∀ a, a < i → ∀ o', WrapNodeAt 𝐂 𝐊 r a o' → 𝐒𝐊 a o' → 𝐈𝐧𝐯 a o'
/-- The bridge of the two texts. -/
local notation "𝐁" => plusRunBridge' (plusSeamCands X) (𝐫𝐓) (𝐫𝐃) root t tD fill ok
/-- The matching of the steps of the chains of `D⁺` on the runs. -/
local notation "𝐒𝐢𝐦" => LetterStepSimOnS (𝐓𝐋𝐔) (textLabelCode (𝐃𝐓)) (𝐀𝐜) (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰))
  (𝐗) (𝐰) (plusPasses (𝐰)) 1
/-- The letter map of `D⁺` into the disc of the root. -/
local notation "𝐥𝐦" => Record.letterMapD' 𝐂 𝐊 r 𝐋 (plusSeamCands X) 𝐄𝐱 𝐌𝐱 (𝐜𝐃)


set_option maxHeartbeats 4000000 in
/-- **The matching of the steps of the chains of `D⁺` on the runs at the pairs of codes of a set `Z` of tuples of `T`**
(Lemma 14.47), at the closed record of an outcome of the run, for the letter map of the entries `Record.c1Ext` read
through `extMapAll` and the bridge `plusRunBridge'` of the two texts: `letterStepSimOnS_run` at the codes of every tuple
of `Z` and of its tuple of the disc. -/
theorem letterStepSimOnS_admOn {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' (plusSeamCands X) root)
    (fill : plusTextTupleOf t.hE → plusTextTupleOf tD.hE) (ok : plusTextTupleOf t.hE → Prop)
    (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    (Z : plusTextTupleOf t.hE → Prop)
    (htop : ∀ yD yT, plusAdmOn X 𝐁 Z yD yT → ∀ {i tR tL j k : ℕ}
      {dJ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
      {oR oL : Option (Section14Composite.RotSide (plusDataKit X (routeBlocks X) (routeBanks X)))}
      {ss : List (Option (Section14Composite.RotSide (plusDataKit X (routeBlocks X) (routeBanks X))) ×
        Option (Section14Composite.RotSide (plusDataKit X (routeBlocks X) (routeBanks X))))}
      {c₁ c₂ : List Item}, r.exprs[i]? = some (.rotMap tR tL j k) → j < i →
      (Record.partsAt' 𝐂 𝐋 (plusSeamCands X) 𝐊 r j).disc = some dJ →
      (Record.partsAt' 𝐂 𝐋 (plusSeamCands X) 𝐊 r i).disc = some (rotDisc' 𝐂 r.program oR oL ss c₁ c₂ dJ) →
      ∀ w, KeysAt 𝐤𝐃 w ((Record.keyPartsAt 𝐂 𝐊 (plusSeamCands X) r (𝐫𝐃)) i).disc →
        let M := flatten 𝐂 r.program ((rotMidDisc 𝐂 r.program oR oL ss (rotPorts 𝐂 r.program c₁) dJ).term 𝐊𝐝)
        RotTopLabels (textLabelCode (𝐃𝐓)) M.varKinds yD w (nVars M - nVars (flatten 𝐂 r.program (dJ.term 𝐊𝐝))))
    (hkeyed : ∀ yD yT, plusAdmOn X 𝐁 Z yD yT → ∀ vT vD : ℕ, (Record.textKeys 𝐂 𝐊 (𝐫𝐓) r)[vT]? = 𝐤𝐃[vD]? →
      ((Record.textKeys 𝐂 𝐊 (𝐫𝐓) r)[vT]?).isSome → yT[vT]? = yD[vD]?)
    (hdetached : ∀ yD yT, plusAdmOn X 𝐁 Z yD yT → ∀ i o t' w, WrapNodeAt 𝐂 𝐊 r i o → r.exprs[i]? = some (.detached t' w) →
      (𝐏𝐫𝐞 i) → 𝐒𝐊 i o → 𝐈𝐧𝐯 i o)
    (hent : ∀ x a, Record.labRun 𝐂 𝐊 r x → LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) 1
        (𝐜𝐭) 0 x a →
      ∃ a', LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) 1 (𝐜𝐃) 0 (𝐥𝐦 x) a' ∧
        (𝐃𝐓).letterSort a' = (𝐃𝐓).letterSort a)
 :
    ∀ yD yT, plusAdmOn X 𝐁 Z yD yT → 𝐒𝐢𝐦 (𝐜𝐭) (𝐜𝐃) yT yD 𝐥𝐦 (Record.labRun 𝐂 𝐊 r) := by
  intro yD yT hA
  exact letterStepSimOnS_run X H h tD hroot rotateM closeM detachedM yT yD
    (discAt'_valid_shapes X H.concrete h hroot).2 (htop yD yT hA)
    (hkeyed yD yT hA) (hdetached yD yT hA) hent

set_option maxHeartbeats 4000000 in
/-- **The matching of the steps at the codes of every tuple of `Z`** (the input `hsim` of `plusTurnName_witOn`,
Lemma 14.47): `letterStepSimOnS_admOn` at the codes of a tuple `zT` of `Z` and of its tuple `B.tuple zT` of the disc. -/
theorem letterStepSimOnS_witOn {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' (plusSeamCands X) root)
    (fill : plusTextTupleOf t.hE → plusTextTupleOf tD.hE) (ok : plusTextTupleOf t.hE → Prop)
    (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    (Z : plusTextTupleOf t.hE → Prop)
    (htop : ∀ yD yT, plusAdmOn X 𝐁 Z yD yT → ∀ {i tR tL j k : ℕ}
      {dJ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
      {oR oL : Option (Section14Composite.RotSide (plusDataKit X (routeBlocks X) (routeBanks X)))}
      {ss : List (Option (Section14Composite.RotSide (plusDataKit X (routeBlocks X) (routeBanks X))) ×
        Option (Section14Composite.RotSide (plusDataKit X (routeBlocks X) (routeBanks X))))}
      {c₁ c₂ : List Item}, r.exprs[i]? = some (.rotMap tR tL j k) → j < i →
      (Record.partsAt' 𝐂 𝐋 (plusSeamCands X) 𝐊 r j).disc = some dJ →
      (Record.partsAt' 𝐂 𝐋 (plusSeamCands X) 𝐊 r i).disc = some (rotDisc' 𝐂 r.program oR oL ss c₁ c₂ dJ) →
      ∀ w, KeysAt 𝐤𝐃 w ((Record.keyPartsAt 𝐂 𝐊 (plusSeamCands X) r (𝐫𝐃)) i).disc →
        let M := flatten 𝐂 r.program ((rotMidDisc 𝐂 r.program oR oL ss (rotPorts 𝐂 r.program c₁) dJ).term 𝐊𝐝)
        RotTopLabels (textLabelCode (𝐃𝐓)) M.varKinds yD w (nVars M - nVars (flatten 𝐂 r.program (dJ.term 𝐊𝐝))))
    (hkeyed : ∀ yD yT, plusAdmOn X 𝐁 Z yD yT → ∀ vT vD : ℕ, (Record.textKeys 𝐂 𝐊 (𝐫𝐓) r)[vT]? = 𝐤𝐃[vD]? →
      ((Record.textKeys 𝐂 𝐊 (𝐫𝐓) r)[vT]?).isSome → yT[vT]? = yD[vD]?)
    (hdetached : ∀ yD yT, plusAdmOn X 𝐁 Z yD yT → ∀ i o t' w, WrapNodeAt 𝐂 𝐊 r i o → r.exprs[i]? = some (.detached t' w) →
      (𝐏𝐫𝐞 i) → 𝐒𝐊 i o → 𝐈𝐧𝐯 i o)
    (hent : ∀ x a, Record.labRun 𝐂 𝐊 r x → LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) 1
        (𝐜𝐭) 0 x a →
      ∃ a', LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) 1 (𝐜𝐃) 0 (𝐥𝐦 x) a' ∧
        (𝐃𝐓).letterSort a' = (𝐃𝐓).letterSort a)
 :
    ∀ zT, Z zT → 𝐒𝐢𝐦 (𝐜𝐭) (𝐜𝐃) (List.ofFn (plusCodes (𝐰) t.hE zT)) (List.ofFn (plusCodes (𝐰) tD.hE (𝐁.tuple zT))) 𝐥𝐦
      (Record.labRun 𝐂 𝐊 r) :=
  fun _ hz => letterStepSimOnS_admOn X H h t tD hroot fill ok rotateM closeM detachedM Z htop hkeyed
    hdetached hent _ _ (plusAdmOn_of_mem X 𝐁 hz)

set_option maxHeartbeats 4000000 in
/-- **Every letter off the colour wires of an occurrence has a corresponding letter of the disc of the root at the
admissible pairs on `Inv`** (Lemma 14.47), at the closed record of an outcome of the run, through the letter map of the
entries `Record.c1Ext` read through `extMapAll`, with the variables related by the bridge `plusRunBridge'`: from the
matching of the steps (`letterStepSimOnS_admOn`), the readers of the variables (`hvar_letterMap_run_final`) and the
chains from the readers (`c1TurnReach_concrete`). -/
theorem totalA_run_inv {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' (plusSeamCands X) root)
    (fill : plusTextTupleOf t.hE → plusTextTupleOf tD.hE) (ok : plusTextTupleOf t.hE → Prop)
    (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    (words : List GroupWordNode)
    (htop : ∀ yD yT, plusAdmOn X 𝐁 (plusInv (le_refl _) (𝐗) (𝐰) t.hE words) yD yT → ∀ {i tR tL j k : ℕ}
      {dJ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
      {oR oL : Option (Section14Composite.RotSide (plusDataKit X (routeBlocks X) (routeBanks X)))}
      {ss : List (Option (Section14Composite.RotSide (plusDataKit X (routeBlocks X) (routeBanks X))) ×
        Option (Section14Composite.RotSide (plusDataKit X (routeBlocks X) (routeBanks X))))}
      {c₁ c₂ : List Item}, r.exprs[i]? = some (.rotMap tR tL j k) → j < i →
      (Record.partsAt' 𝐂 𝐋 (plusSeamCands X) 𝐊 r j).disc = some dJ →
      (Record.partsAt' 𝐂 𝐋 (plusSeamCands X) 𝐊 r i).disc = some (rotDisc' 𝐂 r.program oR oL ss c₁ c₂ dJ) →
      ∀ w, KeysAt 𝐤𝐃 w ((Record.keyPartsAt 𝐂 𝐊 (plusSeamCands X) r (𝐫𝐃)) i).disc →
        let M := flatten 𝐂 r.program ((rotMidDisc 𝐂 r.program oR oL ss (rotPorts 𝐂 r.program c₁) dJ).term 𝐊𝐝)
        RotTopLabels (textLabelCode (𝐃𝐓)) M.varKinds yD w (nVars M - nVars (flatten 𝐂 r.program (dJ.term 𝐊𝐝))))
    (hkeyed : ∀ yD yT, plusAdmOn X 𝐁 (plusInv (le_refl _) (𝐗) (𝐰) t.hE words) yD yT → ∀ vT vD : ℕ, (Record.textKeys 𝐂 𝐊 (𝐫𝐓) r)[vT]? = 𝐤𝐃[vD]? →
      ((Record.textKeys 𝐂 𝐊 (𝐫𝐓) r)[vT]?).isSome → yT[vT]? = yD[vD]?)
    (hdetached : ∀ yD yT, plusAdmOn X 𝐁 (plusInv (le_refl _) (𝐗) (𝐰) t.hE words) yD yT → ∀ i o t' w, WrapNodeAt 𝐂 𝐊 r i o → r.exprs[i]? = some (.detached t' w) →
      (𝐏𝐫𝐞 i) → 𝐒𝐊 i o → 𝐈𝐧𝐯 i o)
    (hent : ∀ x a, Record.labRun 𝐂 𝐊 r x → LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) 1
        (𝐜𝐭) 0 x a →
      ∃ a', LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) 1 (𝐜𝐃) 0 (𝐥𝐦 x) a' ∧
        (𝐃𝐓).letterSort a' = (𝐃𝐓).letterSort a)
 :
    Record.TotalA 𝐂 𝐊 r (𝐓𝐋𝐔) (𝐀𝐜) (textLabelCode (𝐃𝐓)) (plusKappaRel X 𝐁) (𝐜𝐃) (plusAdmInv X words 𝐁) :=
  totalA_of_simS (lm := 𝐥𝐦)
    (fun _ yT _ _ _ hx _ hp hl => c1TurnReach_concrete X H.concrete h yT hx hp hl)
    (letterStepSimOnS_admOn X H h t tD hroot fill ok rotateM closeM detachedM _ htop hkeyed hdetached hent)
    (hvar_letterMap_run_final X H h t tD hroot fill ok rotateM closeM detachedM)

set_option maxHeartbeats 4000000 in
/-- **Every letter off the colour wires of an occurrence has a corresponding letter of the disc of the root at the
admissible pairs of the support** (the input `hTot` of `plusTurnName_cup`, Lemma 14.47): `totalA_run_inv` through
`totalA_plusAdm_of_inv`. -/
theorem totalA_run {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' (plusSeamCands X) root)
    (fill : plusTextTupleOf t.hE → plusTextTupleOf tD.hE) (ok : plusTextTupleOf t.hE → Prop)
    (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    (words : List GroupWordNode)
    (htop : ∀ yD yT, plusAdmOn X 𝐁 (plusInv (le_refl _) (𝐗) (𝐰) t.hE words) yD yT → ∀ {i tR tL j k : ℕ}
      {dJ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
      {oR oL : Option (Section14Composite.RotSide (plusDataKit X (routeBlocks X) (routeBanks X)))}
      {ss : List (Option (Section14Composite.RotSide (plusDataKit X (routeBlocks X) (routeBanks X))) ×
        Option (Section14Composite.RotSide (plusDataKit X (routeBlocks X) (routeBanks X))))}
      {c₁ c₂ : List Item}, r.exprs[i]? = some (.rotMap tR tL j k) → j < i →
      (Record.partsAt' 𝐂 𝐋 (plusSeamCands X) 𝐊 r j).disc = some dJ →
      (Record.partsAt' 𝐂 𝐋 (plusSeamCands X) 𝐊 r i).disc = some (rotDisc' 𝐂 r.program oR oL ss c₁ c₂ dJ) →
      ∀ w, KeysAt 𝐤𝐃 w ((Record.keyPartsAt 𝐂 𝐊 (plusSeamCands X) r (𝐫𝐃)) i).disc →
        let M := flatten 𝐂 r.program ((rotMidDisc 𝐂 r.program oR oL ss (rotPorts 𝐂 r.program c₁) dJ).term 𝐊𝐝)
        RotTopLabels (textLabelCode (𝐃𝐓)) M.varKinds yD w (nVars M - nVars (flatten 𝐂 r.program (dJ.term 𝐊𝐝))))
    (hkeyed : ∀ yD yT, plusAdmOn X 𝐁 (plusInv (le_refl _) (𝐗) (𝐰) t.hE words) yD yT → ∀ vT vD : ℕ, (Record.textKeys 𝐂 𝐊 (𝐫𝐓) r)[vT]? = 𝐤𝐃[vD]? →
      ((Record.textKeys 𝐂 𝐊 (𝐫𝐓) r)[vT]?).isSome → yT[vT]? = yD[vD]?)
    (hdetached : ∀ yD yT, plusAdmOn X 𝐁 (plusInv (le_refl _) (𝐗) (𝐰) t.hE words) yD yT → ∀ i o t' w, WrapNodeAt 𝐂 𝐊 r i o → r.exprs[i]? = some (.detached t' w) →
      (𝐏𝐫𝐞 i) → 𝐒𝐊 i o → 𝐈𝐧𝐯 i o)
    (hent : ∀ x a, Record.labRun 𝐂 𝐊 r x → LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) 1
        (𝐜𝐭) 0 x a →
      ∃ a', LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) 1 (𝐜𝐃) 0 (𝐥𝐦 x) a' ∧
        (𝐃𝐓).letterSort a' = (𝐃𝐓).letterSort a)
 :
    Record.TotalA 𝐂 𝐊 r (𝐓𝐋𝐔) (𝐀𝐜) (textLabelCode (𝐃𝐓)) (plusKappaRel X 𝐁) (𝐜𝐃) (plusAdm X 𝐁) :=
  totalA_plusAdm_of_inv X words 𝐁
    (totalA_run_inv X H h t tD hroot fill ok rotateM closeM detachedM words htop hkeyed hdetached hent)


/-- The fill of the slots of the disc with no key of `T`: the chosen blocks with the code of `1`. -/
local notation "𝐟𝐢𝐥𝐥" => fun _ : plusTextTupleOf t.hE => plusFillTuple tD.hE (fun _ => some (textLabelCode (𝐃𝐓) 1)) s₁
/-- The bridge of the two texts for this fill. -/
local notation "𝐁₁" => plusRunBridge' (plusSeamCands X) (𝐫𝐓) (𝐫𝐃) root t tD 𝐟𝐢𝐥𝐥 ok

set_option maxHeartbeats 4000000 in
/-- **The matching of the steps at the pairs of codes of a set `Z` inside `Inv`, for the bridge filled with the chosen
blocks with the code of `1`** (Lemma 14.47): `letterStepSimOnS_admOn` with the top labels of the maps of rotated forms
(`rotTopLabels_admInv_run`) and the agreement of the codes of the keyed variables (`keyedCodes_admInv_fill_run`). -/
theorem letterStepSimOnS_admOn_fill {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' (plusSeamCands X) root) (s₁ : Fin (𝐃𝐓).slotWidth)
    (ok : plusTextTupleOf t.hE → Prop) (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    (words : List GroupWordNode)
    (Z : plusTextTupleOf t.hE → Prop) (hZ : ∀ zT, Z zT → plusInv (le_refl _) (𝐗) (𝐰) t.hE words zT)
    (hdetached : ∀ yD yT, plusAdmOn X 𝐁₁ Z yD yT → ∀ i o t' w, WrapNodeAt 𝐂 𝐊 r i o → r.exprs[i]? = some (.detached t' w) →
      (𝐏𝐫𝐞 i) → 𝐒𝐊 i o → 𝐈𝐧𝐯 i o)
    (hent : ∀ x a, Record.labRun 𝐂 𝐊 r x → LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) 1
        (𝐜𝐭) 0 x a →
      ∃ a', LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) 1 (𝐜𝐃) 0 (𝐥𝐦 x) a' ∧
        (𝐃𝐓).letterSort a' = (𝐃𝐓).letterSort a)
 :
    ∀ yD yT, plusAdmOn X 𝐁₁ Z yD yT → 𝐒𝐢𝐦 (𝐜𝐭) (𝐜𝐃) yT yD 𝐥𝐦 (Record.labRun 𝐂 𝐊 r) := by
  have hinv : ∀ yD yT, plusAdmOn X 𝐁₁ Z yD yT → plusAdmInv X words 𝐁₁ yD yT := by
    rintro yD yT ⟨zT, hz, rfl, rfl⟩
    exact ⟨zT, hZ zT hz, rfl, rfl⟩
  exact letterStepSimOnS_admOn X H h t tD hroot 𝐟𝐢𝐥𝐥 ok rotateM closeM detachedM Z
    (fun yD yT hA => rotTopLabels_admInv_run H h t tD hroot s₁ ok words (hinv yD yT hA))
    (fun yD yT hA => keyedCodes_admInv_fill_run X H h t tD hroot s₁ ok words yD yT (hinv yD yT hA))
    hdetached hent

set_option maxHeartbeats 4000000 in
/-- **The matching of the steps at the codes of every tuple of a set `Z` inside `Inv`, for the bridge filled with the
chosen blocks with the code of `1`** (the input `hsim` of `plusTurnName_witOn`, Lemma 14.47). -/
theorem letterStepSimOnS_witOn_fill {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' (plusSeamCands X) root) (s₁ : Fin (𝐃𝐓).slotWidth)
    (ok : plusTextTupleOf t.hE → Prop) (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    (words : List GroupWordNode)
    (Z : plusTextTupleOf t.hE → Prop) (hZ : ∀ zT, Z zT → plusInv (le_refl _) (𝐗) (𝐰) t.hE words zT)
    (hdetached : ∀ yD yT, plusAdmOn X 𝐁₁ Z yD yT → ∀ i o t' w, WrapNodeAt 𝐂 𝐊 r i o → r.exprs[i]? = some (.detached t' w) →
      (𝐏𝐫𝐞 i) → 𝐒𝐊 i o → 𝐈𝐧𝐯 i o)
    (hent : ∀ x a, Record.labRun 𝐂 𝐊 r x → LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) 1
        (𝐜𝐭) 0 x a →
      ∃ a', LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) 1 (𝐜𝐃) 0 (𝐥𝐦 x) a' ∧
        (𝐃𝐓).letterSort a' = (𝐃𝐓).letterSort a)
 :
    ∀ zT, Z zT → 𝐒𝐢𝐦 (𝐜𝐭) (𝐜𝐃) (List.ofFn (plusCodes (𝐰) t.hE zT)) (List.ofFn (plusCodes (𝐰) tD.hE (𝐁₁.tuple zT)))
      𝐥𝐦 (Record.labRun 𝐂 𝐊 r) :=
  fun _ hz => letterStepSimOnS_admOn_fill X H h t tD hroot s₁ ok rotateM closeM detachedM words Z hZ hdetached hent
    _ _ (plusAdmOn_of_mem X 𝐁₁ hz)

set_option maxHeartbeats 4000000 in
/-- **Every letter off the colour wires of an occurrence has a corresponding letter of the disc of the root at the
admissible pairs on `Inv`, for the bridge filled with the chosen blocks with the code of `1`** (Lemma 14.47):
`totalA_run_inv` with the top labels (`rotTopLabels_admInv_run`) and the keyed codes (`keyedCodes_admInv_fill_run`). -/
theorem totalA_run_inv_fill {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' (plusSeamCands X) root) (s₁ : Fin (𝐃𝐓).slotWidth)
    (ok : plusTextTupleOf t.hE → Prop) (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    (words : List GroupWordNode)
    (hdetached : ∀ yD yT, plusAdmOn X 𝐁₁ (plusInv (le_refl _) (𝐗) (𝐰) t.hE words) yD yT → ∀ i o t' w, WrapNodeAt 𝐂 𝐊 r i o → r.exprs[i]? = some (.detached t' w) →
      (𝐏𝐫𝐞 i) → 𝐒𝐊 i o → 𝐈𝐧𝐯 i o)
    (hent : ∀ x a, Record.labRun 𝐂 𝐊 r x → LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) 1
        (𝐜𝐭) 0 x a →
      ∃ a', LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) 1 (𝐜𝐃) 0 (𝐥𝐦 x) a' ∧
        (𝐃𝐓).letterSort a' = (𝐃𝐓).letterSort a)
 :
    Record.TotalA 𝐂 𝐊 r (𝐓𝐋𝐔) (𝐀𝐜) (textLabelCode (𝐃𝐓)) (plusKappaRel X 𝐁₁) (𝐜𝐃) (plusAdmInv X words 𝐁₁) :=
  totalA_run_inv X H h t tD hroot 𝐟𝐢𝐥𝐥 ok rotateM closeM detachedM words
    (fun _ _ hA => rotTopLabels_admInv_run H h t tD hroot s₁ ok words hA)
    (fun yD yT hA => keyedCodes_admInv_fill_run X H h t tD hroot s₁ ok words yD yT hA)
    hdetached hent

set_option maxHeartbeats 4000000 in
/-- **Every letter off the colour wires of an occurrence has a corresponding letter of the disc of the root at the
admissible pairs of the support, for the bridge filled with the chosen blocks with the code of `1`** (the input `hTot`
of `plusTurnName_cup`, Lemma 14.47): `totalA_run_inv_fill` through `totalA_plusAdm_of_inv`. -/
theorem totalA_run_fill {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' (plusSeamCands X) root) (s₁ : Fin (𝐃𝐓).slotWidth)
    (ok : plusTextTupleOf t.hE → Prop) (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    (words : List GroupWordNode)
    (hdetached : ∀ yD yT, plusAdmOn X 𝐁₁ (plusInv (le_refl _) (𝐗) (𝐰) t.hE words) yD yT → ∀ i o t' w, WrapNodeAt 𝐂 𝐊 r i o → r.exprs[i]? = some (.detached t' w) →
      (𝐏𝐫𝐞 i) → 𝐒𝐊 i o → 𝐈𝐧𝐯 i o)
    (hent : ∀ x a, Record.labRun 𝐂 𝐊 r x → LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) 1
        (𝐜𝐭) 0 x a →
      ∃ a', LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) 1 (𝐜𝐃) 0 (𝐥𝐦 x) a' ∧
        (𝐃𝐓).letterSort a' = (𝐃𝐓).letterSort a)
 :
    Record.TotalA 𝐂 𝐊 r (𝐓𝐋𝐔) (𝐀𝐜) (textLabelCode (𝐃𝐓)) (plusKappaRel X 𝐁₁) (𝐜𝐃) (plusAdm X 𝐁₁) :=
  totalA_plusAdm_of_inv X words 𝐁₁
    (totalA_run_inv_fill X H h t tD hroot s₁ ok rotateM closeM detachedM words hdetached hent)

end SymPlGH.Paper.Section14Record
