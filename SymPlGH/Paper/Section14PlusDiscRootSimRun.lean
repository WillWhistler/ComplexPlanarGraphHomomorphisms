module

public import SymPlGH.Paper.Section14PlusDiscRootSimInst
public import SymPlGH.Paper.Section14PlusDiscVarRunFinal
public import SymPlGH.Paper.Section14PlusDiscAssocPlus
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2
public import SymPlGH.Paper.Section14PlusKeyTop
public import SymPlGH.Paper.Section14RecordPlusEntryTupleTables
public import SymPlGH.Paper.Section14PlusRotTextKeysConcrete
public import SymPlGH.Paper.Section14RecordTableLedger

/-!
# The matching of the steps of `D⁺` in the disc of the root at an outcome of the run (Section 14.10, Lemma 14.47)

At the closed record of an outcome of the run, with the disc of its root a closed text of a disc, the facts of the
record of the run (`runRecordFacts`), the laws of the catalogue, of the lifts and of the twists of `D⁺`, the apartness
of the entries of the root (`c1_root_apart_run`) and the regrouping of the arms of a tensor (`plusNodeSimS_assocD`)
give the facts of the record of `Record.letterStepSimOnS_seatK`, hence the matching of the steps of the chains of `D⁺`
on the runs in the disc of the root at every pair of tuples (`letterStepSimOnS_run`).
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

set_option maxHeartbeats 4000000 in
/-- **The matching of the steps of the chains of `D⁺` on the runs in the disc of the root** (the input `hsim` of
`totalA_of_simS` and of `plusTurnName_witOn`, Lemma 14.47), at the closed record of an outcome of the run, for the entries
`Record.c1Ext` read through `extMapAll`, at a pair of tuples related at the keys of the two texts: from the steps of the
detached trees, the top labels of the maps of rotated forms, the shapes of the atoms of the disc of the root, and the
typed letters of the images. -/
theorem letterStepSimOnS_run {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (tD : PlusDiscText X Cp r)
    (hroot : tD.IsRoot' (plusSeamCands X) root)
    (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    (yT yD : List (Fin (textLabelCount (𝐃𝐓))))
    (hAS : Section14Composite.AtomShapes 𝐂 r.program (tD.Δ.term 𝐊𝐝))
    (htop : ∀ {i tR tL j k : ℕ} {dJ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
      {oR oL : Option (Section14Composite.RotSide (plusDataKit X (routeBlocks X) (routeBanks X)))}
      {ss : List (Option (Section14Composite.RotSide (plusDataKit X (routeBlocks X) (routeBanks X))) ×
        Option (Section14Composite.RotSide (plusDataKit X (routeBlocks X) (routeBanks X))))}
      {c₁ c₂ : List Item}, r.exprs[i]? = some (.rotMap tR tL j k) → j < i →
      (Record.partsAt' 𝐂 𝐋 (plusSeamCands X) 𝐊 r j).disc = some dJ →
      (Record.partsAt' 𝐂 𝐋 (plusSeamCands X) 𝐊 r i).disc = some (rotDisc' 𝐂 r.program oR oL ss c₁ c₂ dJ) →
      ∀ w, KeysAt 𝐤𝐃 w ((Record.keyPartsAt 𝐂 𝐊 (plusSeamCands X) r (𝐫𝐃)) i).disc →
        let M := flatten 𝐂 r.program ((rotMidDisc 𝐂 r.program oR oL ss (rotPorts 𝐂 r.program c₁) dJ).term 𝐊𝐝)
        RotTopLabels (textLabelCode (𝐃𝐓)) M.varKinds yD w (nVars M - nVars (flatten 𝐂 r.program (dJ.term 𝐊𝐝))))
    (hkeyed : ∀ vT vD : ℕ, (Record.textKeys 𝐂 𝐊 (𝐫𝐓) r)[vT]? = 𝐤𝐃[vD]? →
      ((Record.textKeys 𝐂 𝐊 (𝐫𝐓) r)[vT]?).isSome → yT[vT]? = yD[vD]?)
    (hdetached : ∀ i o t w, WrapNodeAt 𝐂 𝐊 r i o → r.exprs[i]? = some (.detached t w) → (𝐏𝐫𝐞 i) → 𝐒𝐊 i o →
      𝐈𝐧𝐯 i o)
    (hent : ∀ x a, Record.labRun 𝐂 𝐊 r x → LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) 1
        (𝐜𝐭) 0 x a →
      ∃ a', LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) 1 (𝐜𝐃) 0
        (Record.letterMapD' 𝐂 𝐊 r 𝐋 (plusSeamCands X) 𝐄𝐱 𝐌𝐱 (𝐜𝐃) x) a' ∧
        (𝐃𝐓).letterSort a' = (𝐃𝐓).letterSort a) :
    LetterStepSimOnS (𝐓𝐋𝐔) (textLabelCode (𝐃𝐓)) (𝐀𝐜) (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰)
      (plusPasses (𝐰)) 1 (𝐜𝐭) (𝐜𝐃) yT yD (Record.letterMapD' 𝐂 𝐊 r 𝐋 (plusSeamCands X) 𝐄𝐱 𝐌𝐱 (𝐜𝐃))
      (Record.labRun 𝐂 𝐊 r) := by
  have hF := runRecordFacts H h
  obtain ⟨-, -, -, -, hinv, -⟩ := H.concrete.pieces.outcome_spec h
  have hsh := H.concrete.pieces.outcome_tgtShape h
  have hrl : r.rootNode < r.exprs.length := by rw [hF.rootEq]; exact hF.root_lt
  obtain ⟨c₀, hc⟩ := Record.plusAt_rootNode 𝐂 (Record.runStarts 𝐂 𝐊 r) 𝐊 r hF.wordsListed hF.oldWords
    hF.value.typed hF.covered hrl
  have hΔ : (Record.partsAt' 𝐂 𝐋 (plusSeamCands X) 𝐊 r r.rootNode).disc = some tD.Δ := by
    rw [hF.rootEq]; exact hroot
  have hap := c1_root_apart_run X H h rotateM closeM detachedM (by rw [hc]; rfl)
  have hg : ∀ b o p u v, 𝐌𝐱 b o rotOneTag [p, u, v] (o, p) = some (b + u, v) := by
    intro b o p u v
    rw [extMapAll_hone]
    exact extMapOne_eq
  exact Record.letterStepSimOnS_seatK hsh hΔ hc (fun t => plusAct_fix_one t) (plusAct_one X _ _)
    (fun a => plus_σ_dual X _ _ a) hAS hF.value hF.noColour hF.rotLaws hF.seams
    (fun σ tT A B C oT oD vbT vbD lT lD => plusNodeSimS_assocD X _ _ σ tT A B C oT oD vbT vbD lT lD)
    (c1_hext _) hap hg hinv.exprLinear hinv.wordsNonempty (recordKit_rotShape X Cp.tagPeriod)
    (concreteCat_trF X r.program) (concreteCat_bank_trW X)
    (fun M hM => by obtain ⟨a, ha⟩ := concreteCat_bank_wl X M hM; exact (𝐂).wl_listed a _ ha)
    (letTyped_of_expandVars _ _ _ tD.hE) htop hkeyed hdetached hent

end SymPlGH.Paper.Section14Record
