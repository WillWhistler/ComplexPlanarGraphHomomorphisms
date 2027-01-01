module

public import SymPlGH.Paper.Section14PlusDiscEntAt
public import SymPlGH.Paper.Section14PlusDiscEntPlaceCupStep
public import SymPlGH.Paper.Section14PlusDiscTotalRun
public import SymPlGH.Paper.Section14PlusDiscFamilyEntBankAt
public import SymPlGH.Paper.Section14PlusLabRunAtRun

/-!
# The typed letters of the images at an outcome of the run (Section 14.10, Lemma 14.47)

At the closed record of an outcome of the run, with the disc of its root a closed text of a disc, every typed letter of
a letter of the runs of `D⁺` has a typed letter of the same sort at its image in the written-out disc of the root
(`hent_run`, the input `hent` of `letterStepSimOnS_run`): the steps of all kinds of nodes (`Record.hent_at`, with the
step of a cup placed in a front `Record.entStep_placeCup`), at the laws of the banks, colours and sorts of the route
(`entBankLaws_concrete`, `entColour_concrete`, `entDualSort_concrete`) and the letters of the runs off the colour wires
(`labRun_colAt_run`, `labRun_leafLet_run`).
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
/-- **The typed letters of the images at an outcome of the run** (Lemma 14.47): at the closed record of an outcome of
the run, for the entries `Record.c1Ext` read through `extMapAll`, every typed letter of a letter of the runs of `D⁺`
has a typed letter of the same sort at its image in the written-out disc of the root. -/
theorem hent_run {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (tD : PlusDiscText X Cp r)
    (hroot : tD.IsRoot' (plusSeamCands X) root)
    (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)) :
    ∀ x a, Record.labRun 𝐂 𝐊 r x → LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) 1
        (𝐜𝐭) 0 x a →
      ∃ a', LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) 1 (𝐜𝐃) 0
        (Record.letterMapD' 𝐂 𝐊 r 𝐋 (plusSeamCands X) 𝐄𝐱 𝐌𝐱 (𝐜𝐃) x) a' ∧
        (𝐃𝐓).letterSort a' = (𝐃𝐓).letterSort a := by
  have hF := runRecordFacts H h
  obtain ⟨-, -, -, -, hinv, -⟩ := H.concrete.pieces.outcome_spec h
  have hsh := H.concrete.pieces.outcome_tgtShape h
  have hrl : r.rootNode < r.exprs.length := by rw [hF.rootEq]; exact hF.root_lt
  obtain ⟨c₀, hc⟩ := Record.plusAt_rootNode 𝐂 (Record.runStarts 𝐂 𝐊 r) 𝐊 r hF.wordsListed hF.oldWords
    hF.value.typed hF.covered hrl
  have hΔ : (Record.partsAt' 𝐂 𝐋 (plusSeamCands X) 𝐊 r r.rootNode).disc = some tD.Δ := by
    rw [hF.rootEq]; exact hroot
  have hap := c1_root_apart_run X H h rotateM closeM detachedM (by rw [hc]; rfl)
  have hRV := (Record.partsAt'_letters (cands := plusSeamCands X) hF.value hF.noColour hF.rotLaws hF.seams
    (Record.lt_of_partsAt'_disc 𝐂 _ (plusSeamCands X) 𝐊 r hΔ)).1 tD.Δ hΔ
  have hB := entBankLaws_concrete X
  exact Record.hent_at (textLabelCode (𝐃𝐓)) (act := 𝐀𝐜) (fun t => plusAct_fix_one t) (plusAct_one X _ _) hB
    (entColour_concrete X) (entDualSort_concrete X) hRV.1 hRV.2.1 hF.value hF.noColour hF.rotLaws hF.seams
    hinv.exprLinear hsh hinv.wordsNonempty (recordKit_rotShape X Cp.tagPeriod) (concreteCat_trF X r.program)
    (c1_hext _) hap (extMapAll_hone rotateM closeM detachedM)
    (labRun_colAt_run X H.concrete h) (labRun_leafLet_run X H.concrete h) hΔ rfl (WrapNodeAt.root hc)
    (Record.entStep_placeCup hB.dual hB.lo (entDualSort_concrete X) (textLabelCode (𝐃𝐓)) (fun t => plusAct_fix_one t)
      (plusAct_one X _ _) hF.value hF.noColour hF.rotLaws hF.seams hRV.1 hRV.2.1 (c1_hext _) hap)

end SymPlGH.Paper.Section14Record
