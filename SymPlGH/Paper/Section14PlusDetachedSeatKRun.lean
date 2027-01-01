module

public import SymPlGH.Paper.Section14PlusDiscTotalRun
public import SymPlGH.Paper.Section14PlusDetachedSeatK
public import SymPlGH.Paper.Section14PlusDetachedHypsAt
public import SymPlGH.Paper.Section14PlusLabRunAtRun
public import SymPlGH.Paper.Section14PlusDetachedTwoCodes

/-!
# The step of the detached trees at an outcome of the run (Section 14.10, Lemma 14.47)

At the closed record of an outcome of the run, with the disc of its root a closed text of a disc and the bridge
`plusRunBridge'` filled with the chosen blocks with the code of `1`, every detached tree standing in `D⁺` at a seat has
its invariant at the pairs of codes of a set of tuples inside `Inv` (`hdetached_run_fill`, the input `hdetached` of
`letterStepSimOnS_admOn_fill`): `Record.hdetached_seatK` at the hypotheses of the run, with the agreement of the codes
of the keyed variables (`keyedCodes_admInv_fill_run`) and the runs of the letters off the colour wires, closed under the
steps (`labRun_step`), off the colour letters (`labRun_colAt_run`) and at letters of leaves (`labRun_leafLet_run`), and the label `1` at the
variables of the equality tensors of two legs (`detTwo_codes_inv`).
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
/-- The bridge of the two texts. -/
local notation "𝐁" => plusRunBridge' (plusSeamCands X) (𝐫𝐓) (𝐫𝐃) root t tD fill ok
/-- The matching of the steps of the chains of `D⁺` on the runs. -/
local notation "𝐒𝐢𝐦" => LetterStepSimOnS (𝐓𝐋𝐔) (textLabelCode (𝐃𝐓)) (𝐀𝐜) (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰))
  (𝐗) (𝐰) (plusPasses (𝐰)) 1
/-- The letter map of `D⁺` into the disc of the root. -/
local notation "𝐥𝐦" => Record.letterMapD' 𝐂 𝐊 r 𝐋 (plusSeamCands X) 𝐄𝐱 𝐌𝐱 (𝐜𝐃)



local notation "𝐟𝐢𝐥𝐥" => fun _ : plusTextTupleOf t.hE => plusFillTuple tD.hE (fun _ => some (textLabelCode (𝐃𝐓) 1)) s₁
local notation "𝐁₁" => plusRunBridge' (plusSeamCands X) (𝐫𝐓) (𝐫𝐃) root t tD 𝐟𝐢𝐥𝐥 ok

set_option maxHeartbeats 4000000 in
/-- **The step of the detached trees at the pairs of codes of a set `Z` inside `Inv`** (Lemma 14.47), at the closed
record of an outcome of the run, for the bridge filled with the chosen blocks with the code of `1`: every detached tree
standing in `D⁺` at a seat has its invariant. -/
theorem hdetached_run_fill {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' (plusSeamCands X) root) (s₁ : Fin (𝐃𝐓).slotWidth)
    (ok : plusTextTupleOf t.hE → Prop) (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    (words : List GroupWordNode)
    (Z : plusTextTupleOf t.hE → Prop) (hZ : ∀ zT, Z zT → plusInv (le_refl _) (𝐗) (𝐰) t.hE words zT) :
    ∀ yD yT, plusAdmOn X 𝐁₁ Z yD yT → ∀ i o t' w, WrapNodeAt 𝐂 𝐊 r i o → r.exprs[i]? = some (.detached t' w) →
      (𝐏𝐫𝐞 i) → 𝐒𝐊 i o → 𝐈𝐧𝐯 i o := by
  intro yD yT hA
  have hinv : plusAdmInv X words 𝐁₁ yD yT := by
    obtain ⟨zT, hz, rfl, rfl⟩ := hA
    exact ⟨zT, hZ zT hz, rfl, rfl⟩
  have htwoL : ∀ (v : ℕ) (k : Fin (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature.coupons) (s : Bool),
      (plusVarLeaves (Record.plusD 𝐂 𝐊 r))[v]? = some (.occ k) → (𝐂).eqTwo s = some k →
      ∃ c, yT[v]? = some c ∧ Expr.decodePerm (textLabelCode (𝐃𝐓)) c = some 1 := by
    obtain ⟨zT, hz, -, rfl⟩ := hA
    exact detTwo_codes_inv X t words zT (hZ zT hz)
  have hF := runRecordFacts H h
  have hΔ : (Record.partsAt' 𝐂 𝐋 (plusSeamCands X) 𝐊 r r.rootNode).disc = some tD.Δ := by
    rw [hF.rootEq]; exact hroot
  have hrl : r.rootNode < r.exprs.length := by rw [hF.rootEq]; exact hF.root_lt
  obtain ⟨c₀, hc⟩ := Record.plusAt_rootNode 𝐂 (Record.runStarts 𝐂 𝐊 r) 𝐊 r hF.wordsListed hF.oldWords
    hF.value.typed hF.covered hrl
  exact Record.hdetached_seatK hΔ (fun t => plusAct_fix_one t) (plusAct_one X _ _) (fun t a b => plusAct_mul X _ _ t a b)
    (fun a => plus_σ_dual X _ _ a)
    (fun s c => (detHyps_plus X (routeBlocks X) (routeBanks X) r.program s).sigma_colour c)
    hF.value hF.noColour hF.rotLaws hF.seams hF.wordsListed (labRun_colAt_run X H.concrete h)
    (labRun_leafLet_run X H.concrete h) (fun _ _ _ hj => labRun_step hj)
    (c1_hext _) (c1_root_apart_run X H h rotateM closeM detachedM (by rw [hc]; rfl))
    (extMapAll_hone rotateM closeM detachedM)
    (keyedCodes_admInv_fill_run X H h t tD hroot s₁ ok words yD yT hinv) htwoL

end SymPlGH.Paper.Section14Record
