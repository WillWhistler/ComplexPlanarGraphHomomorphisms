module

public import SymPlGH.Paper.Section14PlusC1CupLook
public import SymPlGH.Paper.Section14PlusDiscVarRunC1
public import SymPlGH.Paper.Section14CompositeRotationDiscSeamClosed
public import SymPlGH.Paper.Section14RecordOutcomeWordsBelow

/-!
# The letter of a cup leaf of the family of the root, at an outcome of the run (Lemma 14.36)

At the closed record `r` of an outcome of the run, read with the legs of the discs and the candidate wires of the
seams of the datum: the words of its cups and placed cups lie on its program (`Section14Pieces.outcome_wordsBelow`), its
nodes have the target shape, its root has an expansion (`Record.plusAt_rootNode`), so a wrap node at the leaf zero, and
a disc with the seams (`discAt'_root_closed`), and the entries `Record.c1Ext` of its root are pairwise apart
(`c1_root_apart_run`). So the letter of every cup leaf of a local tensor of the family of the root is read by the letter
map of `D⁺` as `cupLook_spec` says (`cupLook_spec_outcome`).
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

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐂" => concreteCat X
local notation "𝐊" => recordKit X Cp.tagPeriod
local notation "𝐋" => Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r
local notation "rleg" => (concreteCat X).stdLegS r.program (Record.fwdOut (concreteCat X) (recordKit X Cp.tagPeriod) r)
  (Record.runStarts (concreteCat X) (recordKit X Cp.tagPeriod) r)

/-- **The root of the closed record of an outcome of the run has an expansion.** -/
theorem c1_plusAt_root {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) :
    ∃ c, r.plusAt 𝐂 (rleg) 𝐊 r.rootNode = some c := by
  have hF := runRecordFacts H h
  obtain ⟨-, -, -, -, hinv, -⟩ := H.concrete.pieces.outcome_spec h
  exact Record.plusAt_rootNode 𝐂 (Record.runStarts 𝐂 𝐊 r) 𝐊 r hF.wordsListed hF.oldWords hinv.typed hF.covered
    (by rw [hF.rootEq]; exact hF.root_lt)

/-- **The root of the closed record of an outcome of the run is a wrap node at the leaf zero.** -/
theorem c1_wrapNode_root {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) : WrapNodeAt 𝐂 𝐊 r r.rootNode 0 := by
  obtain ⟨c, hc⟩ := c1_plusAt_root H h
  exact WrapNodeAt.root hc

/-- **The root of the closed record of an outcome of the run has a disc with the seams.** -/
theorem c1_rootDisc {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) :
    ∃ Δ, (Record.partsAt' 𝐂 𝐋 (plusSeamCands X) 𝐊 r r.rootNode).disc = some Δ := by
  obtain ⟨Δ, hΔ, -⟩ := discAt'_root_closed H h
  have hF := runRecordFacts H h
  exact ⟨Δ, by rw [hF.rootEq]; exact hΔ⟩

/-- **The words of the cups and placed cups of the closed record of an outcome of the run lie on its program.** -/
theorem c1_cupWords {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) :
    ∀ (i p : ℕ), (r.exprs[i]? = some (ENode.cup p) ∨ ∃ a n, r.exprs[i]? = some (ENode.placeCup p a n)) →
      p < r.program.length :=
  fun i p hp => H.concrete.pieces.outcome_wordsBelow h i p (hp.elim Or.inl fun h' => Or.inr (Or.inl h'))

set_option maxHeartbeats 1600000 in
/-- **The letter of `D⁺` of a cup leaf of a local tensor of the family of the root, at an outcome of the run**:
`cupLook_spec` at the closed record of the outcome, with the disc with the seams of its root and the entries
`Record.c1Ext` read through `extMapAll`. -/
theorem cupLook_spec_outcome {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    {Δ : Disc Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    (hΔ : (Record.partsAt' 𝐂 𝐋 (plusSeamCands X) 𝐊 r r.rootNode).disc = some Δ)
    {u : Word} {l : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    {b : Body Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))} {p : List Step}
    (hf : (Disc.local u (some l) b, p) ∈ Δ.family)
    {Xw : Word} {o' j jloc : ℕ} (hX : ((plusKinds 𝐂 r.program).cup Xw, o') ∈ atomsAt 𝐂 r.program l 0)
    {a : Letter} (ha : Xw[j]? = some a) (hj : jloc = o' + 2 * j) :
    Record.letterMapD' 𝐂 𝐊 r 𝐋 (plusSeamCands X) (Record.c1Ext 𝐂 𝐊 r 𝐋 (plusSeamCands X))
        (extMapAll rotateM closeM detachedM)
        (flatten 𝐂 r.program (Δ.term (plusKinds 𝐂 r.program)))
        (cupLook (Record.cupRows 𝐂 𝐊 r 𝐋 (plusSeamCands X) r.rootNode 0).1 p jloc) =
      (compressedBase (flatten 𝐂 r.program (Δ.term (plusKinds 𝐂 r.program))) (p ++ [Step.compL]) 0 + jloc, 0) ∧
    ∃ p', ((cupLook (Record.cupRows 𝐂 𝐊 r 𝐋 (plusSeamCands X) r.rootNode 0).1 p jloc).1,
        CExpr.cup (𝐂.flatAddr r.program p', false)) ∈ leavesFrom (Record.plusD 𝐂 𝐊 r) 0 ∧
      (portWordAt (𝐂.plusProgram r.program) (𝐂.flatAddr r.program p', false))[
        (cupLook (Record.cupRows 𝐂 𝐊 r 𝐋 (plusSeamCands X) r.rootNode 0).1 p jloc).2]? = some a := by
  obtain ⟨c, hc⟩ := c1_plusAt_root H h
  have hs : (r.plusAt 𝐂 (rleg) 𝐊 r.rootNode).isSome := by rw [hc]; rfl
  exact cupLook_spec 𝐂 𝐊 r 𝐋 (plusSeamCands X) (c1_cupWords H h) (H.concrete.pieces.outcome_tgtShape h)
    (WrapNodeAt.root hc) hΔ (c1_hext _) (c1_root_apart_run X H h rotateM closeM detachedM hs) hf hX ha hj

end SymPlGH.Paper.Section14Record
