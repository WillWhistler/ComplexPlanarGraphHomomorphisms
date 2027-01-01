module

public import SymPlGH.Paper.Section14PlusRootSimFacts
public import SymPlGH.Paper.Section14PlusRootSimCases
public import SymPlGH.Paper.Section14PlusLightNodeSimTurns
public import SymPlGH.Paper.Section14PlusRotateNodeSim
public import SymPlGH.Paper.Section14PlusRootSimRotate
public import SymPlGH.Paper.Section14PlusPlaceCupNodeSim
public import SymPlGH.Paper.Section14PlusRootSimPlaceCup
public import SymPlGH.Paper.Section14PlusDetachedStepAll
public import SymPlGH.Paper.Section14PlusDetachedHypsAt
public import SymPlGH.Paper.Section14PlusDetachedValuesAt
public import SymPlGH.Paper.Section14PlusRotNodeSimSides
public import SymPlGH.Paper.Section14PlusRotRunShapes
public import SymPlGH.Paper.Section14PlusRotStartRoot
public import SymPlGH.Paper.Section14PlusRotSeamDLeaves
public import SymPlGH.Paper.Section14PlusRootSimRotKeys
public import SymPlGH.Paper.Section14PlusRunRecordFacts
public import SymPlGH.Paper.Section14RecordPlusEntryLegAuxKit
public import SymPlGH.Paper.Section14PlusKeyRootInst
public import SymPlGH.Paper.Section14PlusRotOneCodes
public import SymPlGH.Paper.Section14PlusRootInputPair
public import SymPlGH.Paper.Section14PlusRootInputBeta
public import SymPlGH.Paper.Section14PlusKeyCover
public import SymPlGH.Paper.Section14PlusRotSideHypsAtPlus
public import SymPlGH.Paper.Section14PlusRotRegroupPlusFields

/-!
# E1 for the bridge from the expansion to the disc of the root with the seams (proof of Lemma 14.36)

At the closed record of an outcome of the run, read with the legs of the discs, with the valuations `RotStartA c₁`
(`c₁` the code of the list `1`):

* `rootStep_plus`: the step of the simulation at every node, from its cases (the light nodes, the rotations, the cups
  placed in fronts, the detached trees, the maps of rotated forms);
* `rotOne_keyBridge_tuple`: the labels `1` at the local tensors of the maps of rotated forms at the tuple of every tuple
  of the expansion, for the slots of the chosen blocks with the code of `1`;
* `plusRunBridge'_e1_root`: E1 from the tuples of the support of the disc read back into `Inv`;
* `fill_eq_of_unmapped`: at the positions of the disc read off no position of the expansion, a tuple of the support of
  the disc is the slots of the chosen blocks;
* `plusRunBridge'_e1_root'`: E1 from the labels of the tuples of the support of the disc read back;
* `kindBlocks_isSome_of_pair`, `plusNames_keyPull`: a tuple of the support of the disc read back names labels;
* `plusRunBridge'_e1_run`, `plusRunBridge'_e1_plus`: **E1 at the closed record of an outcome of the run**, with the
  lifts at the keyed local tensors.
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

/-- The code of the list `1`. -/
local notation "𝐜₁" => textLabelCode (plusTDatum X (routeTyping X) (concExtra X)) 1
/-- The kit of the record. -/
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The legs of the discs. -/
local notation "𝐥𝐠" => Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r
/-- The keys of the maps of rotated forms in the disc with the seams. -/
local notation "𝐫𝐃" => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
    (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI
/-- The keys of the maps of rotated forms in the expansion. -/
local notation "𝐫𝐓" => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))

set_option maxHeartbeats 8000000 in
/-- **The step of the simulation at every node of the closed record of an outcome of the run**, at the valuations
`RotStartA c₁`: from its cases, the maps of rotated forms from the regrouping of their discs (`hRG`) and the agreement
of the transports of their sides with their chains (`hchain`), the detached trees where the values of the expressions
of the datum determine those of the data of the expansion (`hval`). -/
theorem rootStep_plus {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (hval : ∀ {u v : List (Fin (plusDataKit X (routeBlocks X) (routeBanks X)).R.letters)}
      (e e' : Expr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature u v),
      Expr.value (plusDataKit X (routeBlocks X) (routeBanks X)).R.letterDim
          (plusDataKit X (routeBlocks X) (routeBanks X)).R.signatureMat e =
        Expr.value (plusDataKit X (routeBlocks X) (routeBanks X)).R.letterDim
          (plusDataKit X (routeBlocks X) (routeBanks X)).R.signatureMat e' →
        Expr.value (plusPTData X (routeTyping X) (concExtra X)).dim (plusPTData X (routeTyping X) (concExtra X)).mat e =
          Expr.value (plusPTData X (routeTyping X) (concExtra X)).dim (plusPTData X (routeTyping X) (concExtra X)).mat e')
    (hRG : ∀ i tR tL j k, r.exprs.getD i (.cup 0) = .rotMap tR tL j k →
      ∀ (dJ Δ' : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
        (dk : List PlusVarKey) (c : CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature),
      rotMapDisc' (concreteCat X) r.program 𝐥𝐠 (plusSeamCands X) 𝐊 (r.exprLegs 𝐊) (some dJ) i tR tL j k = some Δ' →
      rotMapRegrouped (concreteCat X) r.program 𝐥𝐠 (plusSeamCands X) 𝐊 (r.exprLegs 𝐊) (some dJ) i tR tL j k = some c →
      ∀ ρ α,
        (plusPTData X (routeTyping X) (concExtra X)).denC (plusDataKit X (routeBlocks X) (routeBanks X)).X
            ((concreteCat X).plusProgram r.program) ρ
            (flatten (concreteCat X) r.program (Δ'.term (plusKinds (concreteCat X) r.program))) α
            (𝐫𝐃 i tR tL j k dk) =
          (plusPTData X (routeTyping X) (concExtra X)).denC (plusDataKit X (routeBlocks X) (routeBanks X)).X
            ((concreteCat X).plusProgram r.program) ρ c α
            (rotRegroupedKeys (concreteCat X) r.program 𝐥𝐠 𝐊 (r.exprLegs 𝐊) seamCtrA seamCtrI i tR tL j k dk))
    (hchain : ∀ i tR tL j k, r.exprs.getD i (.cup 0) = .rotMap tR tL j k →
      ∀ cJ cR cL cLt cRt, RotNodeAt 𝐊 r i tR tL j k cJ cR cL cLt cRt → ∀ oR oL ss,
      SideSpec (concreteCat X) r.program 𝐥𝐠 𝐊 i 0 3
        (WordNode.dualWord ((concreteCat X).pws r.program ((concreteCat X).ports r.program cJ.1)))
        (itemsWord r.program cR.1) (itemsWord r.program cRt.2) oR →
      SideSpec (concreteCat X) r.program 𝐥𝐠 𝐊 i 1 2
        (WordNode.dualWord ((concreteCat X).pws r.program ((concreteCat X).ports r.program cJ.1)))
        (itemsWord r.program cL.1) (itemsWord r.program cLt.2) oL →
      seamsOf (concreteCat X) r.program 𝐥𝐠 (plusSeamCands X) i oR oL (rotPorts (concreteCat X) r.program cJ.1) 1
        ((rotPorts (concreteCat X) r.program cJ.1).length - 1) = some ss →
      ∀ (isR : Bool) (sp : RotSide (plusDataKit X (routeBlocks X) (routeBanks X))) (N M : ℕ),
        (if isR then oR else oL) = some sp → sp.incl.src = [(N, true)] →
        sp.adj.tgt = [(M, true)] → ∀ ρ, ∀ α ∈ RotStartA 𝐜₁,
        (plusPTData X (routeTyping X) (concExtra X)).denC (plusDataKit X (routeBlocks X) (routeBanks X)).X
            ((concreteCat X).plusProgram r.program) ρ
            (bendE (concreteCat X) r.program (dualPorts ((concreteCat X).ports r.program cJ.1)) N M
              ((concreteCat X).transF r.program (dualPorts ((concreteCat X).ports r.program cJ.1)) M)) α
            (transFKeys i isR 0 (dualPorts ((concreteCat X).ports r.program cJ.1)).length) =
          (plusPTData X (routeTyping X) (concExtra X)).denC (plusDataKit X (routeBlocks X) (routeBanks X)).X
            ((concreteCat X).plusProgram r.program) ρ
            (rotChainE (concreteCat X) r.program sp.side sp.incl (ss.map (if isR then Prod.fst else Prod.snd)) sp.adj
              (rotPorts (concreteCat X) r.program cJ.1)) α
            (rotChainKeys 𝐥𝐠 i isR ((concreteCat X).ports r.program cJ.1).length
              (rotPorts (concreteCat X) r.program cJ.1).length seamCtrA seamCtrI (some sp))) :
    ∀ i e, r.exprs[i]? = some e →
      NodeSimStepCI' (concreteCat X) 𝐊 r.program (plusPTData X (routeTyping X) (concExtra X))
        (plusX X (routeTyping X) (concExtra X)) (RotStartA 𝐜₁)
        ((concreteCat X).stdLegS r.program (Record.fwdOut (concreteCat X) 𝐊 r) (Record.runStarts (concreteCat X) 𝐊 r))
        𝐥𝐠 (r.exprLegs 𝐊) (Record.gapPlan (concreteCat X) 𝐊 r) (plusSeamCands X) 𝐫𝐓 𝐫𝐃 i e := by
  have hF := runRecordFacts H h
  obtain ⟨-, -, -, -, hinv, -, -, -, -, -, -⟩ := H.concrete.pieces.outcome_spec h
  have hne : ∀ p < r.program.length, r.program.word p ≠ [] := hinv.wordsNonempty
  have hV := hF.value
  have hA1 := rotStartA_nonempty 𝐜₁
  have hJ := joinClosed_rotStartA 𝐜₁
  intro i e he
  have hmem : e ∈ r.exprs := List.mem_of_getElem? he
  have hgetD : ∀ e', e = e' → r.exprs.getD i (.cup 0) = e' := fun e' h' => by
    rw [List.getD_eq_getElem?_getD, he, h']; rfl
  refine nodeSimStepCI'_of_cases (concreteCat X) 𝐊 r.program _ _ _ _ _ _ _ _ _ _ i e ?_ ?_ ?_ ?_ ?_
  · exact lightSteps_of_lightHyps (concreteCat X) 𝐊 r.program _ _ _ _ _ _ _ _ _ _ i
      (lightHyps_plus (concreteCat X) r.program hV.pieces hA1 hJ (fun ks hks => keysFree_rotStartA 𝐜₁ hks))
      e (hV.below e hmem)
  · intro tR tL j k hek
    subst hek
    have hi := hgetD _ rfl
    have hports : ∀ cJ cR cL cLt cRt, RotNodeAt 𝐊 r i tR tL j k cJ cR cL cLt cRt →
        (concreteCat X).ports r.program cJ.1 ≠ [] :=
      fun cJ cR cL cLt cRt hn => rotNodeAt_ports_ne_nil (concreteCat X) 𝐊 hV.rots hne hn
    exact nodeSimStepCI'_rotMap_of (concreteCat X) 𝐊 r (plusPTData X (routeTyping X) (concExtra X)) (RotStartA 𝐜₁) hV.laws.fold
      (Record.gapPlan (concreteCat X) 𝐊 r) (plusSeamCands X) _ seamCtrA seamCtrI hi (hRG i tR tL j k hi)
      (rotSide_wire (concreteCat X) 𝐊 hV.rots hne (fun W w => recordTransport_inv_shape X W w)) (hchain i tR tL j k hi) hA1
      (rotStartA_hA X (routeBlocks X) (routeBanks X) 𝐊 r (plusSeamCands X) hi hports)
  · intro t w hew
    subst hew
    refine detachedStep_of_valueHyps'' (RotStartA 𝐜₁) _ _ _ _ _ _ hV hF.oldWords (fun _ => rfl) hV.laws.pass
      hval (fun s => detHyps_plus X (routeBlocks X) (routeBanks X) r.program s) ?_ ?_ i t w he
    · intro i' t' w' m' k' l' hi' hm' hk' _
      refine detValues_plus X (routeBlocks X) (routeBanks X) hV.pieces 𝐥𝐠 i' _ ?_ _ hk' _
      intro o a
      rw [treeKeys_snd_localWords]
      exact discLeg_two (concreteCat X) 𝐊 r hi' hm' o a
    · intro i' t' w' _ penv envKP α
      exact keysFree_detached (rotStartBox_nonempty 𝐜₁) (rotStartBox_of_not 𝐜₁) r.program 𝐥𝐠 (r.exprLegs 𝐊) 𝐫𝐃
        penv envKP i' t' w' α
  · intro p a n hep
    subst hep
    have hp : p < r.program.length := hV.below _ hmem
    exact nodeSimStepCI'_placeCup (concreteCat X) r.program 𝐊 (RotStartA 𝐜₁) i p a n
      (placeCupFacts_plus (concreteCat X) r.program hV.pieces hV.back
        (plusCatalogue_colour_not_old X (routeBlocks X) (routeBanks X)) hp _)
  · intro a k hek
    subst hek
    exact nodeSimStepCI'_rotate (concreteCat X) r.program (RotStartA 𝐜₁) 𝐊 i a k hJ hA1 (rotateFacts_plus (concreteCat X) r.program hV.pieces _ a k)

/-- The keys of the expansion of the record. -/
local notation "𝐤𝐓" => Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod)
  (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) r

/-- The keys of the disc of the node `root` of the family with the seams. -/
local notation "𝐤𝐃" => Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r
  (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
    (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))

/-- The code legs of the typed datum of the expansion on its slots. -/
local notation "𝐂𝐋" => RecordCodeLegs.ofSlots (plusTDatum X (routeTyping X) (concExtra X)) (le_refl _)
  (plusTD_laws X (routeTyping X) (concExtra X))

/-- The keys of the disc of the node `root` of the family with the seams of `D⁺`. -/
local notation "𝐤𝐃ₛ" => Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r
  (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
    (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root

/-- The slots of the chosen blocks with the code of `1` everywhere. -/
local notation "𝐟𝐢𝐥𝐥" => fun (_ : plusTextTupleOf t.hE) => plusFillTuple tD.hE (fun _ => some 𝐜₁) s₁

set_option maxHeartbeats 2000000 in
/-- **The labels of the variables `.rot i j none` of the disc are the list `1` at the tuple of every tuple of the
expansion**, for the slots of the chosen blocks with the code of `1`: no variable of the expansion has such a key, so
the block there is the block of the code of `1` in the slots. -/
theorem rotOne_keyBridge_tuple (cands : Bool → List Letter) {r : Record} (root : ℕ) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' cands root)
    (s₁ : Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth) (ok : plusTextTupleOf t.hE → Prop)
    (z : plusTextTupleOf t.hE) (v : Fin tD.ps.length) (i j : ℕ) (hv : 𝐤𝐃[v.val]? = some (.rot i j none))
    (cz' : Fin tD.ps.length → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X))))
    (hn : PlusNames (runWs X Cp r) tD.hE ((keyBridgeL t.hE tD.hE 𝐤𝐓 𝐤𝐃 𝐟𝐢𝐥𝐥 ok).tuple z) cz') :
    cz' v = 𝐜₁ := by
  have hκ := keyVarMap_rot_none cands root t tD v hv
  have hb : SymPlGH.Evaluation.Summation.blocksOf (plusVarWidth tD.hE)
      ((keyBridgeL t.hE tD.hE 𝐤𝐓 𝐤𝐃 𝐟𝐢𝐥𝐥 ok).tuple z) v =
      SymPlGH.Evaluation.Summation.blocksOf (plusVarWidth tD.hE) (𝐟𝐢𝐥𝐥 z) v := by
    funext a
    have hι : (keyBridgeL t.hE tD.hE 𝐤𝐓 𝐤𝐃 𝐟𝐢𝐥𝐥 ok).ι (finSigmaFinEquiv ⟨v, a⟩) = none := by
      show keyPosMap t.hE tD.hE 𝐤𝐓 𝐤𝐃 _ = none
      unfold keyPosMap
      rw [Equiv.symm_apply_apply]
      simp only
      rw [hκ]
    exact PlusTextBridge.tuple_of_none (B := keyBridgeL t.hE tD.hE 𝐤𝐓 𝐤𝐃 𝐟𝐢𝐥𝐥 ok) z hι
  have h1 : (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
      ((𝐓𝐋𝐔).liftKindAt 1 tD.E
        (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tD.hE v)).kindIndex
      (cz' v) = some (SymPlGH.Evaluation.Summation.blocksOf (plusVarWidth tD.hE) (𝐟𝐢𝐥𝐥 z) v) := by
    rw [← hb]; exact hn v
  exact (𝐂𝐋).atomBlock_injective (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) _ _ _ _ h1
    (rotFill_plusFillTuple cands root tD hroot (Z := Unit) (fun _ _ => some 𝐜₁) (fun _ => s₁)
      (fun _ _ _ _ _ => rfl) () v i j hv)

set_option maxHeartbeats 8000000 in
/-- **E1 for the bridge from the expansion to the disc of the root with the seams** (Lemma 14.36, with Lemma 14.43), at
the closed record of an outcome of the run, read with the legs of the discs, for the slots of the chosen blocks with
the code of `1` and no condition on the tuples: the keys of the data of the root (`keyRootOK'_instance`, the labels `1`
at the local tensors of the maps of rotated forms by `rotOne_of_fill`), the root clause of the simulation at the
valuations `RotStartA c₁` from the steps at the nodes (`rootSim_of_valueHyps`, `rootStep_plus`), the valuations at the
root in `RotStartA c₁` (`plusRootVal_mem_rotStartA`), with the lifts at the keyed local tensors (`hlift`) and the
tuples of the support of the disc read back (`hrest`). -/
theorem plusRunBridge'_e1_root {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' (plusSeamCands X) root)
    (s₁ : Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth) (words : List GroupWordNode)
    (hval : ∀ {u v : List (Fin (plusDataKit X (routeBlocks X) (routeBanks X)).R.letters)}
      (e e' : Expr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature u v),
      Expr.value (plusDataKit X (routeBlocks X) (routeBanks X)).R.letterDim
          (plusDataKit X (routeBlocks X) (routeBanks X)).R.signatureMat e =
        Expr.value (plusDataKit X (routeBlocks X) (routeBanks X)).R.letterDim
          (plusDataKit X (routeBlocks X) (routeBanks X)).R.signatureMat e' →
        Expr.value (plusPTData X (routeTyping X) (concExtra X)).dim (plusPTData X (routeTyping X) (concExtra X)).mat e =
          Expr.value (plusPTData X (routeTyping X) (concExtra X)).dim (plusPTData X (routeTyping X) (concExtra X)).mat e')
    (hRG : ∀ i tR tL j k, r.exprs.getD i (.cup 0) = .rotMap tR tL j k →
      ∀ (dJ Δ' : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
        (dk : List PlusVarKey) (c : CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature),
      rotMapDisc' (concreteCat X) r.program 𝐥𝐠 (plusSeamCands X) 𝐊 (r.exprLegs 𝐊) (some dJ) i tR tL j k = some Δ' →
      rotMapRegrouped (concreteCat X) r.program 𝐥𝐠 (plusSeamCands X) 𝐊 (r.exprLegs 𝐊) (some dJ) i tR tL j k = some c →
      ∀ ρ α,
        (plusPTData X (routeTyping X) (concExtra X)).denC (plusDataKit X (routeBlocks X) (routeBanks X)).X
            ((concreteCat X).plusProgram r.program) ρ
            (flatten (concreteCat X) r.program (Δ'.term (plusKinds (concreteCat X) r.program))) α
            (𝐫𝐃 i tR tL j k dk) =
          (plusPTData X (routeTyping X) (concExtra X)).denC (plusDataKit X (routeBlocks X) (routeBanks X)).X
            ((concreteCat X).plusProgram r.program) ρ c α
            (rotRegroupedKeys (concreteCat X) r.program 𝐥𝐠 𝐊 (r.exprLegs 𝐊) seamCtrA seamCtrI i tR tL j k dk))
    (hchain : ∀ i tR tL j k, r.exprs.getD i (.cup 0) = .rotMap tR tL j k →
      ∀ cJ cR cL cLt cRt, RotNodeAt 𝐊 r i tR tL j k cJ cR cL cLt cRt → ∀ oR oL ss,
      SideSpec (concreteCat X) r.program 𝐥𝐠 𝐊 i 0 3
        (WordNode.dualWord ((concreteCat X).pws r.program ((concreteCat X).ports r.program cJ.1)))
        (itemsWord r.program cR.1) (itemsWord r.program cRt.2) oR →
      SideSpec (concreteCat X) r.program 𝐥𝐠 𝐊 i 1 2
        (WordNode.dualWord ((concreteCat X).pws r.program ((concreteCat X).ports r.program cJ.1)))
        (itemsWord r.program cL.1) (itemsWord r.program cLt.2) oL →
      seamsOf (concreteCat X) r.program 𝐥𝐠 (plusSeamCands X) i oR oL (rotPorts (concreteCat X) r.program cJ.1) 1
        ((rotPorts (concreteCat X) r.program cJ.1).length - 1) = some ss →
      ∀ (isR : Bool) (sp : RotSide (plusDataKit X (routeBlocks X) (routeBanks X))) (N M : ℕ),
        (if isR then oR else oL) = some sp → sp.incl.src = [(N, true)] →
        sp.adj.tgt = [(M, true)] → ∀ ρ, ∀ α ∈ RotStartA 𝐜₁,
        (plusPTData X (routeTyping X) (concExtra X)).denC (plusDataKit X (routeBlocks X) (routeBanks X)).X
            ((concreteCat X).plusProgram r.program) ρ
            (bendE (concreteCat X) r.program (dualPorts ((concreteCat X).ports r.program cJ.1)) N M
              ((concreteCat X).transF r.program (dualPorts ((concreteCat X).ports r.program cJ.1)) M)) α
            (transFKeys i isR 0 (dualPorts ((concreteCat X).ports r.program cJ.1)).length) =
          (plusPTData X (routeTyping X) (concExtra X)).denC (plusDataKit X (routeBlocks X) (routeBanks X)).X
            ((concreteCat X).plusProgram r.program) ρ
            (rotChainE (concreteCat X) r.program sp.side sp.incl (ss.map (if isR then Prod.fst else Prod.snd)) sp.adj
              (rotPorts (concreteCat X) r.program cJ.1)) α
            (rotChainKeys 𝐥𝐠 i isR ((concreteCat X).ports r.program cJ.1).length
              (rotPorts (concreteCat X) r.program cJ.1).length seamCtrA seamCtrI (some sp)))
    (hlift : ∀ v v', keyVarMap (psT := t.ps) 𝐤𝐓 𝐤𝐃ₛ v = some v' →
      (Expr.coordCoupon tD.E (tD.ps.get v)).isSome →
      coordLift (𝐓𝐋𝐔).σ 1 tD.E (tD.ps.get v) = coordLift (𝐓𝐋𝐔).σ 1 t.E (t.ps.get v') ∨
      ((∀ (z : plusTextTupleOf t.hE)
          (cz : Fin t.ps.length → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))),
          plusLiftedTable (runWs X Cp r) t.hE z ≠ 0 → PlusNames (runWs X Cp r) t.hE z cz → cz v' = 𝐜₁) ∧
        (∀ (y : plusTextTupleOf tD.hE)
          (cz' : Fin tD.ps.length → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))),
          plusLiftedTable (runWs X Cp r) tD.hE y ≠ 0 → PlusNames (runWs X Cp r) tD.hE y cz' → cz' v = 𝐜₁)))
    (hrest : ∀ y : plusTextTupleOf tD.hE, plusLiftedTable (runWs X Cp r) tD.hE y ≠ 0 →
      ∃ rest : plusTextTupleOf t.hE,
        plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words
          (keyPull t.hE tD.hE 𝐤𝐓 𝐤𝐃ₛ y rest) ∧
        (fun _ => True) (keyPull t.hE tD.hE 𝐤𝐓 𝐤𝐃ₛ y rest) ∧
        ∀ k, (plusRunBridge' (plusSeamCands X) 𝐫𝐓 𝐫𝐃 root t tD 𝐟𝐢𝐥𝐥 (fun _ => True)).ι k = none →
          𝐟𝐢𝐥𝐥 (keyPull t.hE tD.hE 𝐤𝐓 𝐤𝐃ₛ y rest) k = y k) :
    (plusRunBridge' (plusSeamCands X) 𝐫𝐓 𝐫𝐃 root t tD 𝐟𝐢𝐥𝐥 (fun _ => True)).E1 words := by
  have hF := runRecordFacts H h
  obtain ⟨-, -, -, -, hinv, -, -, -, -, -, -⟩ := H.concrete.pieces.outcome_spec h
  have hne : ∀ p < r.program.length, r.program.word p ≠ [] := hinv.wordsNonempty
  have hports : ∀ i tR tL j k cJ cR cL cLt cRt, RotNodeAt 𝐊 r i tR tL j k cJ cR cL cLt cRt →
      (concreteCat X).ports r.program cJ.1 ≠ [] :=
    fun _ _ _ _ _ _ _ _ _ _ hn => rotNodeAt_ports_ne_nil (concreteCat X) 𝐊 hF.value.rots hne hn
  have hND : (r.below (r.exprs.length + 1) root).Nodup := hF.rootEq ▸ hF.belowNodup
  have hroot' : tD.IsRoot' (plusSeamCands X) r.rootNode := hF.rootEq ▸ hroot
  have hsim := rootSim_of_valueHyps (plusSeamCands X) (RotStartA 𝐜₁) 𝐫𝐓 𝐫𝐃 t tD hroot' hF.value hF.noColour
    hF.rotLaws hF.seams (rootStep_plus H h hval hRG hchain) (rotTextKeys_count _ _ _ _ _)
    (rotDiscKeysS_ok' (concreteCat X) 𝐊 r (plusSeamCands X)) hF.wordsListed hF.oldWords hF.covered
  rw [hF.rootEq] at hsim
  have hK := keyRootOK'_instance (plusSeamCands X) root t tD hroot 𝐟𝐢𝐥𝐥 (fun _ => True) hF.backward hF.belowNodup hND
    (rotOne_of_fill (plusSeamCands X) root t tD hroot 𝐟𝐢𝐥𝐥 (fun _ => True)
      (rotFill_plusFillTuple (plusSeamCands X) root tD hroot (Z := plusTextTupleOf t.hE) (fun _ _ => some 𝐜₁)
        (fun _ => s₁) (fun _ _ _ _ _ => rfl))) hlift
  refine plusRunBridge'_e1' (plusSeamCands X) 𝐫𝐓 𝐫𝐃 root t tD 𝐟𝐢𝐥𝐥 (fun _ => True) words hK hsim
    (fun _ _ => trivial) (fun z _ _ v _ => plusFillTuple_blocks tD.hE _ s₁ v) ?_ hrest
  intro z cz cz' _ hz'
  refine plusRootVal_mem_rotStartA (plusSeamCands X) root t tD hports cz cz' fun v i j hv => ?_
  rw [rotOne_keyBridge_tuple (plusSeamCands X) root t tD hroot s₁ (fun _ => True) z v i j hv cz' hz']
  exact unmoveAt_code_one _ _

set_option maxHeartbeats 4000000 in
/-- **At a position of the disc read off no position of the expansion, a tuple of the support of the disc is the slots
of the chosen blocks with the code of `1`**, at the closed record of an outcome of the run: such a position lies in a
variable with no key of the expansion (keyed pairs have the same width), which is keyed as a local tensor of a map of
a rotated form (`keyVarMap_none_rotNone`), whose label on the support is the list `1` (`rotOne_of_fill`). -/
theorem fill_eq_of_unmapped {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' (plusSeamCands X) root)
    (s₁ : Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth) (y : plusTextTupleOf tD.hE)
    (hy : plusLiftedTable (runWs X Cp r) tD.hE y ≠ 0) (k : Fin (plusTextArityOf tD.hE))
    (hk : (keyBridgeL t.hE tD.hE 𝐤𝐓 𝐤𝐃ₛ 𝐟𝐢𝐥𝐥 (fun _ => True)).ι k = none) (z : plusTextTupleOf t.hE) :
    𝐟𝐢𝐥𝐥 z k = y k := by
  obtain ⟨⟨v, a⟩, rfl⟩ : ∃ p, finSigmaFinEquiv p = k := ⟨finSigmaFinEquiv.symm k, Equiv.apply_symm_apply _ _⟩
  have hv : keyVarMap (psT := t.ps) 𝐤𝐓 𝐤𝐃ₛ v = none := by
    cases hv : keyVarMap (psT := t.ps) 𝐤𝐓 𝐤𝐃ₛ v with
    | none => rfl
    | some v' =>
        exfalso
        have hw := plusVarWidth_of_pair (keyedPair_root (plusSeamCands X) root t tD hroot v v' hv)
        have hi : a.val < plusVarWidth t.hE v' := hw ▸ a.isLt
        change keyPosMap t.hE tD.hE 𝐤𝐓 𝐤𝐃ₛ (finSigmaFinEquiv ⟨v, a⟩) = none at hk
        rw [keyPosMap_of_var hv a hi] at hk
        cases hk
  obtain ⟨i, j, hij⟩ := keyVarMap_none_rotNone H h t tD hroot v hv
  obtain ⟨cz', hcz'⟩ : ∃ cz', PlusNames (runWs X Cp r) tD.hE y cz' := by
    by_contra hn
    exact hy (plusLiftedTable_eq_zero_of_not tD.hE y hn)
  have hfill := rotFill_plusFillTuple (plusSeamCands X) root tD hroot (Z := plusTextTupleOf t.hE)
    (fun _ _ => some 𝐜₁) (fun _ => s₁) (fun _ _ _ _ _ => rfl)
  have h1 := rotOne_of_fill (plusSeamCands X) root t tD hroot 𝐟𝐢𝐥𝐥 (fun _ => True) hfill v i j hij y cz' (Or.inr hy)
    hcz'
  have hb := hcz' v
  beta_reduce at hb
  rw [h1, hfill z v i j hij] at hb
  exact congrFun (Option.some.inj hb) a

set_option maxHeartbeats 8000000 in
/-- **E1 for the bridge from the expansion to the disc of the root with the seams, with the labels of the tuples read
back** (Lemma 14.36, with Lemma 14.43): as `plusRunBridge'_e1_root`, where every tuple of the support of the disc read
back, with suitable slots at the positions of the expansion that the disc does not read, names labels (`hpullL`); the
slots of the chosen blocks give the tuple of the disc at the positions read off no position of the expansion
(`fill_eq_of_unmapped`). -/
theorem plusRunBridge'_e1_root' {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' (plusSeamCands X) root)
    (s₁ : Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth) (words : List GroupWordNode)
    (hval : ∀ {u v : List (Fin (plusDataKit X (routeBlocks X) (routeBanks X)).R.letters)}
      (e e' : Expr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature u v),
      Expr.value (plusDataKit X (routeBlocks X) (routeBanks X)).R.letterDim
          (plusDataKit X (routeBlocks X) (routeBanks X)).R.signatureMat e =
        Expr.value (plusDataKit X (routeBlocks X) (routeBanks X)).R.letterDim
          (plusDataKit X (routeBlocks X) (routeBanks X)).R.signatureMat e' →
        Expr.value (plusPTData X (routeTyping X) (concExtra X)).dim (plusPTData X (routeTyping X) (concExtra X)).mat e =
          Expr.value (plusPTData X (routeTyping X) (concExtra X)).dim (plusPTData X (routeTyping X) (concExtra X)).mat e')
    (hRG : ∀ i tR tL j k, r.exprs.getD i (.cup 0) = .rotMap tR tL j k →
      ∀ (dJ Δ' : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
        (dk : List PlusVarKey) (c : CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature),
      rotMapDisc' (concreteCat X) r.program 𝐥𝐠 (plusSeamCands X) 𝐊 (r.exprLegs 𝐊) (some dJ) i tR tL j k = some Δ' →
      rotMapRegrouped (concreteCat X) r.program 𝐥𝐠 (plusSeamCands X) 𝐊 (r.exprLegs 𝐊) (some dJ) i tR tL j k = some c →
      ∀ ρ α,
        (plusPTData X (routeTyping X) (concExtra X)).denC (plusDataKit X (routeBlocks X) (routeBanks X)).X
            ((concreteCat X).plusProgram r.program) ρ
            (flatten (concreteCat X) r.program (Δ'.term (plusKinds (concreteCat X) r.program))) α
            (𝐫𝐃 i tR tL j k dk) =
          (plusPTData X (routeTyping X) (concExtra X)).denC (plusDataKit X (routeBlocks X) (routeBanks X)).X
            ((concreteCat X).plusProgram r.program) ρ c α
            (rotRegroupedKeys (concreteCat X) r.program 𝐥𝐠 𝐊 (r.exprLegs 𝐊) seamCtrA seamCtrI i tR tL j k dk))
    (hchain : ∀ i tR tL j k, r.exprs.getD i (.cup 0) = .rotMap tR tL j k →
      ∀ cJ cR cL cLt cRt, RotNodeAt 𝐊 r i tR tL j k cJ cR cL cLt cRt → ∀ oR oL ss,
      SideSpec (concreteCat X) r.program 𝐥𝐠 𝐊 i 0 3
        (WordNode.dualWord ((concreteCat X).pws r.program ((concreteCat X).ports r.program cJ.1)))
        (itemsWord r.program cR.1) (itemsWord r.program cRt.2) oR →
      SideSpec (concreteCat X) r.program 𝐥𝐠 𝐊 i 1 2
        (WordNode.dualWord ((concreteCat X).pws r.program ((concreteCat X).ports r.program cJ.1)))
        (itemsWord r.program cL.1) (itemsWord r.program cLt.2) oL →
      seamsOf (concreteCat X) r.program 𝐥𝐠 (plusSeamCands X) i oR oL (rotPorts (concreteCat X) r.program cJ.1) 1
        ((rotPorts (concreteCat X) r.program cJ.1).length - 1) = some ss →
      ∀ (isR : Bool) (sp : RotSide (plusDataKit X (routeBlocks X) (routeBanks X))) (N M : ℕ),
        (if isR then oR else oL) = some sp → sp.incl.src = [(N, true)] →
        sp.adj.tgt = [(M, true)] → ∀ ρ, ∀ α ∈ RotStartA 𝐜₁,
        (plusPTData X (routeTyping X) (concExtra X)).denC (plusDataKit X (routeBlocks X) (routeBanks X)).X
            ((concreteCat X).plusProgram r.program) ρ
            (bendE (concreteCat X) r.program (dualPorts ((concreteCat X).ports r.program cJ.1)) N M
              ((concreteCat X).transF r.program (dualPorts ((concreteCat X).ports r.program cJ.1)) M)) α
            (transFKeys i isR 0 (dualPorts ((concreteCat X).ports r.program cJ.1)).length) =
          (plusPTData X (routeTyping X) (concExtra X)).denC (plusDataKit X (routeBlocks X) (routeBanks X)).X
            ((concreteCat X).plusProgram r.program) ρ
            (rotChainE (concreteCat X) r.program sp.side sp.incl (ss.map (if isR then Prod.fst else Prod.snd)) sp.adj
              (rotPorts (concreteCat X) r.program cJ.1)) α
            (rotChainKeys 𝐥𝐠 i isR ((concreteCat X).ports r.program cJ.1).length
              (rotPorts (concreteCat X) r.program cJ.1).length seamCtrA seamCtrI (some sp)))
    (hlift : ∀ v v', keyVarMap (psT := t.ps) 𝐤𝐓 𝐤𝐃ₛ v = some v' →
      (Expr.coordCoupon tD.E (tD.ps.get v)).isSome →
      coordLift (𝐓𝐋𝐔).σ 1 tD.E (tD.ps.get v) = coordLift (𝐓𝐋𝐔).σ 1 t.E (t.ps.get v') ∨
      ((∀ (z : plusTextTupleOf t.hE)
          (cz : Fin t.ps.length → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))),
          plusLiftedTable (runWs X Cp r) t.hE z ≠ 0 → PlusNames (runWs X Cp r) t.hE z cz → cz v' = 𝐜₁) ∧
        (∀ (y : plusTextTupleOf tD.hE)
          (cz' : Fin tD.ps.length → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))),
          plusLiftedTable (runWs X Cp r) tD.hE y ≠ 0 → PlusNames (runWs X Cp r) tD.hE y cz' → cz' v = 𝐜₁)))
    (hpullL : ∀ y : plusTextTupleOf tD.hE, plusLiftedTable (runWs X Cp r) tD.hE y ≠ 0 →
      ∃ (rest : plusTextTupleOf t.hE)
        (cz : Fin t.ps.length → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))),
        PlusNames (runWs X Cp r) t.hE (keyPull t.hE tD.hE 𝐤𝐓 𝐤𝐃ₛ y rest) cz) :
    (plusRunBridge' (plusSeamCands X) 𝐫𝐓 𝐫𝐃 root t tD 𝐟𝐢𝐥𝐥 (fun _ => True)).E1 words := by
  have hF := runRecordFacts H h
  obtain ⟨-, -, -, -, hinv, -, -, -, -, -, -⟩ := H.concrete.pieces.outcome_spec h
  have hne : ∀ p < r.program.length, r.program.word p ≠ [] := hinv.wordsNonempty
  have hports : ∀ i tR tL j k cJ cR cL cLt cRt, RotNodeAt 𝐊 r i tR tL j k cJ cR cL cLt cRt →
      (concreteCat X).ports r.program cJ.1 ≠ [] :=
    fun _ _ _ _ _ _ _ _ _ _ hn => rotNodeAt_ports_ne_nil (concreteCat X) 𝐊 hF.value.rots hne hn
  have hND : (r.below (r.exprs.length + 1) root).Nodup := hF.rootEq ▸ hF.belowNodup
  have hroot' : tD.IsRoot' (plusSeamCands X) r.rootNode := hF.rootEq ▸ hroot
  have hsim := rootSim_of_valueHyps (plusSeamCands X) (RotStartA 𝐜₁) 𝐫𝐓 𝐫𝐃 t tD hroot' hF.value hF.noColour
    hF.rotLaws hF.seams (rootStep_plus H h hval hRG hchain) (rotTextKeys_count _ _ _ _ _)
    (rotDiscKeysS_ok' (concreteCat X) 𝐊 r (plusSeamCands X)) hF.wordsListed hF.oldWords hF.covered
  rw [hF.rootEq] at hsim
  have hK := keyRootOK'_instance (plusSeamCands X) root t tD hroot 𝐟𝐢𝐥𝐥 (fun _ => True) hF.backward hF.belowNodup hND
    (rotOne_of_fill (plusSeamCands X) root t tD hroot 𝐟𝐢𝐥𝐥 (fun _ => True)
      (rotFill_plusFillTuple (plusSeamCands X) root tD hroot (Z := plusTextTupleOf t.hE) (fun _ _ => some 𝐜₁)
        (fun _ => s₁) (fun _ _ _ _ _ => rfl))) hlift
  have hA : ∀ (z : plusTextTupleOf t.hE)
      (cz : Fin t.ps.length → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X))))
      (cz' : Fin tD.ps.length → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))),
      PlusNames (runWs X Cp r) tD.hE ((keyBridgeL t.hE tD.hE 𝐤𝐓 𝐤𝐃ₛ 𝐟𝐢𝐥𝐥 (fun _ => True)).tuple z) cz' →
        rootVal (plusPTData X (routeTyping X) (concExtra X)) t.E tD.E t.ps tD.ps 𝐤𝐓 𝐤𝐃ₛ cz cz' ∈ RotStartA 𝐜₁ := by
    intro z cz cz' hz'
    refine plusRootVal_mem_rotStartA (plusSeamCands X) root t tD hports cz cz' fun v i j hv => ?_
    rw [rotOne_keyBridge_tuple (plusSeamCands X) root t tD hroot s₁ (fun _ => True) z v i j hv cz' hz']
    exact unmoveAt_code_one _ _
  have hsupp := keyBridgeL_supp_rootData' 𝐟𝐢𝐥𝐥 (fun _ => True) hK (fun _ _ => trivial)
    (fun z _ _ v _ => plusFillTuple_blocks tD.hE _ s₁ v) (fun z cz cz' _ _ hz' => hA z cz cz' hz')
  have hback := keyBridgeL_back_rootData' 𝐟𝐢𝐥𝐥 (fun _ => True) hK words
    (fun z cz cz' _ _ _ _ hz' => hA z cz cz' hz')
  show (keyBridgeL t.hE tD.hE 𝐤𝐓 𝐤𝐃ₛ 𝐟𝐢𝐥𝐥 (fun _ => True)).E1 words
  refine ⟨fun z hz => tableEq_of_rootData _ hsim (hsupp z hz).2, fun z => ⟨fun hz => ?_, fun ⟨hi, hok, hd⟩ => ?_⟩,
    fun y hy => ?_⟩
  · refine ⟨plusLiftedTable_support_inv (runWs X Cp r) t.hE words z hz, (hsupp z hz).1, ?_⟩
    rw [← tableEq_of_rootData _ hsim (hsupp z hz).2]
    exact hz
  · rw [tableEq_of_rootData _ hsim (hback z hi hok hd)]
    exact hd
  · obtain ⟨rest, cz, hcz⟩ := hpullL y hy
    have hty : (keyBridgeL t.hE tD.hE 𝐤𝐓 𝐤𝐃ₛ 𝐟𝐢𝐥𝐥 (fun _ => True)).tuple (keyPull t.hE tD.hE 𝐤𝐓 𝐤𝐃ₛ y rest) = y := by
      funext k
      cases hk : (keyBridgeL t.hE tD.hE 𝐤𝐓 𝐤𝐃ₛ 𝐟𝐢𝐥𝐥 (fun _ => True)).ι k with
      | none =>
          rw [PlusTextBridge.tuple_of_none _ _ hk]
          exact fill_eq_of_unmapped H h t tD hroot s₁ y hy k hk (keyPull t.hE tD.hE 𝐤𝐓 𝐤𝐃ₛ y rest)
      | some j => rw [keyBridgeL_tuple_keyPull' 𝐟𝐢𝐥𝐥 (fun _ => True) hK y rest hk]
    obtain ⟨cz', hcz'⟩ : ∃ cz', PlusNames (runWs X Cp r) tD.hE y cz' := by
      by_contra hn
      exact hy (plusLiftedTable_eq_zero_of_not tD.hE y hn)
    rw [← hty] at hcz'
    have hRD := keyBridgeL_rootData' 𝐟𝐢𝐥𝐥 (fun _ => True) hK hcz hcz' (Or.inr (by rw [hty]; exact hy))
      (hA _ cz cz' hcz')
    refine ⟨keyPull t.hE tD.hE 𝐤𝐓 𝐤𝐃ₛ y rest, ?_, hty.symm⟩
    rw [tableEq_of_rootData _ hsim hRD, hty]
    exact hy

set_option maxHeartbeats 2000000 in
/-- At a label kind that is a slot permutation, a code has a block exactly when it decodes to a slot permutation. -/
theorem kindBlocks_isSome_of_perm {κ : Fin ((plusTDatum X (routeTyping X) (concExtra X)).letters + 1)}
    (hκ : Expr.kindShape κ = .perm) (c : Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))) :
    ((𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) κ c).isSome =
      (Expr.decodePerm (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) c).isSome := by
  show ((𝐂𝐋).atomBlock (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) (Expr.kindShape κ) c).isSome = _
  generalize Expr.kindShape κ = σ at hκ ⊢
  subst hκ
  show (Option.map _ _).isSome = _
  cases Expr.decodePerm (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) c <;> rfl

set_option maxHeartbeats 2000000 in
/-- At a label kind that is a reader of a letter, a code has a block exactly when it is below the number of readers
of the letter. -/
theorem kindBlocks_isSome_of_reader {κ : Fin ((plusTDatum X (routeTyping X) (concExtra X)).letters + 1)}
    {a : Fin (plusTDatum X (routeTyping X) (concExtra X)).letters} (hκ : Expr.kindShape κ = .reader a)
    (c : Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))) :
    ((𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) κ c).isSome =
      decide (c.val < (plusTDatum X (routeTyping X) (concExtra X)).readerCount a) := by
  show ((𝐂𝐋).atomBlock (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) (Expr.kindShape κ) c).isSome = _
  generalize Expr.kindShape κ = σ at hκ ⊢
  subst hκ
  simp only [RecordCodeLegs.atomBlock]
  split
  · rename_i hc; simp only [hc, decide_true]; rfl
  · rename_i hc; simp only [Option.isSome_none, hc, decide_false]

set_option maxHeartbeats 4000000 in
/-- **At a keyed pair with the same kind index or corresponding readers, a code with a block at the variable of the
disc has a block at the variable of the expansion.** -/
theorem kindBlocks_isSome_of_pair {r : Record} (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r)
    {kT kD : List PlusVarKey} {v : Fin tD.ps.length} {v' : Fin t.ps.length}
    (hp : (Expr.kindIdx tD.E)[tD.ps.get v]? = (Expr.kindIdx t.E)[t.ps.get v']? ∨ ReaderPairOK t.hE tD.hE kT kD v v')
    (c : Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X))))
    (h : ((𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
      ((𝐓𝐋𝐔).liftKindAt 1 tD.E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tD.hE v)).kindIndex
      c).isSome) :
    ((𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
      ((𝐓𝐋𝐔).liftKindAt 1 t.E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE v')).kindIndex
      c).isSome := by
  have hr := fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routePerm X) l a
  rcases hp with htp | ⟨aD, aT, hd, ht, hcount, -⟩
  · obtain ⟨tk, ht⟩ := exists_kindIdx t.hE v'
    have hd : (Expr.kindIdx tD.E)[tD.ps.get v]? = some tk := htp.trans ht
    have kT := kindAt_of_kindIdx (𝐓𝐋𝐔) ht
    have kD := kindAt_of_kindIdx (𝐓𝐋𝐔) hd
    revert hd ht kT kD
    refine Fin.cases ?_ (fun a => ?_) tk
    · intro _ _ kT kD
      have sT : Expr.kindShape ((𝐓𝐋𝐔).liftKindAt 1 t.E
          (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE v')).kindIndex = .perm := by
        rw [(𝐓𝐋𝐔).kindShape_kindIndex_liftKindAt, plusText_liftKindAt_select (X := X) (R := routeTyping X) (ex := concExtra X) t.hE v', kT]; rfl
      have sD : Expr.kindShape ((𝐓𝐋𝐔).liftKindAt 1 tD.E
          (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tD.hE v)).kindIndex = .perm := by
        rw [(𝐓𝐋𝐔).kindShape_kindIndex_liftKindAt, plusText_liftKindAt_select (X := X) (R := routeTyping X) (ex := concExtra X) tD.hE v, kD]; rfl
      rw [kindBlocks_isSome_of_perm sD] at h
      rw [kindBlocks_isSome_of_perm sT]
      exact h
    · intro _ _ kT kD
      have sT : Expr.kindShape ((𝐓𝐋𝐔).liftKindAt 1 t.E
          (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE v')).kindIndex =
          .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [a] (coordLift (𝐓𝐋𝐔).σ 1 t.E (t.ps.get v'))) a) := by
        rw [(𝐓𝐋𝐔).kindShape_kindIndex_liftKindAt, plusText_liftKindAt_select (X := X) (R := routeTyping X) (ex := concExtra X) t.hE v', kT]; rfl
      have sD : Expr.kindShape ((𝐓𝐋𝐔).liftKindAt 1 tD.E
          (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tD.hE v)).kindIndex =
          .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [a] (coordLift (𝐓𝐋𝐔).σ 1 tD.E (tD.ps.get v))) a) := by
        rw [(𝐓𝐋𝐔).kindShape_kindIndex_liftKindAt, plusText_liftKindAt_select (X := X) (R := routeTyping X) (ex := concExtra X) tD.hE v, kD]; rfl
      rw [kindBlocks_isSome_of_reader sD] at h
      rw [kindBlocks_isSome_of_reader sT, ← (hr _ a).trans (hr _ a).symm]
      exact h
  · have sT : Expr.kindShape ((𝐓𝐋𝐔).liftKindAt 1 t.E
        (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE v')).kindIndex =
        .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [aT] (coordLift (𝐓𝐋𝐔).σ 1 t.E (t.ps.get v'))) aT) := by
      rw [(𝐓𝐋𝐔).kindShape_kindIndex_liftKindAt, plusText_liftKindAt_select (X := X) (R := routeTyping X) (ex := concExtra X) t.hE v', kindAt_of_kindIdx (𝐓𝐋𝐔) ht]; rfl
    have sD : Expr.kindShape ((𝐓𝐋𝐔).liftKindAt 1 tD.E
        (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tD.hE v)).kindIndex =
        .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [aD] (coordLift (𝐓𝐋𝐔).σ 1 tD.E (tD.ps.get v))) aD) := by
      rw [(𝐓𝐋𝐔).kindShape_kindIndex_liftKindAt, plusText_liftKindAt_select (X := X) (R := routeTyping X) (ex := concExtra X) tD.hE v, kindAt_of_kindIdx (𝐓𝐋𝐔) hd]; rfl
    rw [kindBlocks_isSome_of_reader sD] at h
    rw [kindBlocks_isSome_of_reader sT, ← hcount]
    exact h

set_option maxHeartbeats 8000000 in
/-- **A tuple of the support of the disc read back names labels of the expansion**, at the closed record of an outcome
of the run: every variable of the expansion has the variable of the disc with its key (`keyVarMap_surj`,
`textKeys_subset_discKeys'`); at a keyed pair the code of the disc has a block at the variable of the expansion
(`kindBlocks_isSome_of_pair`), which the permutation of the lifts moves to the block of the disc
(`keyBridgeL_compat_pair`), and the tuple read back is that block moved back. -/
theorem plusNames_keyPull {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' (plusSeamCands X) root)
    {fill : plusTextTupleOf t.hE → plusTextTupleOf tD.hE} {ok : plusTextTupleOf t.hE → Prop}
    (hK : KeyRootOK' t.hE tD.hE 𝐤𝐓 𝐤𝐃ₛ fill ok) (y : plusTextTupleOf tD.hE)
    (hy : plusLiftedTable (runWs X Cp r) tD.hE y ≠ 0) (rest : plusTextTupleOf t.hE) :
    ∃ cz : Fin t.ps.length → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X))),
      PlusNames (runWs X Cp r) t.hE (keyPull t.hE tD.hE 𝐤𝐓 𝐤𝐃ₛ y rest) cz := by
  have hF := runRecordFacts H h
  have hroot' : tD.IsRoot' (plusSeamCands X) r.rootNode := hF.rootEq ▸ hroot
  have hsub0 := textKeys_subset_discKeys' (plusSeamCands X) (recordKit_fold X).trW_nil (recordKit_fold X).trW_append
    hF.rotShape tD.Δ hroot'
  have hsub : 𝐤𝐓 ⊆ 𝐤𝐃ₛ := by rw [hF.rootEq] at hsub0; exact hsub0
  have hDl := discDLeaf_root' (Cat := concreteCat X) (K := 𝐊) (r := r) (plusSeamCands X) root tD.Δ hroot
  have hpsD0 : tD.ps.length =
      (plusVarLeaves (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program)))).length := by
    rw [plusVarCount_expandVars _ _ _ tD.hE]
    exact plusVarCount_eq_length (S := (plusRD X (routeTyping X) (concExtra X)).signature) _
  have hlenD : 𝐤𝐃ₛ.length ≤ tD.ps.length := le_of_eq (hpsD0.trans hDl.length_eq.symm).symm
  have hsurj := fun v' => keyVarMap_surj 𝐤𝐓 𝐤𝐃ₛ hK.lenT hlenD hK.injT hsub v'
  choose f hf using hsurj
  obtain ⟨cz', hcz'⟩ : ∃ cz', PlusNames (runWs X Cp r) tD.hE y cz' := by
    by_contra hn
    exact hy (plusLiftedTable_eq_zero_of_not tD.hE y hn)
  refine ⟨fun v' => cz' (f v'), fun v' => ?_⟩
  have hv := hf v'
  have hp := hK.pair (f v') v' hv
  have hD := hcz' (f v')
  beta_reduce at hD
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
    (kindBlocks_isSome_of_pair t tD hp (cz' (f v')) (by rw [hD]; rfl))
  have hc := keyBridgeL_compat_pair hv hp (cz' (f v')) b hb
  have hw := plusVarWidth_of_pair hp
  have hyb : ∀ i, y (finSigmaFinEquiv ⟨f v', i⟩) =
      keySlotPerm t.hE tD.hE 𝐤𝐓 𝐤𝐃ₛ (finSigmaFinEquiv ⟨f v', i⟩) (b (Fin.cast hw i)) := by
    have e := hD.symm.trans hc
    intro i
    exact congrFun (Option.some.inj e) i
  show _ = some _
  beta_reduce
  rw [hb]
  congr 1
  funext i'
  have hi : (Fin.cast hw.symm i').val < plusVarWidth t.hE v' := i'.isLt
  have hk : (keyBridgeL t.hE tD.hE 𝐤𝐓 𝐤𝐃ₛ fill ok).ι (finSigmaFinEquiv ⟨f v', Fin.cast hw.symm i'⟩) =
      some (finSigmaFinEquiv ⟨v', ⟨(Fin.cast hw.symm i').val, hi⟩⟩) :=
    keyPosMap_of_var hv (Fin.cast hw.symm i') hi
  have e1 := keyBridgeL_tuple_keyPull' fill ok hK y rest hk
  rw [keyBridgeL_tuple_reader t.hE tD.hE 𝐤𝐓 𝐤𝐃ₛ fill ok _ hk, hyb] at e1
  have e2 := (keySlotPerm t.hE tD.hE 𝐤𝐓 𝐤𝐃ₛ (finSigmaFinEquiv ⟨f v', Fin.cast hw.symm i'⟩)).injective e1
  exact e2.symm

set_option maxHeartbeats 8000000 in
/-- **E1 for the bridge from the expansion to the disc of the root with the seams** (Lemma 14.36, with Lemma 14.43), at
the closed record of an outcome of the run, read with the legs of the discs, for the slots of the chosen blocks with
the code of `1` and no condition on the tuples (`plusRunBridge'_e1_root'`): the regrouping of the discs of the maps of
rotated forms (`rotRegroup_run`), the transports of their sides and their chains (`rotStart_hchain`,
`rotSideHyps_plus`), and the labels of the tuples of the support of the disc read back (`plusNames_keyPull`), with the
values of the data of the expansion (`hval`) and the lifts at the keyed local tensors (`hlift`). -/
theorem plusRunBridge'_e1_run {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' (plusSeamCands X) root)
    (s₁ : Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth) (words : List GroupWordNode)
    (hval : ∀ {u v : List (Fin (plusDataKit X (routeBlocks X) (routeBanks X)).R.letters)}
      (e e' : Expr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature u v),
      Expr.value (plusDataKit X (routeBlocks X) (routeBanks X)).R.letterDim
          (plusDataKit X (routeBlocks X) (routeBanks X)).R.signatureMat e =
        Expr.value (plusDataKit X (routeBlocks X) (routeBanks X)).R.letterDim
          (plusDataKit X (routeBlocks X) (routeBanks X)).R.signatureMat e' →
        Expr.value (plusPTData X (routeTyping X) (concExtra X)).dim (plusPTData X (routeTyping X) (concExtra X)).mat e =
          Expr.value (plusPTData X (routeTyping X) (concExtra X)).dim (plusPTData X (routeTyping X) (concExtra X)).mat e')
    (hlift : ∀ v v', keyVarMap (psT := t.ps) 𝐤𝐓 𝐤𝐃ₛ v = some v' →
      (Expr.coordCoupon tD.E (tD.ps.get v)).isSome →
      coordLift (𝐓𝐋𝐔).σ 1 tD.E (tD.ps.get v) = coordLift (𝐓𝐋𝐔).σ 1 t.E (t.ps.get v') ∨
      ((∀ (z : plusTextTupleOf t.hE)
          (cz : Fin t.ps.length → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))),
          plusLiftedTable (runWs X Cp r) t.hE z ≠ 0 → PlusNames (runWs X Cp r) t.hE z cz → cz v' = 𝐜₁) ∧
        (∀ (y : plusTextTupleOf tD.hE)
          (cz' : Fin tD.ps.length → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))),
          plusLiftedTable (runWs X Cp r) tD.hE y ≠ 0 → PlusNames (runWs X Cp r) tD.hE y cz' → cz' v = 𝐜₁)))
    :
    (plusRunBridge' (plusSeamCands X) 𝐫𝐓 𝐫𝐃 root t tD 𝐟𝐢𝐥𝐥 (fun _ => True)).E1 words := by
  have hF := runRecordFacts H h
  have hND : (r.below (r.exprs.length + 1) root).Nodup := hF.rootEq ▸ hF.belowNodup
  have hK := keyRootOK'_instance (plusSeamCands X) root t tD hroot 𝐟𝐢𝐥𝐥 (fun _ => True) hF.backward hF.belowNodup hND
    (rotOne_of_fill (plusSeamCands X) root t tD hroot 𝐟𝐢𝐥𝐥 (fun _ => True)
      (rotFill_plusFillTuple (plusSeamCands X) root tD hroot (Z := plusTextTupleOf t.hE) (fun _ _ => some 𝐜₁)
        (fun _ => s₁) (fun _ _ _ _ _ => rfl))) hlift
  exact plusRunBridge'_e1_root' H h t tD hroot s₁ words hval (rotRegroup_run H h)
    (fun i tR tL j k hi => rotStart_hchain (plusPTData X (routeTyping X) (concExtra X)) 𝐜₁ (plusSeamCands X)
      (recordKit_fold X).trW_nil (recordKit_fold X).trW_append (plusCatalogue_bankClosed X (routeBlocks X) (routeBanks X))
      seamCtrA seamCtrI (rotSideHyps_plus X 𝐊 r hi))
    hlift (fun y hy => ⟨fun _ => s₁, plusNames_keyPull H h t tD hroot hK y hy (fun _ => s₁)⟩)

set_option maxHeartbeats 8000000 in
/-- **E1 for the bridge from the expansion to the disc of the root with the seams** (Lemma 14.36, with Lemma 14.43), at
the closed record of an outcome of the run (`plusRunBridge'_e1_run`), the values of the data of the expansion being
those of the datum (`plusRotSide_val`), with the lifts at the keyed local tensors (`hlift`). -/
theorem plusRunBridge'_e1_plus {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' (plusSeamCands X) root)
    (s₁ : Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth) (words : List GroupWordNode)
    (hlift : ∀ v v', keyVarMap (psT := t.ps) 𝐤𝐓 𝐤𝐃ₛ v = some v' →
      (Expr.coordCoupon tD.E (tD.ps.get v)).isSome →
      coordLift (𝐓𝐋𝐔).σ 1 tD.E (tD.ps.get v) = coordLift (𝐓𝐋𝐔).σ 1 t.E (t.ps.get v') ∨
      ((∀ (z : plusTextTupleOf t.hE)
          (cz : Fin t.ps.length → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))),
          plusLiftedTable (runWs X Cp r) t.hE z ≠ 0 → PlusNames (runWs X Cp r) t.hE z cz → cz v' = 𝐜₁) ∧
        (∀ (y : plusTextTupleOf tD.hE)
          (cz' : Fin tD.ps.length → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))),
          plusLiftedTable (runWs X Cp r) tD.hE y ≠ 0 → PlusNames (runWs X Cp r) tD.hE y cz' → cz' v = 𝐜₁)))
    :
    (plusRunBridge' (plusSeamCands X) 𝐫𝐓 𝐫𝐃 root t tD 𝐟𝐢𝐥𝐥 (fun _ => True)).E1 words :=
  plusRunBridge'_e1_run H h t tD hroot s₁ words (plusRotSide_val X (routeBlocks X) (routeBanks X)) hlift

end SymPlGH.Paper.Section14Record
