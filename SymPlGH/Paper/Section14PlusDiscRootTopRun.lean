module

public import SymPlGH.Paper.Section14PlusDiscFamilyVarLiftKeys
public import SymPlGH.Paper.Section14PlusRootInputPair
public import SymPlGH.Paper.Section14PlusTextDiscHrel
public import SymPlGH.Paper.Section14PlusDiscVarKappa
public import SymPlGH.Paper.Section14PlusRotOneCodes
public import SymPlGH.Paper.Section14PlusDiscFamilyLabPin
public import SymPlGH.Paper.Section14PlusRunRecordFacts

/-!
# The top labels of the maps of rotated forms at the pair of tuples of the bridge (Section 14.10, Lemma 14.47)

At the closed record of an outcome of the run, with the disc of its root a closed text of a disc, the slots of the
chosen blocks with the code of `1` (`plusFillTuple`) and a tuple `zT` of `Inv` of the expansion, the tuple of the disc
read off `zT` through the keys names its codes (`plusNames_fillBridge`), and the labels of the variables keyed as local
tensors of maps of rotated forms are the list `1`; so the top labels of the maps of rotated forms hold at the codes of
that tuple (`rotTopLabels_bridge_run`), in particular at the admissible pairs of codes on `Inv`
(`rotTopLabels_admInv_run`).

* `plusNames_fillBridge`: the tuple of the disc read off a tuple of `Inv` names the codes `plusCodes`;
* `rotTopLabels_bridge_run`: **the top labels of the maps of rotated forms at the codes of the tuple of the bridge**;
* `rotTopLabels_admInv_run`: the same at the admissible pairs of codes on `Inv`.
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

/-- The keys of the expansion of the record. -/
local notation "𝐤𝐓" => Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod)
  (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) r
/-- The keys of the maps of rotated forms in the disc with the seams. -/
local notation "𝐫𝐃" => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
  (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI
/-- The keys of the disc of the node `root` of the family with the seams. -/
local notation "𝐤𝐃" => Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r 𝐫𝐃 root
/-- The keys of the disc of the root of the record in the family with the seams. -/
local notation "𝐤𝐃₀" => Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r 𝐫𝐃 r.rootNode
/-- The typed datum. -/
local notation "𝐃𝐓" => plusTDatum X (routeTyping X) (concExtra X)
/-- The word program of the record. -/
local notation "𝐰" => runWs X Cp r
/-- The slots of the chosen blocks with the code of `1`. -/
local notation "𝐟𝐢𝐥𝐥" => fun _ : plusTextTupleOf t.hE => plusFillTuple tD.hE (fun _ => some (textLabelCode (𝐃𝐓) 1)) s₁
/-- The catalogue of the expansion. -/
local notation "𝐂" => concreteCat X
/-- The kit of the records. -/
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The legs of the discs. -/
local notation "𝐋" => Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r
/-- The kinds of the pieces. -/
local notation "𝐊𝐝" => plusKinds (concreteCat X) r.program

set_option maxHeartbeats 4000000 in
/-- **The tuple of the disc read off a tuple of `Inv` of the expansion names the codes `plusCodes`**, for the bridge
read through the keys with the slots of the chosen blocks with the code of `1`. -/
theorem plusNames_fillBridge (cands : Bool → List Letter) {r : Record} (root : ℕ) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' cands root) (s₁ : Fin (𝐃𝐓).slotWidth)
    (ok : plusTextTupleOf t.hE → Prop) (words : List GroupWordNode) (zT : plusTextTupleOf t.hE)
    (hz : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (𝐰) t.hE words zT) :
    PlusNames (𝐰) tD.hE ((keyBridgeL t.hE tD.hE 𝐤𝐓 𝐤𝐃 𝐟𝐢𝐥𝐥 ok).tuple zT)
      (plusCodes (𝐰) tD.hE ((keyBridgeL t.hE tD.hE 𝐤𝐓 𝐤𝐃 𝐟𝐢𝐥𝐥 ok).tuple zT)) := by
  have hlab := plusRunBridge'_labMaps cands
    (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) 𝐫𝐃 root t tD 𝐟𝐢𝐥𝐥 ok
    (keyedPair_root cands root t tD hroot) (fun _ _ _ v _ => plusFillTuple_blocks tD.hE _ s₁ v)
  obtain ⟨cz', hcz', -⟩ := hlab zT (plusCodes (𝐰) t.hE zT)
    ((plusLab_eq_some_iff (𝐰) t.hE zT _).mpr (plusCodes_names (words := words) hz))
  exact plusCodes_names_lab hcz'

set_option maxHeartbeats 4000000 in
/-- **The top labels of the maps of rotated forms at the codes of the tuple of the bridge** (the input `htop` of
`letterStepSimOnS_run`, Lemma 14.47): at the closed record of an outcome of the run, for the bridge from the expansion
to the disc of the root with the seams read through the keys with the slots of the chosen blocks with the code of `1`,
at the codes of the tuple of the disc read off a tuple `zT` of `Inv` of the expansion. -/
theorem rotTopLabels_bridge_run {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' (plusSeamCands X) root) (s₁ : Fin (𝐃𝐓).slotWidth)
    (ok : plusTextTupleOf t.hE → Prop) (words : List GroupWordNode) (zT : plusTextTupleOf t.hE)
    (hz : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (𝐰) t.hE words zT) :
    ∀ {i tR tL j k : ℕ} {dJ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
      {oR oL : Option (Section14Composite.RotSide (plusDataKit X (routeBlocks X) (routeBanks X)))}
      {ss : List (Option (Section14Composite.RotSide (plusDataKit X (routeBlocks X) (routeBanks X))) ×
        Option (Section14Composite.RotSide (plusDataKit X (routeBlocks X) (routeBanks X))))}
      {c₁ c₂ : List Item}, r.exprs[i]? = some (.rotMap tR tL j k) → j < i →
      (Record.partsAt' 𝐂 𝐋 (plusSeamCands X) 𝐊 r j).disc = some dJ →
      (Record.partsAt' 𝐂 𝐋 (plusSeamCands X) 𝐊 r i).disc = some (rotDisc' 𝐂 r.program oR oL ss c₁ c₂ dJ) →
      ∀ w, KeysAt 𝐤𝐃₀ w ((Record.keyPartsAt 𝐂 𝐊 (plusSeamCands X) r 𝐫𝐃) i).disc →
        let M := flatten 𝐂 r.program ((rotMidDisc 𝐂 r.program oR oL ss (rotPorts 𝐂 r.program c₁) dJ).term 𝐊𝐝)
        RotTopLabels (textLabelCode (𝐃𝐓)) M.varKinds
          (List.ofFn (plusCodes (𝐰) tD.hE
            ((plusRunBridge' (plusSeamCands X) (rotTextKeys (concreteCat X) r.program
              (r.exprLegs (recordKit X Cp.tagPeriod))) 𝐫𝐃 root t tD 𝐟𝐢𝐥𝐥 ok).tuple zT)))
          w (nVars M - nVars (flatten 𝐂 r.program (dJ.term 𝐊𝐝))) := by
  have hF := runRecordFacts H h
  have hrt : r.rootNode = root := hF.rootEq
  subst hrt
  intro i tR tL j k dJ oR oL ss c₁ c₂ he hj hJ hΔ w hks
  exact rotTopLabels_root_keys (plusSeamCands X) t tD hroot 𝐟𝐢𝐥𝐥 ok
    (rotFill_plusFillTuple (plusSeamCands X) r.rootNode tD hroot
      (fun _ _ => some (textLabelCode (𝐃𝐓) 1)) (fun _ => s₁) (fun _ _ _ _ _ => rfl))
    zT _ (plusNames_fillBridge (plusSeamCands X) r.rootNode t tD hroot s₁ ok words zT hz)
    he hj hJ hΔ w hks

set_option maxHeartbeats 4000000 in
/-- **The top labels of the maps of rotated forms at the admissible pairs of codes on `Inv`** (the input `htop` of
`letterStepSimOnS_run` at the pairs `plusAdmInv` of `Record.TotalA`, Lemma 14.47), for the bridge read through the keys
with the slots of the chosen blocks with the code of `1`. -/
theorem rotTopLabels_admInv_run {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' (plusSeamCands X) root) (s₁ : Fin (𝐃𝐓).slotWidth)
    (ok : plusTextTupleOf t.hE → Prop) (words : List GroupWordNode)
    {yD yT : List (Fin (textLabelCount (𝐃𝐓)))}
    (hA : plusAdmInv X words (plusRunBridge' (plusSeamCands X) (rotTextKeys (concreteCat X) r.program
      (r.exprLegs (recordKit X Cp.tagPeriod))) 𝐫𝐃 root t tD 𝐟𝐢𝐥𝐥 ok) yD yT) :
    ∀ {i tR tL j k : ℕ} {dJ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
      {oR oL : Option (Section14Composite.RotSide (plusDataKit X (routeBlocks X) (routeBanks X)))}
      {ss : List (Option (Section14Composite.RotSide (plusDataKit X (routeBlocks X) (routeBanks X))) ×
        Option (Section14Composite.RotSide (plusDataKit X (routeBlocks X) (routeBanks X))))}
      {c₁ c₂ : List Item}, r.exprs[i]? = some (.rotMap tR tL j k) → j < i →
      (Record.partsAt' 𝐂 𝐋 (plusSeamCands X) 𝐊 r j).disc = some dJ →
      (Record.partsAt' 𝐂 𝐋 (plusSeamCands X) 𝐊 r i).disc = some (rotDisc' 𝐂 r.program oR oL ss c₁ c₂ dJ) →
      ∀ w, KeysAt 𝐤𝐃₀ w ((Record.keyPartsAt 𝐂 𝐊 (plusSeamCands X) r 𝐫𝐃) i).disc →
        let M := flatten 𝐂 r.program ((rotMidDisc 𝐂 r.program oR oL ss (rotPorts 𝐂 r.program c₁) dJ).term 𝐊𝐝)
        RotTopLabels (textLabelCode (𝐃𝐓)) M.varKinds yD w (nVars M - nVars (flatten 𝐂 r.program (dJ.term 𝐊𝐝))) := by
  obtain ⟨zT, hz, rfl, -⟩ := hA
  exact rotTopLabels_bridge_run H h t tD hroot s₁ ok words zT hz

end SymPlGH.Paper.Section14Record
