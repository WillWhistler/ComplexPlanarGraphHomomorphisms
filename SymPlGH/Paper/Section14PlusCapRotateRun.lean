module

public import SymPlGH.Paper.Section14PlusCapRun
public import SymPlGH.Paper.Section14PlusCapGroupIndex

/-! # Both legs of a rotation read one actual T-side cap letter -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs
open SymPlGH.Record.Direct.CompileProg (NB)
open SymPlGH.Record.Direct.CoreProg (entProgram entProgram_run mapWithProgram mapWithProgram_run idxOfProgram
  idxOfProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC getDP getDP_run)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)

set_option quotPrecheck false
set_option hygiene false

/-- The catalogue of the expansion. -/
local notation "𝐂" => concreteCat X
/-- The kit of the records. -/
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The turn coordinates of the text. -/
local notation "𝐰𝐜" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (runText X Cp r)
/-- The genuine cups of the letters. -/
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
/-- The typed datum. -/
local notation "𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The fixed slots of the expansion. -/
local notation "𝐒𝐥" => ((𝐃).sortFrame (le_refl _) Finset.univ).Slot
/-- The expansion. -/
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
/-- The word program of the record. -/
local notation "𝐰" => runWs X Cp r
/-- The text of the record. -/
local notation "𝐜𝐭" => runText X Cp r
/-- The letters carrying the turn coordinates of the text. -/
local notation "𝐓𝐬" => turnLetters (𝐗) (𝐰) (𝐜𝐮) plusTabTurns (𝐜𝐭) 0 0
/-- The flattened term of the disc of a closed text of a disc. -/
local notation "𝐜𝐃" => flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))
/-- The turn coordinates of the closed text of the disc. -/
local notation "𝐰𝐜𝐃" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (𝐜𝐃)

set_option maxHeartbeats 580000

local notation "𝐋" => Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r
/-- The legs of the expansion. -/
local notation "rleg" => (concreteCat X).stdLegS r.program (Record.fwdOut (concreteCat X) (recordKit X Cp.tagPeriod) r)
  (Record.runStarts (concreteCat X) (recordKit X Cp.tagPeriod) r)
/-- The entries of the nodes read at their own. -/
local notation "𝐄𝐱" => Record.c1Ext (concreteCat X) (recordKit X Cp.tagPeriod) r
  (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (plusSeamCands X)
/-- The map of the entries of the nodes read at their own. -/
local notation "𝐌𝐱" => extMapAll rotateM closeM detachedM
local notation "𝐌" => Record.letterMapD' 𝐂 𝐊 r 𝐋 (plusSeamCands X) 𝐄𝐱 𝐌𝐱 𝐜𝐃
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐨𝐫" => Record.childOff 𝐂 𝐊 r i [Step.compR, Step.compR, Step.tens_l] o
local notation "𝐏" => (concreteCat X).ports r.program c₁
local notation "𝐘" => (concreteCat X).pws r.program ps
local notation "𝐪𝐬" => Section14Composite.leafPorts 𝐂 r.program (𝐘)

theorem c1Cap_result_both {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root))
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (Z : plusTextTupleOf t.hE → Prop)
    (lm : ℕ × ℕ → ℕ × ℕ) {ℓ : ℕ × ℕ}
    (hvalid : ∃ w b a, (ℓ.1, CExpr.cap (w,b)) ∈ leavesFrom (𝐜𝐭) 0 ∧ w < 𝐂.n0 r.program ∧
      (portWordAt (𝐰) (w,b))[ℓ.2]? = some a ∧ 𝐂.isColour a = false)
    {PD : List Step} {Y : Word} (hY : 𝐂.Listed Y) {j : ℕ} (hj : j < Y.length)
    (hp : compressedSub (𝐜𝐃) PD = some (𝐂.capPorts r.program (Section14Composite.leafPorts 𝐂 r.program Y)))
    (hm : lm ℓ = (compressedBase (𝐜𝐃) PD 0 + capSlotBase 𝐂 r.program
      (Section14Composite.leafPorts 𝐂 r.program Y) j, 0)) :
    let v := offAt tD.E (PD ++ rotCapPath Y j)
    C1CapResult X S x t tD Z lm ℓ (v + 3) ∧ C1CapResult X S x t tD Z lm ℓ (v + 6) := by
  obtain ⟨w,b,a,hcap,hw,ha,hcol⟩ := hvalid
  obtain ⟨hc₁,hc₂,ht₁,ht₂⟩ := c1Cap_group_turn_coord X (wsr := r.program) (Y := Y) (p := PD) (j := j)
    tD.hE hY hp hj
  rw [← hm] at ht₁ ht₂
  exact ⟨⟨⟨w,b,a,hcap,hw,ha,hcol⟩, c1Cap_witOnN X S h t tD Z lm (ℓ := ℓ) hcap hw ha hcol hc₁ ht₁⟩,
    ⟨⟨w,b,a,hcap,hw,ha,hcol⟩, c1Cap_witOnN X S h t tD Z lm (ℓ := ℓ) hcap hw ha hcol hc₂ ht₂⟩⟩

/-- A grouped cap at an arbitrary text position with the prescribed disc image. -/
theorem c1Cap_group_result {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (Z : plusTextTupleOf t.hE → Prop)
    (lm : ℕ × ℕ → ℕ × ℕ) {ps : List (ℕ × Bool)} {oc : ℕ}
    (hs : SitsAt 𝐂 r.program (Record.plusD 𝐂 𝐊 r) (𝐂.capPorts r.program ps) oc)
    (hb : ∀ {m j : ℕ} {qp : ℕ × Bool} {z : Letter},
      (m, CExpr.cap qp) ∈ leavesFrom (𝐂.capPorts r.program ps) oc →
      (portWordAt (𝐰) qp)[j]? = some z → qp.1 < 𝐂.n0 r.program ∧ 𝐂.isColour z = false)
    {PD : List Step} {j : ℕ} (hj : j < (𝐘).length)
    (hmap : ∀ y, capGroupIndex (portLens (𝐰) ps) oc y = some j →
      compressedSub (𝐜𝐃) PD = some (𝐂.capPorts r.program 𝐪𝐬) ∧
      lm y = (compressedBase (𝐜𝐃) PD 0 + capSlotBase 𝐂 r.program 𝐪𝐬 j, 0)) :
    let ℓ := c1CapGroupLetter 𝐂 r.program ps oc j
    let v := offAt tD.E (PD ++ rotCapPath (𝐘) j)
    compressedSub (𝐜𝐃) PD = some (𝐂.capPorts r.program 𝐪𝐬) ∧
      C1CapResult X H.concrete x t tD Z lm ℓ (v + 3) ∧ C1CapResult X H.concrete x t tD Z lm ℓ (v + 6) := by
  let ℓ := c1CapGroupLetter 𝐂 r.program ps oc j
  obtain ⟨hg, ⟨w,b⟩, a, hleaf, ha, -⟩ := c1Cap_group_leaf 𝐂 r.program ps oc j hj
  obtain ⟨hw, hcol⟩ := hb hleaf ha
  have hcap : (ℓ.1, CExpr.cap (w,b)) ∈ leavesFrom (𝐜𝐭) 0 := hs.2.1 _ hleaf
  obtain ⟨hp, hm⟩ := hmap ℓ hg
  have hY := pws_listedW 𝐂 r.program (runRecordFacts H h).wordsListed ps
  exact ⟨hp, c1Cap_result_both X H.concrete h t tD Z lm (ℓ := ℓ)
    ⟨w,b,a,hcap,hw,ha,hcol⟩ hY hj hp hm⟩

/-- The two reader coordinates of every rotated letter at the seat. -/
theorem c1Cap_rotate_run {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (Z : plusTextTupleOf t.hE → Prop)
    (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    {i o a k : ℕ} {c₁ c₂ : List Item}
    (hw : WrapNodeAt 𝐂 𝐊 r i o) (he : r.exprs[i]? = some (.rotate a k))
    (hc : (r.exprLegs 𝐊 a).bind (fun la => splitItems r.program k la.2) = some (c₁,c₂))
    {Pth : List Step} {F : Disc Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : Record.DLinkDisc 𝐂 𝐊 r 𝐋 (plusSeamCands X) 𝐄𝐱 tD.Δ i o Pth F σ E') :
    ∃ PD : List Step, ∀ j < (discLetters 𝐂 r.program c₁).length,
      let ℓ := c1CapGroupLetter 𝐂 r.program 𝐏 𝐨𝐫 j
      let v := offAt tD.E (PD ++ rotCapPath (discLetters 𝐂 r.program c₁) j)
      compressedSub (𝐜𝐃) PD = some (𝐂.capPorts r.program
        (Section14Composite.leafPorts 𝐂 r.program (discLetters 𝐂 r.program c₁))) ∧
        C1CapResult X H.concrete x t tD Z (𝐌) ℓ (v + 3) ∧ C1CapResult X H.concrete x t tD Z (𝐌) ℓ (v + 6) := by
  obtain ⟨c, hcx⟩ := c1_plusAt_root H h
  have hs : (r.plusAt 𝐂 (rleg) 𝐊 r.rootNode).isSome := by rw [hcx]; rfl
  have hsi : (r.plusAt 𝐂 (rleg) 𝐊 i).isSome := by
    obtain ⟨_, hc, -⟩ := hw
    rw [hc]; rfl
  obtain ⟨PD, hPD⟩ := Record.letterMapD'_rotateCap_run X H h rotateM closeM detachedM hs he hsi hc hlink
  exact ⟨PD, fun j hj => c1Cap_group_result X H h t tD Z (𝐌) (Record.c1Cap_rotate_sits hw he hc)
    (fun hl hv => c1Cap_rotate_bound X H h he hc hl hv) (PD := PD) (j := j) hj (fun y => hPD y j)⟩


end SymPlGH.Paper.Section14Record
