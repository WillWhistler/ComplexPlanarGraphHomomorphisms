module

public import SymPlGH.Paper.Section14PlusCapNode
public import SymPlGH.Paper.Section14PlusCapWitness
public import SymPlGH.Paper.Section14PlusKeyCapBound
public import SymPlGH.Paper.Section14PlusC1CupOutcome

/-! # A letter of a cap at a seat of a closing witnesses either leg of the pairing -/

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

set_option maxHeartbeats 4000000

/-- The cap premise of the key and the turn-index premises for the decoder. -/
def C1CapResult (x : Input D) {r : Record} (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r)
    (Z : plusTextTupleOf t.hE → Prop) (lm : ℕ × ℕ → ℕ × ℕ) (ℓ : ℕ × ℕ) (jD : ℕ) : Prop :=
  (∃ w b a, (ℓ.1, CExpr.cap (w,b)) ∈ leavesFrom (𝐜𝐭) 0 ∧ w < 𝐂.n0 r.program ∧
    (portWordAt (𝐰) (w,b))[ℓ.2]? = some a ∧ 𝐂.isColour a = false) ∧
  let mT := (c1TiP X S).run (x, ℓ)
  mT < (𝐰𝐜).length ∧ (ℓ,mT) ∈ (𝐓𝐬) ∧ PlusTurnWitOnN X t tD Z lm jD mT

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
local notation "𝐨𝐜" => Record.childOff 𝐂 𝐊 r i [Step.compR, Step.tens_r, Step.tens_l] o
local notation "𝐪" => ((concreteCat X).flatAddr r.program p, true)

/-- At a seat of a closing the actual cap of the expansion supplies all reader
witnesses at one path of the disc, in both orientations. -/
theorem c1Cap_close_run {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (Z : plusTextTupleOf t.hE → Prop)
    (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    {i o a n p : ℕ} (hw : WrapNodeAt 𝐂 𝐊 r i o) (he : r.exprs[i]? = some (.close a n p))
    {Pth : List Step} {F : Disc Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : Record.DLinkDisc 𝐂 𝐊 r 𝐋 (plusSeamCands X) 𝐄𝐱 tD.Δ i o Pth F σ E') :
    ∃ PD : List Step, ∀ k y,
      (runSrc (𝐰) (CExpr.cap 𝐪 : CExpr (𝐔).signature) 𝐨𝐜)[k]? = some y →
      compressedSub (𝐜𝐃) PD = some (CExpr.cap 𝐪) ∧
        C1CapResult X H.concrete x t tD Z (𝐌) y.1 (offAt tD.E PD + (3*k+3)) := by
  obtain ⟨c, hc⟩ := c1_plusAt_root H h
  have hs : (r.plusAt 𝐂 (rleg) 𝐊 r.rootNode).isSome := by rw [hc]; rfl
  have hsi : (r.plusAt 𝐂 (rleg) 𝐊 i).isSome := by
    obtain ⟨_, hc, -⟩ := hw
    rw [hc]; rfl
  obtain ⟨-, cd, hcd, -⟩ := Record.xAt_close_cd hw he
  obtain ⟨PD, hPD⟩ := Record.letterMapD'_closeCap_run X H h rotateM closeM detachedM hs he hsi hcd hlink
  refine ⟨PD, fun k y hy => ?_⟩
  obtain ⟨hp, hd⟩ := hPD k y hy
  obtain ⟨ho, hlt, -⟩ := runSrc_cap_at 𝐂 r.program 𝐪 𝐨𝐜 0 k y hy
  have hcap : (y.1.1, CExpr.cap 𝐪) ∈ leavesFrom (𝐜𝐭) 0 := by
    rw [ho]
    exact Record.c1Cap_close_leaf hw he
  have ha := List.getElem?_eq_getElem hlt
  obtain ⟨hbound,hcol⟩ := c1Cap_close_bound X H h he ha
  exact ⟨hp, ⟨_, _, _, hcap, hbound, ha, hcol⟩,
    c1Cap_witOnN_at X H.concrete h t tD Z (𝐌) (ℓ := y.1) hcap hbound ha hcol hp hd⟩


end SymPlGH.Paper.Section14Record
