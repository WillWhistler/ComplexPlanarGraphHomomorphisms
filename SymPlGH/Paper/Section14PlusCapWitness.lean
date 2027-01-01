module

public import SymPlGH.Paper.Section14PlusCapIndex
public import SymPlGH.Paper.Section14PlusC1CapReach
public import SymPlGH.Paper.Section14PlusC1TurnIdx
public import SymPlGH.Paper.Section14PlusHidTurnWitOnName

/-! # A cap letter witnesses the coordinate of its disc image -/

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

/-- The T-side index printed by the carrier search witnesses any disc turn
carried by the image of the selected cap letter. -/
theorem c1Cap_witOnN {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r)
    (Z : plusTextTupleOf t.hE → Prop) (lm : ℕ × ℕ → ℕ × ℕ)
    {ℓ : ℕ × ℕ} {w : ℕ} {b : Bool} {a : Letter}
    (hcap : (ℓ.1, CExpr.cap (w,b)) ∈ leavesFrom (𝐜𝐭) 0) (hw : w < (𝐂).n0 r.program)
    (ha : (portWordAt (𝐰) (w,b))[ℓ.2]? = some a) (hcol : 𝐂.isColour a = false)
    {m jD : ℕ} (hm : (𝐰𝐜𝐃)[m]? = some jD)
    (hcar : (lm ℓ, m) ∈ turnLetters (𝐗) (𝐰) (𝐜𝐮) plusTabTurns (𝐜𝐃) 0 0) :
    let mT := (c1TiP X S).run (x, ℓ)
    mT < (𝐰𝐜).length ∧ (ℓ,mT) ∈ (𝐓𝐬) ∧ PlusTurnWitOnN X t tD Z lm jD mT := by
  rw [c1TiP_run X S h]
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hm
  obtain ⟨hrun,hreach⟩ := c1TurnCap_lab_reach X S h (ℓ := ℓ) hcap hw ha hcol
  obtain ⟨ht,hc⟩ := c1Cap_turn_leaf X t.hE (ℓ := ℓ) hcap (List.getElem?_eq_some_iff.mp ha).choose
  exact ⟨ht, hc, m, hlt, heq, ℓ, hrun, ht, hc, hcar, fun _ _ => hreach _⟩

/-- A cap in the disc read at its k-th reader gives the concrete coordinate
carried by the source letter. -/
theorem c1Cap_witOnN_at {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r)
    (Z : plusTextTupleOf t.hE → Prop) (lm : ℕ × ℕ → ℕ × ℕ)
    {ℓ : ℕ × ℕ} {w : ℕ} {b : Bool} {a : Letter}
    (hcap : (ℓ.1, CExpr.cap (w,b)) ∈ leavesFrom (𝐜𝐭) 0) (hw : w < (𝐂).n0 r.program)
    (ha : (portWordAt (𝐰) (w,b))[ℓ.2]? = some a) (hcol : 𝐂.isColour a = false)
    {p : List Step} {qp : ℕ × Bool} {k : ℕ} {s : Bool}
    (hp : compressedSub (𝐜𝐃) p = some (.cap qp))
    (hy : (runSrc (𝐰) (CExpr.cap qp : CExpr (plusRD X (routeTyping X) (concExtra X)).signature)
      (compressedBase (𝐜𝐃) p 0))[k]? = some (lm ℓ,s)) :
    let mT := (c1TiP X S).run (x, ℓ)
    mT < (𝐰𝐜).length ∧ (ℓ,mT) ∈ (𝐓𝐬) ∧
      PlusTurnWitOnN X t tD Z lm (offAt tD.E p + (3*k+3)) mT := by
  obtain ⟨hm, hcar⟩ := c1Cap_turn_coord X tD.hE hp hy
  exact c1Cap_witOnN X S h t tD Z lm (ℓ := ℓ) hcap hw ha hcol hm hcar


end SymPlGH.Paper.Section14Record
