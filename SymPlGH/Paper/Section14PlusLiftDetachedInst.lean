module

public import SymPlGH.Paper.Section14PlusLiftDetachedNode
public import SymPlGH.Paper.Section14PlusLiftRootLift
public import SymPlGH.Paper.Section14PlusRootSimFacts
public import SymPlGH.Paper.Section14PlusRootSimRotKeys
public import SymPlGH.Paper.Section14RecordTableLedgerEntriesLifts
public import SymPlGH.Paper.Section14RecordPlusEntryIslandEqForced
public import SymPlGH.Paper.Section14RecordPlusEntryEvalTable

/-!
# The keyed local tensors of the detached trees of a record at corresponding lifts (proof of Lemma 14.36)

At the concrete catalogue, at every detached tree of a record whose hypotheses of the value hold, the parts of the
node in the family with seams have their keyed local tensors at the lifts of the expansion (`liftParts_detached_instance`):
the colours have permutation one and the equality tensor of two legs is natural at every lift.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames SymPlGH.Evaluation.Summation SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute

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

local notation "𝐂𝐚𝐭" => concreteCat X
local notation "𝐊𝐢𝐭" => recordKit X Cp.tagPeriod
local notation "𝐤𝐓" => Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod)
  (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) r
local notation "𝐤𝐃" => Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r
  (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
    (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐋𝐍" => RouteLiftNat (plusCore X (routeTyping X) (concExtra X)) (plusTD X (routeTyping X) (concExtra X))
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)
  (plusTD_laws X (routeTyping X) (concExtra X)) (plusTwist X (routeTyping X) (concExtra X))
local notation "𝐥𝐓" => (concreteCat X).stdLegS r.program (Record.fwdOut (concreteCat X) (recordKit X Cp.tagPeriod) r)
  (Record.runStarts (concreteCat X) (recordKit X Cp.tagPeriod) r)
local notation "𝐥𝐃" => Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r
local notation "𝐫𝐃" => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
  (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI
local notation "𝐞𝐓" => fun j => ((concreteCat X).plusFrom r.program 𝐥𝐓 (recordKit X Cp.tagPeriod)
  (r.exprLegs (recordKit X Cp.tagPeriod)) 0 [] r.exprs).getD j none
local notation "𝐞𝐊" => fun j => (textKeysFrom (concreteCat X) r.program 𝐥𝐓 (recordKit X Cp.tagPeriod)
  (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) 0 [] r.exprs).getD j []
local notation "𝐩𝐃" => Record.partsEnv' (concreteCat X) (recordKit X Cp.tagPeriod) cands r
local notation "𝐞𝐃" => fun j => (discKeysFrom (concreteCat X) r.program 𝐥𝐃 (recordKit X Cp.tagPeriod)
  (r.exprLegs (recordKit X Cp.tagPeriod)) 𝐫𝐃 (Record.partsEnv' (concreteCat X) (recordKit X Cp.tagPeriod) cands r) 0 []
    r.exprs).getD j ⟨[], [], []⟩

/-- **The keyed local tensors of the detached trees of a record at corresponding lifts**: at a detached tree of a
record with the hypotheses of the value, the parts of the node in the family with seams have their keyed local tensors
at the lifts of the expansion. -/
theorem liftParts_detached_instance (cands : Bool → List Letter) {r : Record} {dimE : ℕ → ℕ} {wk : ℕ → Word}
    {m : ℕ} (H : ValueHyps (concreteCat X) dimE (recordKit X Cp.tagPeriod) wk m 𝐥𝐃 r) :
    ∀ u t w, r.exprs[u]? = some (.detached t w) →
      LiftParts 𝐂𝐚𝐭 r.program (plusX X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔).σ (fun _ => False) 𝐋𝐍
        ((𝐞𝐓) u) ((𝐞𝐊) u) (𝐩𝐃 u) ((𝐞𝐃) u) := fun _ _ _ hu =>
  liftParts_detached_at (Cat := 𝐂𝐚𝐭) (K := 𝐊𝐢𝐭) (r := r) (cands := cands) (σ := (𝐓𝐋𝐔).σ) (F := fun _ => False)
    (Nt := 𝐋𝐍) H.back H.below H.pieces.pws H.pieces.wl
    (fun s => plusSigma_colour X (routeTyping X) (concExtra X) s false)
    (fun s _ hk => kitEqTwo_liftNatural X (routeBlocks X) (routeBanks X) s hk) hu

end SymPlGH.Paper.Section14Record
