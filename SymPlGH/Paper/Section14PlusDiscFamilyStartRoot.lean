module

public import SymPlGH.Paper.Section14PlusDiscFamilyStartOn
public import SymPlGH.Paper.Section14PlusRotSeamDLeaves
public import SymPlGH.Paper.Section14CompositeRotationDiscSeamClosed

/-!
# A closed disc with one start at every outcome (Lemma 14.36)

At every outcome the disc of the root is closed, satisfies both reader conditions without summation, and has a unique
start on every run of its text with seams (`plusDiscText_starts`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

section Route

open SymPlGH.Paper.WalkTransport
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}
open SymPlGH.Paper.Section14RecordKit

set_option quotPrecheck false
set_option hygiene false


local notation "𝐂" => concreteCat X
local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X
local notation "𝐔" => plusRD X (𝐑) (𝐞𝐱)
local notation "𝐖" => (𝐂).plusProgram r.program
local notation "𝐗" => plusX X (𝐑) (𝐞𝐱)
local notation "𝐬𝐦" => plusSm X (𝐑) (𝐞𝐱)

local notation "𝐊" => recordKit X Cp.tagPeriod
local notation "𝐥" => Record.discLeg (𝐂) (𝐊) r
local notation "𝐛" => plusSeamCands X
local notation "𝐃" => flatten (𝐂) r.program (Disc.term (plusKinds (𝐂) r.program) t.Δ)
local notation "𝐯" => ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey

set_option maxHeartbeats 4000000 in
/-- A closed disc at each outcome, with both unsummed reader conditions
and a unique start on the text with seams. -/
theorem plusDiscText_starts {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) :
    ∃ t : PlusDiscText X Cp r, t.IsRoot' (𝐛) root ∧ PlusOneStart X (runWs X Cp r) (𝐃) ∧
      (∀ o a, (o, CExpr.read a) ∈ leavesFrom (𝐃) 0 → 𝐬𝐦 a = false) ∧
      ∀ o ls, (o, CExpr.select ls) ∈ leavesFrom (𝐃) 0 → ∀ a ∈ ls, 𝐬𝐦 a = false := by
  obtain ⟨Δ, hd, E, ps, hE⟩ := discAt'_root_closed H h
  let t : PlusDiscText X Cp r := ⟨Δ, E, ps, hE⟩
  have hrot := rotDiscKeysS_ok' (𝐂) (𝐊) r (𝐛)
  have ht : t.IsRoot' (𝐛) root := hd
  exact ⟨t, ht, plusOneStart_disc' H h t ht hrot, disc_start_reads t ht hrot⟩

end Route
end SymPlGH.Paper.Section14Composite
