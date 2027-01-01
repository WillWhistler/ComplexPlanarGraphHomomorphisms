module

public import SymPlGH.Paper.Section14PlusDiscFamilyStartReads
public import SymPlGH.Paper.Section14PlusDiscFamilyStartHolds
public import SymPlGH.Paper.Section14PlusDiscFamilyStartRotPositive
public import SymPlGH.Paper.Section14PlusDiscFamilyStartTables

/-!
# A unique start on every run of the root with seams (Lemma 14.36)

Every run of the flattened text of the root with seams has a unique start at its variable, for every choice of the
inner labels (`plusOneStart_disc'`).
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
/-- Every run on the flattened text of the root with seams has a unique start
at its variable, independently of all the chosen inner labels. -/
theorem plusOneStart_disc' {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (t : PlusDiscText X Cp r) (hΔ : t.IsRoot' (𝐛) root) {rotD : 𝐯}
    (hrot : RotDiscLeavesOK' (𝐂) (𝐊) (𝐛) r rotD) :
    PlusOneStart X (runWs X Cp r) (𝐃) := by
  have hS := plusSeamWiresExist X r.program
  obtain ⟨Δ, hd, hf⟩ := discAt'_positive (𝐂) (𝐊) r (𝐛) hS hΔ
  obtain ⟨hB, hA⟩ := p2_run_shapes H h hd
  have hp := hf (atomShapes_positive hA)
  obtain ⟨Δ₁, hd₁, hs⟩ := discAt'_exists hS hΔ
  obtain rfl := Option.some.inj (hd₁.symm.trans hd)
  have hc := colTables_seam hs (startBlocks_colTablesAt (𝐂) r.program hB 0)
  obtain ⟨hr, hv⟩ := disc_start_reads t hΔ hrot
  exact plusOneStart_of_positive X r hp hc hr hv t.hE

end Route
end SymPlGH.Paper.Section14Composite
