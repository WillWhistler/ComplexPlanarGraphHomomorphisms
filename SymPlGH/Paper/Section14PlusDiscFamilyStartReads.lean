module

public import SymPlGH.Paper.Section14PlusTextDiscPrime
public import SymPlGH.Paper.Section14PlusDiscLeavesKeyedSeam
public import SymPlGH.Paper.Section14PlusSeamWiresExist

/-!
# The readers of a flattened root are off the colour wires (Lemma 14.36)

At a flattened root every selection and every reader is off the colour wires, by the order of the variables of the
rotations (`disc_start_reads`).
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

set_option maxHeartbeats 3000000 in
/-- At an actual flattened root, all selections and readers are off the
colour wires, using the order of the rotation variables. -/
theorem disc_start_reads {r : Record} {root : ℕ} (t : PlusDiscText X Cp r)
    (hΔ : t.IsRoot' (𝐛) root) {rotD : 𝐯}
    (hrot : RotDiscLeavesOK' (𝐂) (𝐊) (𝐛) r rotD) :
    (∀ o a, (o, CExpr.read a) ∈ leavesFrom (𝐃) 0 → 𝐬𝐦 a = false) ∧
    ∀ o ls, (o, CExpr.select ls) ∈ leavesFrom (𝐃) 0 → ∀ a ∈ ls, 𝐬𝐦 a = false := by
  let rmd := rotMapDisc' (𝐂) r.program (𝐥) (𝐛) (𝐊) (r.exprLegs (𝐊))
  have hk : DiscLeavesKeyed' (𝐂) (𝐊) (𝐛) r rotD root :=
    discLeavesKeyed_partsFromWith (𝐂) (𝐊) r (𝐥) (Record.gapPlan (𝐂) (𝐊) r) rmd rotD
      (fun _ _ _ _ _ => rfl) root
  exact plusDiscTextWith_reads (X := X) (Cp := Cp) r (𝐥) (fun _ _ _ _ _ _ _ => rfl)
    (discLeg_form (Cat := 𝐂) (K := 𝐊) (r := r)) rmd rotD (Record.partsEnv' (𝐂) (𝐊) (𝐛) r)
    (Record.discAt' (𝐂) (𝐥) (𝐛) (𝐊) r) root hk hrot hΔ


end Route
end SymPlGH.Paper.Section14Composite
