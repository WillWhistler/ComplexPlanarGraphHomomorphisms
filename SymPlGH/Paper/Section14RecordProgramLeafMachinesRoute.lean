module

public import SymPlGH.Paper.Section14RecordProgramGather
public import SymPlGH.Paper.Section14RecordProgramRotRoute
public import SymPlGH.Paper.Section14RecordProgramLeafSteps
public import SymPlGH.Paper.Section14RecordAssemblyConcreteMoves

/-!
# The machines of the operations on forms at the matrix of the datum (proof of Lemma 14.23)

The operations of the kit on base-vector forms at the matrix of the datum (`routeFormOps`, read on the bank wire
types of the kit as `concreteFormOps`) are computed by machines: the rotations at a node of a program
(`routeRotMachines`), the gathered wires, the label of a gather map and the index of its constant
(`gatherRP`, `gatherLP`, `gatherTagP`, `gatherConstP`), the wire of a bank wire type (`wireP`) and the label of
its base vector, the vacuum `b / 8` of the bank wire type `b`. With a machine for the fixed scalar of a box these are
the machines of the shaded doubled leaf (`routeLeafMachines`, `concreteLeafMachines`); the fixed scalar of a box on
the bank wire type `N` at the index `4 N + 1` is computed by arithmetic (`concreteDispLeafMachines`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute SymPlGH.TwoSorted
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run natMulProgram natMulProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP addP_run)

/-- **Machines of operations on forms carry over a rewriting of the banks.** -/
def LeafMachines.castBank {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {b b' : Bool → ℕ → Prop}
    {Gen : NVal → Prop} (e : b = b') {ops : KitFormOps K Kt letters b Gen} {scale : ℕ → ℕ}
    (M : LeafMachines ops scale) : LeafMachines (e ▸ ops) scale := by
  subst e
  exact M

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (r : ℕ)

/-- The label of the base vector of a bank wire type, its vacuum, by a machine. -/
def routeBaseTagP : Program ℕ ℕ NB NB := divTwo.comp (divTwo.comp divTwo)

theorem routeBaseTagP_run (b : ℕ) : routeBaseTagP.run b = (routeFormOps X r).baseTag b := by
  show b / 2 / 2 / 2 = b / 4 / 2
  omega

/-- **The machines of the operations on forms at the matrix of the datum**, with a machine for the fixed scalar of a
box. -/
def routeLeafMachines (scale : ℕ → ℕ) (scaleP : Program ℕ ℕ NB NB) (hscale : ∀ b, scaleP.run b = scale b) :
    LeafMachines (routeFormOps X r) scale where
  rot := routeRotMachines X r
  gatherR := gatherRP X
  gatherL := gatherLP X
  gatherTag := gatherTagP X
  gatherConst := gatherConstP X
  wire := wireP
  baseTag := routeBaseTagP
  scaleP := scaleP
  gatherR_run := gatherRP_run X
  gatherL_run := gatherLP_run X
  gatherTag_run := gatherTagP_run X
  gatherConst_run := gatherConstP_run X
  wire_run b := wireP_run X r b
  baseTag_run := routeBaseTagP_run X r
  scaleP_run := hscale

/-- **The machines of the operations of the kit on forms** (`concreteFormOps`), with a machine for the fixed scalar
of a box. -/
def concreteLeafMachines (scale : ℕ → ℕ) (scaleP : Program ℕ ℕ NB NB) (hscale : ∀ b, scaleP.run b = scale b) :
    LeafMachines (concreteFormOps X r) scale :=
  (routeLeafMachines X r scale scaleP hscale).castBank (recordKit_bank_eq X r).symm

/-- The index `4 N + 1` of the fixed scalar of the box on the bank wire type `N`, by a machine. -/
def dispScalarP : Program ℕ ℕ NB NB := addP (natMulProgram (natProgram 4) (Program.identity NB)) (natProgram 1)

theorem dispScalarP_run (b : ℕ) : dispScalarP.run b = dispScalar b := by
  simp [dispScalarP, dispScalar, Program.identity]

/-- **The machines of the operations of the kit on forms with the fixed scalar of a box at `4 N + 1`.** -/
def concreteDispLeafMachines : LeafMachines (concreteFormOps X r) dispScalar :=
  concreteLeafMachines X r dispScalar dispScalarP dispScalarP_run

end Route

end SymPlGH.Paper.Section14Record
