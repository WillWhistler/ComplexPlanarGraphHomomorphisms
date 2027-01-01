module

public import SymPlGH.Paper.Section14PlusTextDiscClose
public import SymPlGH.Paper.Section14CompositeRotationDiscSeam

/-!
# The simulation and the keys at the family of discs with seams (Lemma 14.36)

The family of discs with the seams at the maps of rotated forms (`rotMapDisc'`, `partsFrom'`, `Record.discAt'`):

* `Record.discKeys'`: the keys of the disc of the node `root` of the family with seams;
* `RotDiscLeavesOK'`, `DiscLeavesKeyed'`: its keyed leaves;
* `NodeSimStep'`: the step of the induction of the simulation at a node of the family with seams;
* `PlusDiscText.IsRoot'`: the disc of a closed text is the disc of the node `root` of the family with seams;
* `plusRunBridge'`: the bridge from the closed text of the expansion to the closed text of the disc of the root of the
  family with seams, read through the keys at the lifts of the keyed variables.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.Decorations
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (cands : Bool → List Letter) (r : Record)

/-- The parts of the nodes of the family with seams of a record. -/
def Record.partsEnv' : ℕ → NodeParts P := fun j =>
  (partsFrom' Cat r.program (Record.discLeg Cat K r) cands K (r.exprLegs K) (Record.gapPlan Cat K r) 0 []
    r.exprs).getD j ⟨none, none, none⟩

/-- **The keys of the disc of the node `root` of the family with seams.** -/
def Record.discKeys' (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) (root : ℕ) : List PlusVarKey :=
  Record.discKeysWith Cat K r (Record.discLeg Cat K r) rotD (Record.partsEnv' Cat K cands r) root

/-- **The maps of rotated forms of the family with seams are keyed by `rotD`.** -/
def RotDiscLeavesOK' (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) : Prop :=
  RotDiscLeavesOKWith Cat K r (Record.discLeg Cat K r)
    (rotMapDisc' Cat r.program (Record.discLeg Cat K r) cands K (r.exprLegs K)) rotD

/-- **The term of the disc of the node `root` of the family with seams is keyed by its keys.** -/
def DiscLeavesKeyed' (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) (root : ℕ) : Prop :=
  DiscLeavesKeyedWith Cat K r (Record.discLeg Cat K r)
    (rotMapDisc' Cat r.program (Record.discLeg Cat K r) cands K (r.exprLegs K)) rotD (Record.partsEnv' Cat K cands r)
    (Record.discAt' Cat (Record.discLeg Cat K r) cands K r) root

/-- **The step of the induction at a node of the family with seams**, with the legs `legT` of the expansion and the
legs `legD` of the discs. -/
def NodeSimStep' {d : ℕ} (ws : WordProgram) (Dt : PTData P.R.signature d) (X : CompressedExpansion P.R.signature)
    (A : Set (PlusVarKey → Option (Fin d))) (legT legD : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
    (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) (i : ℕ) (e : ENode) : Prop :=
  NodeSimStepWith Cat K ws Dt X A legT legD legs
    (fun penv i e => nodePartsWith Cat ws legD K legs G (rotMapDisc' Cat ws legD cands K legs) penv i e) rotT rotD i e

section Run

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

/-- **The disc of a closed text is the disc of the node `root` of the family with seams**, with the legs of the
discs. -/
def PlusDiscText.IsRoot' (cands : Bool → List Letter) {r : Record} (t : PlusDiscText X Cp r) (root : ℕ) :
    Prop :=
  Record.discAt' (concreteCat X) (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) cands
    (recordKit X Cp.tagPeriod) r root = some t.Δ

/-- **The bridge from the closed text of the expansion to the closed text of the disc of the node `root` of the family
with seams**, read through the keys at the lifts of the keyed variables. -/
def plusRunBridge' (cands : Bool → List Letter)
    (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) {r : Record} (root : ℕ)
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (fill : plusTextTupleOf t.hE → plusTextTupleOf tD.hE)
    (ok : plusTextTupleOf t.hE → Prop) : PlusTextBridge t.hE tD.hE :=
  keyBridgeL t.hE tD.hE (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r)
    (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r rotD root) fill ok

end Run

end SymPlGH.Paper.Section14Record
