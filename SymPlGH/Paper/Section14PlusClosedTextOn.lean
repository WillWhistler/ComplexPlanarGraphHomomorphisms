module

public import SymPlGH.Paper.Section14PlusTextDiscBridge

/-!
# The closed text of a compressed expression of the expansion (Lemma 14.36)

`ClosedTextOn X ws c`: the closed expression and the coordinates of the variables of the expansion of the compressed
expression `c` over the word program `ws`, when it closes. The closed text of the expansion of a record
(`PlusClosedText`, the expression `runText`) and the closed text of a disc (`PlusDiscText`, the flattened term of the
disc) are instances:

* `PlusClosedText.toOn`, `ClosedTextOn.toPlus`: the closed text of the expansion of a record, both ways;
* `PlusDiscText.toOn`: the closed text of a disc;
* `ClosedTextOn.Tuple`: the tuples of a closed text (a slot at every position at the lifts).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option maxHeartbeats 400000 in
/-- **The closed text of a compressed expression of the expansion**: its closed expression and the coordinates of its
variables, when its expansion over the word program `ws` closes. -/
structure ClosedTextOn (ws : WordProgram) (c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature) where
  E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []
  ps : List ℕ
  hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws c = some (⟨[], [], E⟩, ps)

variable {X}

/-- **The tuples of a closed text**: a slot at every position at the lifts. -/
abbrev ClosedTextOn.Tuple {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
    (t : ClosedTextOn X ws c) : Type :=
  plusTextTupleOf t.hE

/-- The closed text of the expansion of a record as a closed text of `runText`. -/
def PlusClosedText.toOn {r : Record} (t : PlusClosedText X Cp r) : ClosedTextOn X (runWs X Cp r) (runText X Cp r) :=
  ⟨t.E, t.ps, t.hE⟩

/-- A closed text of `runText` as the closed text of the expansion of a record. -/
def ClosedTextOn.toPlus {r : Record} (t : ClosedTextOn X (runWs X Cp r) (runText X Cp r)) : PlusClosedText X Cp r :=
  ⟨t.E, t.ps, t.hE⟩

theorem ClosedTextOn.toPlus_toOn {r : Record} (t : PlusClosedText X Cp r) : t.toOn.toPlus = t := rfl

theorem PlusClosedText.toOn_toPlus {r : Record} (t : ClosedTextOn X (runWs X Cp r) (runText X Cp r)) :
    t.toPlus.toOn = t := rfl

set_option maxHeartbeats 1000000 in
/-- The closed text of a disc as a closed text of the flattened term of the disc. -/
def PlusDiscText.toOn {r : Record} (t : PlusDiscText X Cp r) :
    ClosedTextOn X (runWs X Cp r)
      (flatten (concreteCat X) r.program (t.Δ.term (plusKinds (concreteCat X) r.program))) :=
  ⟨t.E, t.ps, t.hE⟩

end SymPlGH.Paper.Section14Record
