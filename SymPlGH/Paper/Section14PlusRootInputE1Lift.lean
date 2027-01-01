module

public import SymPlGH.Paper.Section14PlusRootInputE1
public import SymPlGH.Paper.Section14PlusLiftRun

/-!
# E1 for the bridge from the expansion to the disc of the root with the seams, with the lifts (proof of Lemma 14.36)

At the closed record of an outcome of the run, read with the legs of the discs, the lifts at the keyed local tensors of
the two closed texts agree or the labels there are the list `1` (`keyRoot_lift_run`), given the step of the lifts at
the detached trees (`hdet`); so E1 holds (`plusRunBridge'_e1_plus`).

* `plusRunBridge'_e1_lift`: **E1 at the closed record of an outcome of the run**, from the step of the lifts at the
  detached trees.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.MovingNames SymPlGH.Evaluation.Summation
open SymPlGH.Problem.CaiChen SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.WireSystemRoute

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

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The local tensors natural at every lift. -/
local notation "𝐋𝐍" => RouteLiftNat (plusCore X (routeTyping X) (concExtra X)) (plusTD X (routeTyping X) (concExtra X))
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)
  (plusTD_laws X (routeTyping X) (concExtra X)) (plusTwist X (routeTyping X) (concExtra X))
/-- The legs of the expansion. -/
local notation "𝐥𝐓" => (concreteCat X).stdLegS r.program (Record.fwdOut (concreteCat X) (recordKit X Cp.tagPeriod) r)
  (Record.runStarts (concreteCat X) (recordKit X Cp.tagPeriod) r)
/-- The legs of the discs. -/
local notation "𝐥𝐃" => Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r
/-- The keys of the maps of rotated forms in the disc with the seams. -/
local notation "𝐫𝐃" => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
  (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI
/-- The expansions of the nodes. -/
local notation "𝐞𝐓" => fun j => ((concreteCat X).plusFrom r.program 𝐥𝐓 (recordKit X Cp.tagPeriod)
  (r.exprLegs (recordKit X Cp.tagPeriod)) 0 [] r.exprs).getD j none
/-- The keys of the expansions of the nodes. -/
local notation "𝐞𝐊" => fun j => (textKeysFrom (concreteCat X) r.program 𝐥𝐓 (recordKit X Cp.tagPeriod)
  (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) 0 [] r.exprs).getD j []
/-- The parts of the nodes of the family with the seams. -/
local notation "𝐩𝐃" => Record.partsEnv' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r
/-- The keys of the parts of the nodes of the family with the seams. -/
local notation "𝐞𝐃" => fun j => (discKeysFrom (concreteCat X) r.program 𝐥𝐃 (recordKit X Cp.tagPeriod)
  (r.exprLegs (recordKit X Cp.tagPeriod)) 𝐫𝐃 (Record.partsEnv' (concreteCat X) (recordKit X Cp.tagPeriod)
    (plusSeamCands X) r) 0 [] r.exprs).getD j ⟨[], [], []⟩

set_option maxHeartbeats 8000000 in
/-- **E1 for the bridge from the expansion to the disc of the root with the seams** (Lemma 14.36, with Lemma 14.43), at
the closed record of an outcome of the run, read with the legs of the discs, for the slots of the chosen blocks with
the code of `1` and no condition on the tuples, from the step of the lifts at the detached trees (`hdet`). -/
theorem plusRunBridge'_e1_lift {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' (plusSeamCands X) root)
    (s₁ : Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth) (words : List GroupWordNode)
    (hdet : ∀ u t w, r.exprs[u]? = some (.detached t w) →
      LiftParts (concreteCat X) r.program (plusX X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔).σ (fun _ => False) 𝐋𝐍
        ((𝐞𝐓) u) ((𝐞𝐊) u) (𝐩𝐃 u) ((𝐞𝐃) u)) :
    (plusRunBridge' (plusSeamCands X) (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))
      𝐫𝐃 root t tD (fun _ => plusFillTuple tD.hE (fun _ => some (textLabelCode (plusTDatum X (routeTyping X)
        (concExtra X)) 1)) s₁) (fun _ => True)).E1 words := by
  have hF := runRecordFacts H h
  exact plusRunBridge'_e1_plus H h t tD hroot s₁ words
    (keyRoot_lift_run (plusSeamCands X) root t tD hroot hF.rootEq.symm hF.backward hF.belowNodup hF.value
      hF.noColour hF.rotLaws hF.seams hdet)

end SymPlGH.Paper.Section14Record
