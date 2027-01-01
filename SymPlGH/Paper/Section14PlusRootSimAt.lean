module

public import SymPlGH.Paper.Section14PlusRootInduction

/-!
# The root clause of the simulation at the expansion of a record (proof of Lemma 14.36, with Lemma 14.43)

With the step of the induction at every node of a record (`NodeSimStepCI'`), the closed text of the expansion and the
closed text of the disc of the root of the family with seams satisfy the root clause of the simulation at the lift `1`
(`rootSim_of_nodeSteps`), read through the keys of the expansion (`Record.textKeys`) and of the disc
(`Record.discKeys'`); this is the hypothesis of `e1_of_rootSim`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.MovingNames SymPlGH.Evaluation.Summation
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute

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

set_option maxHeartbeats 1000000 in
/-- **The root clause of the simulation at the expansion of a record** (Lemma 14.36, with Lemma 14.43): with the step
of the induction at every node of the record, the legs of the expansion and of the discs agreeing off the maps of
rotated forms, the facts of the discs and of the ports of the family with seams, the keys of the maps of rotated forms,
and an expansion at the root node, the closed text of the expansion and the closed text of the disc of the root node of
the family with seams agree at the lift `1` at every valuation of `A`, read through their keys. -/
theorem rootSim_of_nodeSteps (cands : Bool → List Letter)
    (A : Set (PlusVarKey → Option (Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X))))))
    (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) {r : Record}
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' cands r.rootNode)
    (hstep : ∀ i e, r.exprs[i]? = some e →
      NodeSimStepCI' (concreteCat X) (recordKit X Cp.tagPeriod) r.program (plusPTData X (routeTyping X) (concExtra X))
        (plusX X (routeTyping X) (concExtra X)) A
        ((concreteCat X).stdLegS r.program (Record.fwdOut (concreteCat X) (recordKit X Cp.tagPeriod) r)
          (Record.runStarts (concreteCat X) (recordKit X Cp.tagPeriod) r))
        (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (r.exprLegs (recordKit X Cp.tagPeriod))
        (Record.gapPlan (concreteCat X) (recordKit X Cp.tagPeriod) r) cands rotT rotD i e)
    (hleg : ∀ i e, r.exprs[i]? = some e → (∀ tR tL j k, e ≠ .rotMap tR tL j k) →
      ∀ j o a, (concreteCat X).stdLegS r.program (Record.fwdOut (concreteCat X) (recordKit X Cp.tagPeriod) r)
          (Record.runStarts (concreteCat X) (recordKit X Cp.tagPeriod) r) i j o a =
        Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r i j o a)
    (hinv : ∀ j Δ, Record.discAt' (concreteCat X) (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) cands
        (recordKit X Cp.tagPeriod) r j = some Δ →
      DiscInv (concreteCat X) r.program (plusX X (routeTyping X) (concExtra X)) (r.exprLegs (recordKit X Cp.tagPeriod))
        j Δ)
    (hport : ∀ j t', (Record.partsEnv' (concreteCat X) (recordKit X Cp.tagPeriod) cands r j).port = some t' →
      PiecesTyped (concreteCat X) r.program (plusX X (routeTyping X) (concExtra X)) t')
    (hrotT : RotTextKeysOK (concreteCat X) r.program
      ((concreteCat X).stdLegS r.program (Record.fwdOut (concreteCat X) (recordKit X Cp.tagPeriod) r)
        (Record.runStarts (concreteCat X) (recordKit X Cp.tagPeriod) r)) (recordKit X Cp.tagPeriod) rotT
      (r.exprLegs (recordKit X Cp.tagPeriod)))
    (hrotD : RotDiscLeavesOK' (concreteCat X) (recordKit X Cp.tagPeriod) cands r rotD)
    (hx : ((concreteCat X).plusFrom r.program
      ((concreteCat X).stdLegS r.program (Record.fwdOut (concreteCat X) (recordKit X Cp.tagPeriod) r)
        (Record.runStarts (concreteCat X) (recordKit X Cp.tagPeriod) r)) (recordKit X Cp.tagPeriod)
      (r.exprLegs (recordKit X Cp.tagPeriod)) 0 [] r.exprs).getD r.rootNode none ≠ none) :
    RootSim A (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r)
      (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r rotD r.rootNode) t.E tD.E t.ps tD.ps := by
  obtain ⟨x, hx'⟩ := Option.ne_none_iff_exists'.mp hx
  have hsim := ptSim_root (concreteCat X) (recordKit X Cp.tagPeriod) r cands (plusPTData X (routeTyping X) (concExtra X))
    (plusX X (routeTyping X) (concExtra X)) A rotT rotD hstep hleg hinv hport hrotT hrotD hx' hroot
  have hT : CExpr.expandVars (plusX X (routeTyping X) (concExtra X))
      ((concreteCat X).plusProgram r.program) x = some (⟨[], [], t.E⟩, t.ps) := by
    have h := t.hE
    simp only [runText, runWs, Record.plusWith, Record.plusWithG, hx', Option.getD_some] at h
    exact h
  obtain ⟨-, -, h3, -⟩ := hsim [] [] [] [] t.E tD.E t.ps tD.ps hT tD.hE
  intro α hα
  exact eq_of_heq (h3 (1 : Equiv.Perm (ClassVariant D DL DR C)) α hα)

end SymPlGH.Paper.Section14Record
