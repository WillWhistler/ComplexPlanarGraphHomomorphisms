module

public import SymPlGH.Paper.Section14CompositeRotationDiscSeamFacts
public import SymPlGH.Paper.Section14PlusSeamWiresExist
public import SymPlGH.Paper.Section14DiscP2Run
public import SymPlGH.Paper.Section14PlusTextDiscBridge

@[expose] public section

/-!
# The disc with the seams of the root of a closed record: its closed expansion (Section 14.10, Lemmas 14.43, 14.36)

Under the hypotheses of the value of the discs, where the wires of the seams exist, the disc `Δ'` with the seams of the
root of a closed record has the empty port and the empty front, its parts denote their values and it is valid; so its
term written out expands to a closed expression (`discAt'_closed`). At every outcome of the run of Lemma 14.23, read with
the legs of its discs and the candidate wires of the seams of the datum, the disc with the seams of the root exists and
its term expands to a closed expression (`discAt'_root_closed`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Decorations
open SymPlGH.Decision.Even.Exist

section Generic

variable {P : PlusData} {Cat : PlusCatalogue P} {dimE : ℕ → ℕ} {K : RecordKit} {wk : ℕ → Word} {m : ℕ}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {r : Record} {cands : Bool → List Letter}

/-- **The term of the disc with the seams of the root of a closed record expands to a closed expression.** -/
theorem discAt'_closed (H : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r)
    (hrot : RotLaws Cat dimE K) (hS : SeamWiresExist Cat r.program cands) {root : ℕ}
    (hroot : root < r.exprs.length) (htgt : (nodeValue K r root).tgt = [])
    (hport : ∀ Δ, Record.discAt Cat leg K r root = some Δ → Δ.port = [])
    {Δ' : Disc Letter (Section14Composite.Piece P)} (hΔ' : Record.discAt' Cat leg cands K r root = some Δ') :
    ∃ (E : SymPlGH.Evaluation.Odd.Record.Expr P.R.signature [] []) (ps : List ℕ),
      CExpr.expandVars P.X (Cat.plusProgram r.program)
        (flatten Cat r.program (Δ'.term (plusKinds Cat r.program))) = some (⟨[], [], E⟩, ps) := by
  obtain ⟨Δ, hΔ, hr⟩ := discAt'_exists hS hΔ'
  have hp : Δ'.port = [] := (SeamRel.port hr).trans (hport Δ hΔ)
  have hf := discAt'_front_nil H hnc hrot hS hroot htgt hΔ'
  obtain ⟨e, ps, he⟩ := expandVars_at_disc H.pieces (discAt'_partsDen H hnc hrot hS hroot hΔ')
    (discAt'_valid H hnc hS hroot hΔ')
  revert e he
  rw [hp, hf]
  intro e he
  exact ⟨e, ps, he⟩

end Generic

section Route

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
/-- **At every outcome of the run, the disc with the seams of the root exists and its term expands to a closed
expression**, read with the legs of the discs and the candidate wires of the seams of the datum. -/
theorem discAt'_root_closed {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) :
    ∃ Δ', Record.discAt' (concreteCat X) (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
        (plusSeamCands X) (recordKit X Cp.tagPeriod) r root = some Δ' ∧
      ∃ (E : SymPlGH.Evaluation.Odd.Record.Expr (plusRD X (routeTyping X) (concExtra X)).signature [] [])
        (ps : List ℕ), CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)
          (flatten (concreteCat X) r.program (Δ'.term (plusKinds (concreteCat X) r.program))) =
            some (⟨[], [], E⟩, ps) := by
  obtain ⟨hcl, -, -, -, hinv, hplus, hsc, hroot, hlt, -, ht⟩ := H.concrete.pieces.outcome_spec h
  have hmem : r ∈ (recordRun D (concreteEntrance X Cp) selectMove H.concrete.ops x).records := by
    obtain ⟨-, -, h3, -⟩ := H.concrete.pieces.run_spec
    exact (h3 x r root h).2.2.2.2.1
  have hroot' : root < r.exprs.length := hroot ▸ hlt
  have hsc' : r.ScalarsOnce root H.concrete.pieces.scalars := scalarsOnce_of hinv.exprBackward hcl hroot' hsc
  have hf : (([] : List ℕ), ([] : List (List RItem)), root) ∈ r.faces := by rw [hcl.2.2.2]; simp
  have ht' : (nodeValue (recordKit X Cp.tagPeriod) r root).tgt = [] := by rw [← hroot]; exact ht
  obtain ⟨Δ, hΔ, hCL⟩ := Section14ConcreteParts.compositeLemma_discLeg_bound H H.concrete.pieces.scalars x r hmem _
    hf ht' hsc'
  obtain ⟨hH, -⟩ := p2_run_facts H h hΔ
  have hS := plusSeamWiresExist X r.program
  obtain ⟨Δ', hΔ', -⟩ := discAt'_isSome (leg := Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
    (K := recordKit X Cp.tagPeriod) hS hΔ
  refine ⟨Δ', hΔ', ?_⟩
  exact discAt'_closed hH.value hH.noColour (route_rotLaws X Cp.tagPeriod) hS hroot' ht'
    (fun Δ₀ h₀ => by rw [hΔ] at h₀; cases h₀; exact hCL.port) hΔ'

end Route

end SymPlGH.Paper.Section14Record
