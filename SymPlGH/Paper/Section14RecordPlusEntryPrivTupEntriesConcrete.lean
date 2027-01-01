module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivTupEntriesKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivEvalClosedKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDetachedDecs

/-!
# The premises of the data of an entry of `D⁺` at a tuple at every outcome of the run (Lemma 14.43)

At the matrix of the datum, at an input whose run has the outcome `(r, root)`, the closed record `r` keeps the
invariants of the run and of the expansion (`Section14Concrete.run_spec`), its detached trees carry listed decoders
(`detachedDecs_outcome_evalDecs`), and its evaluation expression has a closed expansion (`evalWith_closed_outcome`,
its expansion and coordinates `evalClosedE`, `evalClosedPs`). So the premises of the data of an entry of `D⁺` at a tuple
hold there (`plusTupKitEntries_concrete`), at a tuple of the domain.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Paper.Section14RecordKit SymPlGH.Evaluation.Summation
  SymPlGH.UnitEquation SymPlGH.Record SymPlGH.Core SymPlGH.Bridge
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Record.Direct.CoreProg (WPB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits colBits
  permsBits swBits occKeyLBits slotLBits idColLetterBits TDBase tdBaseBits)
open scoped BigOperators
open SymPlGH.Paper.WireSystemRoute

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
  (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
  (hval : ∀ c ∈ plusEntryF X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))
      (plusGateFam X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))),
    ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c)
  (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = ((datumExpansionAt (plusLo X (routeTyping X)
    (kitExtra X (routeBlocks X) (routeBanks X)))
    ((plusCore X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).lo_dual_datum
      (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (routeRail X)
        (plusIslandTableI X (routeBlocks X) (routeBanks X))).letterOf x).val)
  (NT : NodeTables (plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature)
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {W : RouteWireSystem X}

/-- The facts of the closed record of an outcome of the run at the matrix of the datum. -/
theorem outcome_record_facts (H : Section14ConcreteParts X Cp W) (x : Input D) {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) :
    RunInv (recordKit X Cp.tagPeriod) r ∧ PlusInv (plusCatalogue X (routeBlocks X) (routeBanks X))
      (recordKit X Cp.tagPeriod) r ∧ r.IsClosed root := by
  obtain ⟨-, hcl, -, -, -, -, hinv, hp, -⟩ := H.concrete.pieces.run_spec.2.2.1 x r root h
  exact ⟨hinv, hp, hcl⟩

/-- **The closed expansion of the evaluation expression of an outcome of the run.** -/
def evalClosedE (H : Section14ConcreteParts X Cp W) (x : Input D) {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) :
    OExpr (plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature [] [] :=
  Classical.choose (evalWith_closed_outcome X Cp.tagPeriod (outcome_record_facts X H x h).1
    (outcome_record_facts X H x h).2.1 (outcome_record_facts X H x h).2.2)

/-- **The coordinates of the variables of the closed expansion of the evaluation expression of an outcome.** -/
def evalClosedPs (H : Section14ConcreteParts X Cp W) (x : Input D) {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) : List ℕ :=
  Classical.choose (Classical.choose_spec (evalWith_closed_outcome X Cp.tagPeriod (outcome_record_facts X H x h).1
    (outcome_record_facts X H x h).2.1 (outcome_record_facts X H x h).2.2))

theorem evalClosed_spec (H : Section14ConcreteParts X Cp W) (x : Input D) {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) :
    CExpr.expandVars (datumExpansionAt (plusLo X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
      ((plusCore X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).lo_dual_datum
        (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (routeRail X)
          (plusIslandTableI X (routeBlocks X) (routeBanks X)))
      (Record.evalProgram (plusCatalogue X (routeBlocks X) (routeBanks X)) (kitEvalData X (routeBlocks X) (routeBanks X))
        (recordKit X Cp.tagPeriod) r)
      (Record.evalWith (plusCatalogue X (routeBlocks X) (routeBanks X)) (kitEvalData X (routeBlocks X) (routeBanks X))
        (recordKit X Cp.tagPeriod)
        (Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X Cp.tagPeriod) r) r).2 =
      some (⟨[], [], evalClosedE X H x h⟩, evalClosedPs X H x h) :=
  Classical.choose_spec (Classical.choose_spec (evalWith_closed_outcome X Cp.tagPeriod
    (outcome_record_facts X H x h).1 (outcome_record_facts X H x h).2.1 (outcome_record_facts X H x h).2.2))

set_option maxHeartbeats 4000000 in
/-- **The premises of the data of an entry of `D⁺` at a tuple at an outcome of the run** (Lemma 14.43):
`plusTupKitEntries_outcome` at the closed record of the outcome, its invariants from the run (`outcome_record_facts`),
its listed decoders from the detached trees of the run (`detachedDecs_outcome_evalDecs`), its closed expansion
`evalClosedE`, at the family of the gates of the transports (`plusGateFam`), at a tuple of the domain. -/
def plusTupKitEntries_concrete (H : Section14ConcreteParts X Cp W) (x : Input D) {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (vP : Program (ℕ × Record) ℕ (prodBitEncoding NB recordData) NB) (s₀ : _) (Ks : ℕ) (hKs : 1 ≤ Ks)
    (Cq : FramedCyclicPresentation D period) (finite : Cq.HasFiniteRawType) (pdP : _) (dvP : _)
    (cvP : _) (memP : _) (z : Fin (evalClosedPs X H x h).length → Fin _) (hd : _) :=
  plusTupKitEntries_outcome X (plusGateFam X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))) Γ k val hval letterP letter_run NT Cp.tagPeriod
    (outcome_record_facts X H x h).1 (outcome_record_facts X H x h).2.1 (outcome_record_facts X H x h).2.2 vP
    (detachedDecs_outcome_evalDecs H x h) (evalClosed_spec X H x h) s₀ Ks hKs Cq finite (fun i => ⟨i, rfl⟩) pdP dvP cvP memP z hd

end SymPlGH.Paper.Section14Record
