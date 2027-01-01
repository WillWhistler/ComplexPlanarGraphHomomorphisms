module

public import SymPlGH.Paper.Section14RecordTableLedger
public import SymPlGH.Paper.Section14RecordTableLedgerRun
public import SymPlGH.Paper.Section14RecordPlusDecoProgramMain
public import SymPlGH.Paper.Section14RecordPlusDecoRunLegsD
public import SymPlGH.Paper.Section14RecordTablePrivateLedger

/-!
# The expansion `D⁺` of the outcomes printed by a program (Lemma 14.37)

The expansion `D⁺ = Record.plus` of the closed record of every outcome of the run is printed by a program
(`Section14Pieces.exists_plusPubP`): the program of the outcome of the run, the record of the outcome, and the program
of the expansion of a record with a face (`plusP_run_of_faces`), whose legs are printed by `legDP`. The expansion closes
at the root of the record of an outcome (`Record.plusAt_rootNode`). With a private expression of every input and its
entry on every covering ledger this is the ledger clause through a private expression
(`Section14Pieces.privateTableLedger_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (PB)
open SymPlGH.Evaluation.Odd.Record SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.UnitEquation
open SymPlGH.TwoSorted SymPlGH.Record SymPlGH.Core SymPlGH.Bridge

namespace Section14Pieces

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R} (S : Section14Pieces D)

/-- **The expansion of the outcomes of the run is printed by a program**, from programs of the catalogue and of the
kit, a program of the letters of the datum, the facts of the catalogue on the letters of the programs of the outcomes
and their strings in old letters. -/
theorem exists_plusPubP (CP : S.cat.Programs) (KP : S.K.PlusPrograms) (lofP : Program Letter ℕ PB NB)
    (hlof : ∀ a, lofP.run a = (S.plusData.X.letterOf a).val)
    (hv : ∃ (dimE : ℕ → ℕ) (wk : ℕ → Word), KitAtLaws S.cat dimE S.K wk S.scalars ∧
      ∀ x r root, (S.run x).outcome = some (r, root) → PieceHyps S.cat r.program dimE ∧
        ∀ e ∈ r.exprs, ∀ t w, e = .detached t w → t.SpellsV S.cat r.program (S.cat.side (S.K.wire w)))
    (hold : ∀ x r root, (S.run x).outcome = some (r, root) → S.cat.OldWords r.program) :
    ∃ exprPubP : Program (Input D) (CExpr S.plusData.R.signature) (InputBits D) compressBits,
      ∀ x r root, (S.run x).outcome = some (r, root) → exprPubP.run x = (Record.plus S.plusData S.cat S.K r).2 := by
  obtain ⟨outP, houtP⟩ := S.runOutcomeProgram
  let blank : Record := ⟨⟨0, [], [], [], [], []⟩, [], [], [], [], [], [], 0⟩
  let recP := (projectFirst recordData natBitEncoding).comp
    ((optionGetD (prodBitEncoding recordData natBitEncoding) (blank, 0)).comp outP)
  let legR := legDP S.cat S.K CP KP lofP S.K.arity
  let leg := fun r : Record =>
    S.cat.stdLegS r.program (Record.fwdOut S.cat S.K r) (Record.runStarts S.cat S.K r)
  refine ⟨(plusP CP KP legR (S.K.arity + 1)).comp recP, ?_⟩
  intro x r root hout
  have hr : recP.run x = r := by
    simp [recP, Program.comp_run, optionGetD_run, houtP, hout, projectFirst_run]
  obtain ⟨hcl, -, -, -, hi, hp, -, -, hlt, -, -⟩ := S.outcome_spec hout
  obtain ⟨_, _, _, hpc⟩ := hv
  obtain ⟨hc, -⟩ := hpc x r root hout
  obtain ⟨c, hroot⟩ := Record.plusAt_rootNode S.cat (Record.runStarts S.cat S.K r)
    S.K r hc.listed (hold x r root hout) hi.typed hp.covered hlt
  have hf : r.faces ≠ [] := by rw [hcl.2.2.2]; simp
  have hs : (r.plusAt S.cat (leg r) S.K r.rootNode).isSome := by
    rw [show r.plusAt S.cat (leg r) S.K r.rootNode = some c from hroot]
    rfl
  rw [Program.comp_run, hr]
  exact plusP_run_of_faces CP KP legR leg r hi hf hs
    (fun i j o a => legDP_run S.cat S.K CP KP lofP S.K.arity hlof r i j o a hi.fixedArity)

attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype in
/-- **The entry ledger of the pieces through a private expression**, from the programs of `exists_plusPubP` and a
private expression of every input with its own expansion, a conversion of the tuples of labels with its alternatives
and the entry of the private expression on every ledger covering a finite set of nonzero factors. -/
theorem privateTableLedger_of (CP : S.cat.Programs) (KP : S.K.PlusPrograms) (lofP : Program Letter ℕ PB NB)
    (hlof : ∀ a, lofP.run a = (S.plusData.X.letterOf a).val)
    (hv : ∃ (dimE : ℕ → ℕ) (wk : ℕ → Word), KitAtLaws S.cat dimE S.K wk S.scalars ∧
      ∀ x r root, (S.run x).outcome = some (r, root) → PieceHyps S.cat r.program dimE ∧
        ∀ e ∈ r.exprs, ∀ t w, e = .detached t w → t.SpellsV S.cat r.program (S.cat.side (S.K.wire w)))
    (hold : ∀ x r root, (S.run x).outcome = some (r, root) → S.cat.OldWords r.program)
    (hrest : ∃ (Xe : CompressedExpansion S.plusData.R.signature)
      (wsEval : Input D → WordProgram) (cEval : Input D → CExpr S.plusData.R.signature)
      (φL : Program (RecordEntryQuery (Input D) S.plusData.labels) (Option (List (Fin S.plusData.labels)))
        (recordEntryQueryBits (InputBits D)) (optionBitEncoding (listBitEncoding (finBitEncoding S.plusData.labels)))),
      (∀ x r root, (S.run x).outcome = some (r, root) → ∀ {E : OExpr S.plusData.R.signature [] []} {ps : List ℕ}
        (hE : CExpr.expandVars S.plusData.X (Record.plus S.plusData S.cat S.K r).1
          (Record.plus S.plusData S.cat S.K r).2 = some (⟨[], [], E⟩, ps)),
        PrivateAlternatives (wsOf := wsEval) (cOf := cEval) Xe (Record.plus S.plusData S.cat S.K r).1
          (Record.plus S.plusData S.cat S.K r).2 x φL hE) ∧
      ∃ (Fs : Set S.plusData.L.K), Fs.Finite ∧ (0 : S.plusData.L.K) ∉ Fs ∧
        ∀ (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
          (val : ScalarLedger Γ k →* S.plusData.L.Kˣ),
          (∀ c ∈ Fs, ∃ g, ((val g : S.plusData.L.Kˣ) : S.plusData.L.K) = c) →
            Nonempty (PlusEntryLedger (withEvalX S.plusData Xe) (InputBits D) wsEval cEval Γ k val)) :
    S.PrivateTableLedger := by
  obtain ⟨pubP, hpub⟩ := S.exists_plusPubP CP KP lofP hlof hv hold
  obtain ⟨Xe, wsEval, cEval, φL, halt, hled⟩ := hrest
  exact ⟨pubP, Xe, wsEval, cEval, φL, hpub, halt, hled⟩

end Section14Pieces

end SymPlGH.Paper.Section14Record
