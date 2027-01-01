module

public import SymPlGH.Decision.Negative.WitnessTest
public import SymPlGH.Decision.Negative.TableProgram
public import SymPlGH.Decision.Negative.ValidPrimrec
public import SymPlGH.Decision.Test.Dovetail

/-!
# The negative search

See Lemma 39.6. The `k`-th step decodes `k` as a candidate and accepts when the
candidate passes the finite check (`Cand.Valid`), its colours are row colours (`colsOk`) and it
passes the witness test (`witnessB`). The step is computable (`negStep_computable`), sound for
the failure of FRT (`witness_sound`) and complete when FRT fails (`witness_complete`): this is
`negativeSearch : Decision.Test.NegativeSearch`.

The text searches two marks of degree exactly `N`; here the marks have any degrees and soundness
comes from the parallel powers of every two-mark table.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Negative

open SymPlGH.Decision.Run SymPlGH.Decision.Test Primrec
open scoped Classical

/-- **One step of the negative search**: the candidate numbered `k` passes at the code. -/
def negStep (c : SheetCode) (k : ℕ) : Bool :=
  match (Encodable.decode k : Option Cand) with
  | none => false
  | some cand => decide cand.Valid && colsOk c cand && witnessB c cand

theorem colsOk_primrec : Primrec₂ colsOk := by
  have h : PrimrecPred fun p : SheetCode × Cand =>
      p.2.cols.1.1 < p.1.rows ∧ p.2.cols.1.2 < p.1.rows ∧ p.2.cols.2.1 < p.1.rows ∧
        p.2.cols.2.2 < p.1.rows := by
    have rows : Primrec fun p : SheetCode × Cand => p.1.rows :=
      (fst.comp (fst.comp (snd.comp fst))).of_eq fun _ => rfl
    have cl : Primrec fun p : SheetCode × Cand => p.2.cols := Cand.cols_primrec.comp snd
    exact (nat_lt.comp (fst.comp (fst.comp cl)) rows).and ((nat_lt.comp (snd.comp (fst.comp cl))
      rows).and ((nat_lt.comp (fst.comp (snd.comp cl)) rows).and
        (nat_lt.comp (snd.comp (snd.comp cl)) rows)))
  exact (primrecPred_iff_primrec_decide.mp h).of_eq fun _ => rfl

theorem negStep_computable : Computable₂ negStep := by
  have valid : Computable fun cand : Cand => decide cand.Valid :=
    (primrecPred_iff_primrec_decide.mp Cand.valid_primrec).to_comp
  have g : Computable₂ fun (p : SheetCode × ℕ) (cand : Cand) =>
      decide cand.Valid && colsOk p.1 cand && witnessB p.1 cand :=
    (Primrec.and.to_comp.comp
      (Primrec.and.to_comp.comp (valid.comp Computable.snd)
        (colsOk_primrec.to_comp.comp (Computable.fst.comp Computable.fst) Computable.snd))
      (witnessB_computable.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))).to₂
  refine (Computable.option_casesOn (Computable.decode.comp Computable.snd) (Computable.const false)
    g).of_eq fun p => ?_
  simp only [negStep]
  cases (Encodable.decode p.2 : Option Cand) <;> rfl

/-- **The negative search** of the decision procedure (Lemma 39.6). -/
def negativeSearch : NegativeSearch where
  neg := negStep
  computable := negStep_computable
  sound c S k hd _ h := by
    unfold negStep at h
    split at h
    · exact absurd h (by simp)
    · rename_i cand _
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact witness_sound hd cand h.1.1 h.1.2 h.2
  complete c S hd hs hf := by
    obtain ⟨cand, hv, hc, hw⟩ := witness_complete hd hs hf
    refine ⟨Encodable.encode cand, ?_⟩
    simp only [negStep, Encodable.encodek, hc, hw, Bool.and_true, decide_eq_true_eq]
    exact hv

end SymPlGH.Decision.Negative
