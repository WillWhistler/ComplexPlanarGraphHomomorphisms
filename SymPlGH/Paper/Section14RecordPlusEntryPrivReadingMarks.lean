module

public import SymPlGH.Paper.Section14RecordPlusDecoRunTurns
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingVars

/-!
# The start marks of the private reading (Section 14.10, Lemma 14.47; Lemma 14.37)

The private reading marks every variable of the private expression `c'` by the label `(v, 0)` (`varMarks` of the
number of its variables), printed from the tokens of `c'` by the program of the marks of `D⁺` (`plusMarksP` at a
program printing `c'`): `plusMarksP_run_varKinds`. At the converted tuple the start of the label of the private copy
of a kept public variable `v` is the slot that the public tuple names at `v` (`privReading_start`), so the labels
translated by `Record.privVarOf` read the starts of the public reading (`privReading_start_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (startSlot)

variable {P : PlusData}

/-- **The program of the marks prints the marks of the variables of the expression it reads**: the label `(v, 0)`
names the variable `v`, for every variable of the expression printed by `withCP`. -/
theorem plusMarksP_run_varKinds (withCP : Program Record (CExpr P.R.signature) recordData compressBits)
    (r : Record) :
    (plusMarksP withCP).run r = varMarks (CExpr.varKinds (withCP.run r)).length := by
  have hc : ((SymPlGH.Evaluation.Odd.Record.EvenProg.tokensP (R := P.R)).comp withCP).run r =
      (withCP.run r).tokens := by
    simp
  rw [plusMarksP, varMarksP_run, varCountProgram_run _ (withCP.run r) r hc]
  rw [varCountProgram_run _ (withCP.run r) r hc, length_varKinds_tokens, hc]
  exact List.countP_le_length

variable {d : ℕ} (lo : Letter → Fin P.R.letters) (slot0 : (a : Fin P.R.letters) → Fin (P.R.readerCount a))

/-- **The start of the private copy of a kept public variable** in the private reading at the converted tuple: the
slot that the public tuple names at the public variable. -/
theorem privReading_start (dflt : Fin d) (src : List (Option ℕ)) (y w : List (Fin d)) (N : ℕ)
    (hN : src.length ≤ N) (vals : ℕ → P.R.Perms) {v : ℕ} (hv : some v ∈ src) (hy : v < y.length)
    (a : Fin P.R.letters) :
    (marksReading lo slot0 (varMarks N) (fillTuple dflt src y w) vals).start (Record.privVarOf src v, 0) a =
      startSlot slot0 y[v]? a := by
  have h := privVarOf_spec hv
  have hlt : Record.privVarOf src v < src.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at h
    cases h
  rw [← getElem?_fillTuple_privVarOf dflt src y w hv hy]
  exact plusReading_start lo slot0 N (fillTuple dflt src y w) vals _ (by omega) a

/-- **The translated label reads the public start**: the start of the private copy of a kept public variable in the
private reading at the converted tuple is the start of the public variable in the public reading. -/
theorem privReading_start_eq (dflt : Fin d) (src : List (Option ℕ)) (y w : List (Fin d)) (N N₀ : ℕ)
    (hN : src.length ≤ N) (vals vals₀ : ℕ → P.R.Perms) {v : ℕ} (hv : some v ∈ src) (hy : v < y.length)
    (hv₀ : v < N₀) (a : Fin P.R.letters) :
    (marksReading lo slot0 (varMarks N) (fillTuple dflt src y w) vals).start (Record.privVarOf src v, 0) a =
      (marksReading lo slot0 (varMarks N₀) y vals₀).start (v, 0) a := by
  rw [privReading_start lo slot0 dflt src y w N hN vals hv hy a]
  exact (plusReading_start lo slot0 N₀ y vals₀ v hv₀ a).symm

end SymPlGH.Paper.Section14Record
