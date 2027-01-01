module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootValuePrograms
public import SymPlGH.Paper.Section14RecordPlusEntryPrivLeafBaseP
public import SymPlGH.Paper.Section14RecordPlusDecoRunTurns
public import SymPlGH.Paper.Section14RecordPlusEntryDeco

/-!
# The start marks of the variables and the twists of the typing table at given twists (Section 14.10, Step
'decorations'; Lemma 14.37)

The start marks of an expression mark the label `(v, 0)` at its own variable `v`, for every variable `v`
(`varMarks` of its number of variables): the mark of the label `(v, 0)` of a variable is found at `v`
(`find?_varMarks`). They are a program from its tokens (`privMarksP`, `privMarksP_run`). The first marked lifts of the typing table at the start readers of the marks and at
given twists of the group words are a program (`kappaTwP`, `kappaTwP_getD`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
  SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB PB)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run natProgram natProgram_run takeP takeP_run)

/-! ## The start marks of the variables -/

section Marks

/-- **The mark of the label of a variable is found at the variable.** -/
theorem find?_varMarks (N : ℕ) {v : ℕ} (hv : v < N) :
    (varMarks N).find? (fun s => s.1 == (v, 0)) = some ((v, 0), v) := by
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simp, v, by simpa [varMarks] using hv, by simp [varMarks], fun j hj => ?_⟩
  simp [varMarks]
  omega

variable {n : ℕ} {S : CouponSignature n} {Z : Type} {eZ : BitEncoding Z}
  (tokP : Program Z (List CToken) eZ (listBitEncoding ctokenBits))

/-- **The start marks of the variables of an expression**, as a program from its tokens. -/
def privMarksP : Program Z (List ((ℕ × ℕ) × ℕ)) eZ (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)) :=
  varMarksP (varCountProgram tokP) tokP

theorem privMarksP_run (c : CExpr S) (z : Z) (htok : tokP.run z = c.tokens) :
    (privMarksP tokP).run z = varMarks (nVars c) := by
  have hn : (varCountProgram tokP).run z = nVars c := varCountProgram_run tokP c z htok
  rw [privMarksP, varMarksP_run _ _ z (by rw [hn, htok]; exact nVars_le_tokensV c), hn]

end Marks

/-! ## The twists of the typing table at given twists -/

section Kappa

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val)
  {Z : Type} {eZ : BitEncoding Z} (tokP : Program Z (List CToken) eZ (listBitEncoding ctokenBits))
  (wsP : Program Z WordProgram eZ (listBitEncoding wordNodeBits)) (twP : Program Z (List H) eZ (listBitEncoding (liftBits H)))
  (pdP : Program Z DecoProgram eZ decoProgramBits)
  (marksProgram : Program Z (List ((ℕ × ℕ) × ℕ)) eZ (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))

/-- **The first marked lifts of the typing table** at the start readers of the marks and the twists `twP` of the group
words, as a program. -/
def kappaTwP : Program Z (List H) eZ (listBitEncoding (liftBits H)) :=
  let sk : Program Z (List (ℕ × ℕ)) eZ (listBitEncoding (prodBitEncoding NB NB)) :=
    (mapFramedList (projectFirst _ _)).comp marksProgram
  let sv : Program Z (List (H × Fin R₀.letters)) eZ (listBitEncoding (startBits R₀ H)) :=
    (startReadersProgram X letterP).comp (((liftOffsetsProgram T X letterP letter_run).comp (tokP.fanout wsP)).fanout
      (marksProgram.fanout pdP))
  (kappaTabProgram T X letterP letter_run).comp (pdP.fanout (twP.fanout (sk.fanout sv)))

/-- **The program reads the first marked lifts of the typing table** at the start readers of the route and the given
twists. -/
theorem kappaTwP_getD (c : CExpr R₀.signature) (mk : StartMarks) (z : Z) (htok : tokP.run z = c.tokens)
    (hmk : marksProgram.run z = mk.1) (i : ℕ) :
    ((kappaTwP T X letterP letter_run tokP wsP twP pdP marksProgram).run z).getD i 1 =
      (kappaList (typesTab T X (routeStart T X (wsP.run z) c mk (labelDefault X (pdP.run z)))
        (fun h => (twP.run z).getD h 1) (pdP.run z))).getD i 1 := by
  simp only [kappaTwP, Program.comp_run, Program.fanout_run, mapFramedList_run, htok, hmk, liftOffsetsProgram_run,
    startReadersProgram_run X letterP letter_run, kappaTabProgram_run]
  congr 3
  funext lab
  exact startReaders_lookup (labelDefault X (pdP.run z)) (CExpr.liftOffsets T X (wsP.run z) c) lab mk.1

end Kappa

end SymPlGH.Paper.Section14Record
