module

public import SymPlGH.Even.Direct.RReduceProgram
public import SymPlGH.Even.Direct.FirstOccProgram

/-!
# The first occurrences of the identifiers of a band system as a program

Section 14: the orbits are counted with a straight-line word of orbit identifiers in coordinate
order, and the first occurrence of every identifier in an ordered collection of blocks is found. From a marked band
system, a list of blocks and a unary bound `D` one program computes the records of the reduction by run steps, the
identifier word from them on the decorated program with the bound doubled, and the first occurrences of the identifiers
`1, …, |D|` over the blocks (`bandFirstsProgram`); on a well-formed system with at most `|D|` unmarked orbits these are
the first occurrences of the identifiers of its orbits (`bandFirstsProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-- Folding the identifier step over records keeps the cursor inside the program. -/
theorem foldl_idRecM_lt : ∀ (rs : List MRecord) (st : IdState), st.2.1 < st.1.length →
    (rs.foldl idRecM st).2.1 < (rs.foldl idRecM st).1.length
  | [], _, h => h
  | x :: rs, st, h => by
      rw [List.foldl_cons]
      exact foldl_idRecM_lt rs _ (idRecM_spec st h x).1

/-- **The root of the identifier word from the run steps is a node of its program.** -/
theorem idWordR_lt (S : System Bool) : (idWordR S).2 < (idWordR S).1.length :=
  foldl_idRecM_lt _ _ (by simp)

/-- **The first occurrences depend only on the identifier word.** -/
theorem firstOcc_idWordR {S : System Bool} (hS : S.WF) (d : ℕ) (blocks : List (ℕ × ℕ × Bool)) :
    firstOcc (idWordR S).1 (idWordR S).2 d blocks = firstOcc (idWord S).1 (idWord S).2 d blocks := by
  unfold firstOcc
  rw [idWordR_ids hS]

end SymPlGH.Algorithm.Bands

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
open SymPlGH.Algorithm.Bands

/-- The input of the first occurrences of a band system: the system, the blocks and a unary bound. -/
abbrev bandFirstsInB : BitEncoding ((System Bool × List (ℕ × ℕ × Bool)) × List Unit) :=
  prodBitEncoding (prodBitEncoding sysB (listBitEncoding SlB)) UnitsB

/-- **The first occurrences of the identifiers of a band system over blocks**, input `((S, blocks), D)`. -/
def bandFirstsProgram : Program ((System Bool × List (ℕ × ℕ × Bool)) × List Unit) (List (Option ℕ))
    bandFirstsInB (listBitEncoding (optionBitEncoding NB)) :=
  let I := bandFirstsInB
  let S : Program _ (System Bool) I sysB := (projectFirst _ _).comp (projectFirst _ _)
  let blocks : Program _ (List (ℕ × ℕ × Bool)) I (listBitEncoding SlB) := (projectSecond _ _).comp (projectFirst _ _)
  let D : Program _ (List Unit) I UnitsB := projectSecond _ _
  let w : Program _ (DecoProgram × ℕ) I pNB := idWordProgram.comp ((runRecordsProgram.comp S).fanout
    ((appendFramedList unitBitEncoding).comp (D.fanout D)))
  firstOccProgram.comp (w.fanout (blocks.fanout D))

/-- **On a well-formed marked system with at most `|D|` unmarked orbits, the program computes the first occurrences
of the identifiers of its orbits.** -/
theorem bandFirstsProgram_run {S : System Bool} (hS : S.WF) (blocks : List (ℕ × ℕ × Bool)) (D : List Unit)
    (hD : unmarkedCount S ≤ D.length) :
    bandFirstsProgram.run ((S, blocks), D) = firstOcc (idWord S).1 (idWord S).2 D.length blocks := by
  simp only [bandFirstsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    appendFramedList_run, runRecordsProgram_run hS, idWordProgram_runRecords hS D hD]
  rw [firstOccProgram_run_toDeco _ (idWordR_lt S), firstOcc_idWordR hS]

end SymPlGH.Record.Direct.CompileProg
