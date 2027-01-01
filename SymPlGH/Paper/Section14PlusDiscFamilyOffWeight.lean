module

public import SymPlGH.Paper.Section14PlusDiscFamilyTokProg

/-!
# The weights of the tokens in the expansion pass (Lemma 14.36)

The weight `coLW` of a token: a table counts the length of its source, a cup and a cap the length of their port in
either orientation (`coLW_table`, `coLW_cup`, `coLW_cap`, and at the lengths of a word program `coLW_table_wordLens`,
`coLW_cup_wordLens`, `coLW_cap_wordLens`). The program `coLWProgram` computes these weights (`coLWProgram_run`,
`coLWProgram_weights`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (inProgram inProgram_run entProgram entProgram_run
  natProgram natProgram_run natMulProgram natMulProgram_run wordLens)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run addP addP_run subP subP_run
  isNatProgram isNatProgram_run)

/-- Local weights for the expansion pass. A table uses the length of its source.
The cup and cap use the same port field, in either orientation. -/
def coLW (lens : List ℕ) (t : CToken) : ℕ :=
  if t.1 = 2 then 6 * (lens.getD t.2.2.1.1 0 - 1) + 8
  else 12 * lens.getD t.2.2.1.1 0 + 3

theorem coLW_table (lens : List ℕ) (l : ℕ) (s t : ℕ × Bool) :
    coLW lens (2,l,s,t) = 6 * (lens.getD s.1 0 - 1) + 8 := rfl

theorem coLW_cup (lens : List ℕ) (s : ℕ × Bool) :
    coLW lens (cupTok s) = 12 * lens.getD s.1 0 + 3 := rfl

theorem coLW_cap (lens : List ℕ) (s : ℕ × Bool) :
    coLW lens (capTok s) = 12 * lens.getD s.1 0 + 3 := rfl

theorem coLW_table_wordLens (ws : WordProgram) (l : ℕ) (s t : ℕ × Bool) :
    coLW (wordLens ws) (2,l,s,t) = 6 * ((portWordAt ws s).length - 1) + 8 := by
  rw [coLW_table, sLength_portWordAt]

theorem coLW_cup_wordLens (ws : WordProgram) (s : ℕ × Bool) :
    coLW (wordLens ws) (cupTok s) = 12 * (portWordAt ws s).length + 3 := by
  rw [coLW_cup, sLength_portWordAt]

theorem coLW_cap_wordLens (ws : WordProgram) (s : ℕ × Bool) :
    coLW (wordLens ws) (capTok s) = 12 * (portWordAt ws s).length + 3 := by
  rw [coLW_cap, sLength_portWordAt]

variable {I : Type} {eI : BitEncoding I} (lensP : Program I (List ℕ) eI (listBitEncoding NB))

/-- The framed program expected by the expansion pass. -/
def coLWProgram : Program (CToken × I) ℕ (prodBitEncoding ctokenBits eI) NB :=
  let tok := entProgram (eI := eI) ctokenBits
  let tag := (projectFirst NB _).comp tok
  let pair := (projectSecond NB _).comp ((projectSecond NB _).comp tok)
  let src := (projectFirst cportBits cportBits).comp pair
  let idx := (projectFirst NB _).comp src
  let n := getDP idx (inProgram lensP) 0
  ifProgram (isNatProgram tag 2)
    (addP (natMulProgram (natProgram 6) (subP n (natProgram 1))) (natProgram 8))
    (addP (natMulProgram (natProgram 12) n) (natProgram 3))

theorem coLWProgram_run (t : CToken) (x : I) :
    (coLWProgram lensP).run (t,x) = coLW (lensP.run x) t := by
  have htag (k : Program (CToken × I) ℕ (prodBitEncoding ctokenBits eI) NB) :
      (isNatProgram k 2).run (t,x) = true ↔ k.run (t,x) = 2 := by
    rw [isNatProgram_run, decide_eq_true_iff]
  simp only [coLWProgram, coLW, ifProgram_run, htag,
    addP_run, subP_run, getDP_run, natMulProgram_run, natProgram_run, Program.comp_run,
    projectFirst_run, projectSecond_run, entProgram_run, inProgram_run]

theorem coLWProgram_weights (x : I) :
    (fun t => (coLWProgram lensP).run (t,x)) = coLW (lensP.run x) :=
  funext fun t => coLWProgram_run lensP t x


end SymPlGH.Paper.Section14Composite
