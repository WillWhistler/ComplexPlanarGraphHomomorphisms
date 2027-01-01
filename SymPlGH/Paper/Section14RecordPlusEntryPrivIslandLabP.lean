module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripSiteP
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandLeafChainP

/-!
# The labels of the copies of the island entries as a program (Section 14.10, Lemma 14.47; Lemma 14.37)

The label of the letter `k` of the copy of the island entry at an offset (`islLab`) is read off the word node of the
offset among the word nodes of the expression from its tokens: at a strip the label of the strip, at a leaf the
variable of the start of the chain of the letter (`islLeafDataP`), `(0, 0)` elsewhere. So it is a program
(`islLabP`, `islLabP_run`), and at a record the labels of the copies are a program (`privCopyLabP`,
`privCopyLabP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (PB ifProgram ifProgram_run andP andP_run optCase optCase_run)
open SymPlGH.Record.Direct.CoreProg (entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (isNatProgram isNatProgram_run notP notP_run)

section Prog

variable {Z : Type} {eZ : BitEncoding Z} (slLP dlLP : Program ℕ Bool NB BB)
  (tokP : Program Z (List CToken) eZ (listBitEncoding ctokenBits)) (sx : Program Z SCtx eZ sCtxB)
  (vl : Program Z (List ((ℕ × ℕ) × ℕ)) eZ (listBitEncoding (prodBitEncoding NNB NB)))
  (stripLP : Program Z (ℕ × ℕ) eZ LabB) (offP kP : Program Z ℕ eZ NB)

/-- **The label of the letter `k` of the copy of the island entry at an offset** (`islLab`), as a program, from the
label `stripLP` of the letter of a strip. -/
def islLabP : Program Z (ℕ × ℕ) eZ LabB :=
  let x : Program ((ℕ × ℕ × CToken) × Z) (ℕ × ℕ × CToken) _ wTB := entProgram wTB
  let t : Program ((ℕ × ℕ × CToken) × Z) CToken _ ctokenBits := (projectSecond NB _).comp ((projectSecond NB _).comp x)
  let o : Program ((ℕ × ℕ × CToken) × Z) ℕ _ NB := (projectFirst NB _).comp ((projectSecond NB _).comp x)
  let lab : Program ((ℕ × ℕ × CToken) × Z) ℕ _ NB := (projectFirst NB _).comp ((projectSecond NB _).comp t)
  let s : Program ((ℕ × ℕ × CToken) × Z) (ℕ × Bool) _ PB :=
    (projectFirst PB PB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp t))
  let tag2 := isNatProgram ((projectFirst NB _).comp t) 2
  let leafV : Program ((ℕ × ℕ × CToken) × Z) (Option ℕ) _ (optionBitEncoding NB) :=
    ifProgram (andP tag2 (andP (notP (slLP.comp lab)) (dlLP.comp lab)))
      (obindProgram (islLeafDataP (inProgram sx) (inProgram vl) o s (inProgram kP)) (0, (0, 0), (0, 0))
        ((optionSome NB).comp ((projectFirst NB (prodBitEncoding NNB NNB)).comp (entProgram LDB))))
      (constant _ _ none)
  optCase (findP (wordToksP tokP) (eqNatV ((projectFirst NB _).comp x) (inProgram offP)) (0, 0, (0, 0, (0, false), (0, false))))
    (0, 0, (0, 0, (0, false), (0, false)))
    (ifProgram (andP tag2 (slLP.comp lab)) (inProgram stripLP) (((optionGetD NB 0).comp leafV).fanout (natProgram 0)))
    (constant _ LabB (0, 0))

theorem islLabP_run {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ : RecordDatum L} (ws : WordProgram)
    (c : CExpr R₀.signature) (stripLab : ℕ → ℕ → ℕ × ℕ) (z : Z) (htok : tokP.run z = c.tokens)
    (hsx : sx.run z = sctxOf ws c) (hvl : vl.run z = varLetters c 0 0)
    (hst : stripLP.run z = stripLab (offP.run z) (kP.run z)) :
    (islLabP slLP dlLP tokP sx vl stripLP offP kP).run z =
      islLab ws slLP.run dlLP.run stripLab c (offP.run z) (kP.run z) := by
  have hf : (wordToksFrom c.tokens 0 0).find? (fun x => decide (x.1 = offP.run z)) =
      ((wordNodesFrom c 0 0).find? fun e => e.1 == offP.run z).map fun e => (e.1, e.2.1, nodeTok e.2.2) := by
    rw [wordToksFrom_tokens, List.find?_map]
    congr 1
  unfold islLabP islLab
  rw [optCase_run, findP_run, wordToksP_run, htok]
  rw [show ((wordToksFrom c.tokens 0 0).find? fun a =>
      (eqNatV ((projectFirst NB _).comp (entProgram wTB)) (inProgram offP)).run (a, z)) =
      (wordToksFrom c.tokens 0 0).find? (fun x => decide (x.1 = offP.run z)) from by
    congr 1]
  rw [hf]
  cases hfe : (wordNodesFrom c 0 0).find? (fun e => e.1 == offP.run z) with
  | none => simp [constant_run]
  | some e =>
      have he := List.mem_of_find?_eq_some hfe
      obtain ⟨e1, o, J⟩ := e
      simp only [Option.map_some]
      rcases isWord_of_mem_wordNodes c 0 0 _ he with ⟨l, s, t, hJ⟩ | ⟨q, hJ⟩ | ⟨q, hJ⟩ | ⟨q, hJ⟩ <;>
        simp only at hJ <;> subst hJ
      · simp only [nodeTok, CExpr.tokens, List.headD_cons, ifProgram_run, andP_run, isNatProgram_run, Program.comp_run,
          projectFirst_run, projectSecond_run, entProgram_run, inProgram_run, hst, islStripB, islWalk, notP_run,
          Program.fanout_run, optionGetD_run, natProgram_run, constant_run, decide_true, Bool.true_and]
        by_cases hs : slLP.run l = true
        · simp [hs]
        · have hs' : slLP.run l = false := by simpa using hs
          by_cases hd : dlLP.run l = true
          · simp only [hs', hd, Bool.not_false, Bool.and_self, ↓reduceIte, Bool.false_eq_true, and_self,
              obindProgram_run, islLeafDataP_run (inProgram sx) (inProgram vl) ws c _ _ _ (_, z) (by simpa using hsx)
                (by simpa using hvl), islLeafChain_eq]
            simp only [Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run, inProgram_run]
            cases islLeafData ws c o s (kP.run z) <;> simp [optionSome_run]
          · have hd' : dlLP.run l = false := by simpa using hd
            simp [hs', hd', constant_run]
      all_goals simp [nodeTok, CExpr.tokens, ifProgram_run, andP_run, isNatProgram_run, islStripB, islWalk, constant_run,
        optionGetD_run]

end Prog

end SymPlGH.Paper.Section14Record
