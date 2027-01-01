module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryKKOps

/-! Costs of the simple node programs for occurrence keys (Lemma 14.36). -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CompileProg (ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP_run appP_run)

private theorem kCost_shift_pref (p : List Step) (u : ℕ) (ks : KeyList) :
    kCost (prefK p (shiftK u ks)) ≤ kCost ks + NB.size u + 2 + p.length :=
  (kCost_pref _ _).trans (Nat.add_le_add_right (kCost_shift u ks) _)

private theorem kkCost_juxt (A B : KK) (u v n : ℕ) :
    kkCost (prefK [Step.tens_l] (shiftK u A.1) ++ prefK [Step.tens_r, Step.tens_l] (shiftK v B.1),
      shiftK u A.2 ++ prefK (tensRs n) (shiftK v B.2)) ≤
      kkCost A + kkCost B + NB.size u + NB.size v + n + 10 := by
  have hn : (tensRs n).length = n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [tensRs, List.length_cons, ih]
  apply max_le
  · refine (kCost_append _ _).trans ?_
    have ha := kCost_shift_pref [Step.tens_l] u A.1
    have hb := kCost_shift_pref [Step.tens_r, Step.tens_l] v B.1
    simp only [List.length_cons, List.length_nil] at ha hb
    have := kkCost_fst A
    have := kkCost_fst B
    omega
  · refine (kCost_append _ _).trans ?_
    have ha := kCost_shift u A.2
    have hb := kCost_shift_pref (tensRs n) v B.2
    have := kkCost_snd A
    have := kkCost_snd B
    omega

private theorem kkCost_unary (A : KK) (ks : KeyList) (h : kCost ks ≤ kkCost A)
    (u : ℕ) (p : List Step) (hp : p.length ≤ 3) :
    kkCost (prefK p (shiftK u ks), prefK [Step.tens_l] (prefK p (shiftK u ks))) ≤
      kkCost A + NB.size u + 10 := by
  refine (kkCost_disc _).trans ?_
  have := kCost_shift_pref p u ks
  omega

private theorem kkCost_scalar (A : KK) (u : ℕ) :
    kkCost (shiftK u A.1, shiftK u A.2) ≤ kkCost A + NB.size u + 10 := by
  have := kkCost_fst A
  have := kkCost_snd A
  apply max_le
  · refine (kCost_shift _ _).trans ?_
    omega
  · refine (kCost_shift _ _).trans ?_
    omega

private theorem kkCost_mcomp (A B : KK) (u v : ℕ) (b : Bool) :
    let ks := if b then shiftK u A.1 else prefK [Step.compR] (shiftK v B.2)
    kkCost (ks, prefK [Step.tens_l] ks) ≤
      kkCost A + kkCost B + NB.size u + NB.size v + 10 := by
  dsimp only
  refine (kkCost_disc _).trans ?_
  split
  · have := kkCost_fst A
    have := kCost_shift u A.1
    omega
  · have := kkCost_snd B
    have h := kCost_shift_pref [Step.compR] v B.2
    rw [List.length_singleton] at h
    omega

variable {I : Type} {eI : BitEncoding I}
    (offP : Program (I × ℕ × List Step) ℕ (prodBitEncoding eI (prodBitEncoding NB stepsBits)) NB)
    (bodyP : Program (I × ℕ × ℕ) (List Item) (prodBitEncoding eI (prodBitEncoding NB NB)) ItemsB)
    (mcompP : Program (I × ℕ) Bool (prodBitEncoding eI NB) BB)
    (tab : List KK) (i : ℕ) (x : I)

local macro "simplify_key_run" : tactic =>
  `(tactic| simp only [juxtKKP, closeKKP, applyKKP, bendKKP, scalarKKP, mcompKKP, ifProgram_run,
    Program.fanout_run, appP_run, Program.comp_run, getDP_run, projectFirst_run,
    projectSecond_run, constant_run, enodeFieldsP_run, natProgram_run, ENode.fields, List.getD_cons_zero,
    List.getD_cons_succ, shiftWrapKeysP_run, prefKeysP_run, tensRsP_run])

theorem juxtKKP_cost (a b : ℕ) :
    kkCost ((juxtKKP offP bodyP).run (tab, ((true, (i, .juxt a b)), x))) ≤
      kkCost (tab.getD a ([], [])) + kkCost (tab.getD b ([], [])) +
      NB.size (offP.run (x, i, [Step.tens_l])) + NB.size (offP.run (x, i, [Step.tens_r])) +
      (bodyP.run (x, i, a)).length + 10 := by
  simplify_key_run
  exact kkCost_juxt (tab.getD a ([], [])) (tab.getD b ([], []))
    (offP.run (x, i, [Step.tens_l])) (offP.run (x, i, [Step.tens_r])) (bodyP.run (x, i, a)).length

theorem mtensorKKP_cost (a b : ℕ) :
    kkCost ((juxtKKP offP bodyP).run (tab, ((true, (i, .mtensor a b)), x))) ≤
      kkCost (tab.getD a ([], [])) + kkCost (tab.getD b ([], [])) +
      NB.size (offP.run (x, i, [Step.tens_l])) + NB.size (offP.run (x, i, [Step.tens_r])) +
      (bodyP.run (x, i, a)).length + 10 := by
  have h := juxtKKP_cost offP bodyP tab i x a b
  simp only [juxtKKP, Program.fanout_run, appP_run, Program.comp_run,
    getDP_run, projectFirst_run, projectSecond_run, constant_run, enodeFieldsP_run, natProgram_run,
    ENode.fields, prefKeysP_run, tensRsP_run] at h ⊢
  exact h

theorem closeKKP_cost (a n p : ℕ) :
    kkCost ((closeKKP offP).run (tab, ((true, (i, .close a n p)), x))) ≤
      kkCost (tab.getD a ([], [])) + NB.size (offP.run (x, i, [Step.compL])) + 10 := by
  simplify_key_run
  exact kkCost_unary _ _ (kkCost_fst (tab.getD a ([], [])))
    (offP.run (x, i, [Step.compL])) [Step.compL] (by decide)

theorem applyKKP_cost (m a : ℕ) :
    kkCost ((applyKKP offP).run (tab, ((true, (i, .apply m a)), x))) ≤
      kkCost (tab.getD m ([], [])) + NB.size (offP.run (x, i, [Step.compR])) + 10 := by
  simplify_key_run
  exact kkCost_unary _ _ (kkCost_snd (tab.getD m ([], [])))
    (offP.run (x, i, [Step.compR])) [Step.compR] (by decide)

theorem bendKKP_cost (a n : ℕ) :
    kkCost ((bendKKP offP).run (tab, ((true, (i, .bend a n)), x))) ≤
      kkCost (tab.getD a ([], [])) + NB.size (offP.run (x, i, [Step.compR, Step.tens_r])) + 10 := by
  simplify_key_run
  exact kkCost_unary _ _ (kkCost_fst (tab.getD a ([], [])))
    (offP.run (x, i, [Step.compR, Step.tens_r])) [Step.compR, Step.tens_r, Step.tens_l] (by decide)

theorem scalarKKP_cost (c a : ℕ) :
    kkCost ((scalarKKP offP).run (tab, ((true, (i, .scalar c a)), x))) ≤
      kkCost (tab.getD a ([], [])) + NB.size (offP.run (x, i, [])) + 10 := by
  simplify_key_run
  exact kkCost_scalar (tab.getD a ([], [])) (offP.run (x, i, []))

theorem mcompKKP_cost (a b : ℕ) :
    kkCost ((mcompKKP offP mcompP).run (tab, ((true, (i, .mcomp a b)), x))) ≤
      kkCost (tab.getD a ([], [])) + kkCost (tab.getD b ([], [])) +
      NB.size (offP.run (x, i, [Step.compL])) + NB.size (offP.run (x, i, [Step.compR])) + 10 := by
  simplify_key_run
  exact kkCost_mcomp (tab.getD a ([], [])) (tab.getD b ([], []))
    (offP.run (x, i, [Step.compL])) (offP.run (x, i, [Step.compR])) (mcompP.run (x, i))


end SymPlGH.Paper.Section14Composite
