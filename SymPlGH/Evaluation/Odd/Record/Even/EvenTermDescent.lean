module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenTermOpsProgram

/-!
# The prefix and the suffix of a term as programs

Lemma 14.37. The descents along a term (`termTakeStep`, `termDropStep`) as
programs (`termTakeStepProgram`, `termDropStepProgram`), and the descents themselves as capped folds with one step per token of
the term (`termTakeProgram`, `termDropProgram`). On the terms without the slots of the duplications of COPY they give the tokens
of `DecoSel.take` and `DecoSel.drop` (`termTakeProgram_run`, `termDropProgram_run`).

Every state of a descent satisfies `TStateOK`: the current subterm, the kept tokens and the kept concatenations are
tokens of the term or concatenations, the current subterm and the kept tokens are at most as many as the tokens of
the term, and the final piece has at most four tokens per node of the program and one more, each of size linear in
the program and the tokens of the term. So every state has size quadratic in the input (`tstate_size_le`), and the
cap of the fold is never reached (`tDescentProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Record.Direct (DecoProgram DecoNode Letter decoNodeBits decoProgramBits)
open SymPlGH.Record.Direct.CompileProg (NB BB LNB ifProgram ifProgram_run lensOf lensOf_getD)

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}

/-- The encoding of the state of a descent along a term. -/
abbrev tstateBits (R : RecordDatum L) : BitEncoding (TState R) :=
  prodBitEncoding BB (prodBitEncoding (termBits R) (prodBitEncoding NB (prodBitEncoding (termBits R)
    (prodBitEncoding (termBits R) (termBits R)))))

/-- The input of a step of a descent along a term. -/
abbrev TIn (R : RecordDatum L) := DCtx R × TState R

/-- The encoding of the input of a step of a descent along a term. -/
abbrev tinBits (R : RecordDatum L) : BitEncoding (TIn R) := prodBitEncoding (dctxBits R) (tstateBits R)

section Fields

/-- The fields of a step of a descent along a term. -/
def tC : Program (TIn R) (DCtx R) (tinBits R) (dctxBits R) := projectFirst _ _
/-- The node lengths of the context of a descent step. -/
def tLens : Program (TIn R) (List ℕ) (tinBits R) LNB :=
  (projectFirst LNB _).comp ((projectSecond decoProgramBits _).comp tC)
/-- Whether the descent is finished. -/
def tDone : Program (TIn R) Bool (tinBits R) BB :=
  (projectFirst BB _).comp (projectSecond (dctxBits R) (tstateBits R))
/-- The tokens of the current subterm of the descent. -/
def tSig : Program (TIn R) (List (Tok R)) (tinBits R) (termBits R) :=
  (projectFirst (termBits R) _).comp ((projectSecond BB _).comp (projectSecond (dctxBits R) (tstateBits R)))
/-- The number of letters still to cut. -/
def tCut : Program (TIn R) ℕ (tinBits R) NB :=
  (projectFirst NB _).comp ((projectSecond (termBits R) _).comp ((projectSecond BB _).comp
    (projectSecond (dctxBits R) (tstateBits R))))
/-- The kept tokens of the descent. -/
def tAcc : Program (TIn R) (List (Tok R)) (tinBits R) (termBits R) :=
  (projectFirst (termBits R) _).comp ((projectSecond NB _).comp ((projectSecond (termBits R) _).comp
    ((projectSecond BB _).comp (projectSecond (dctxBits R) (tstateBits R)))))
/-- The concatenation tokens of the descent, one per kept subterm. -/
def tK : Program (TIn R) (List (Tok R)) (tinBits R) (termBits R) :=
  (projectFirst (termBits R) _).comp ((projectSecond (termBits R) _).comp ((projectSecond NB _).comp
    ((projectSecond (termBits R) _).comp ((projectSecond BB _).comp (projectSecond (dctxBits R) (tstateBits R))))))
/-- The final piece of the descent. -/
def tFin : Program (TIn R) (List (Tok R)) (tinBits R) (termBits R) :=
  (projectSecond (termBits R) (termBits R)).comp ((projectSecond (termBits R) _).comp ((projectSecond NB _).comp
    ((projectSecond (termBits R) _).comp ((projectSecond BB _).comp (projectSecond (dctxBits R) (tstateBits R))))))

/-- The context program returns the context of the descent step. -/
@[simp] theorem tC_run (x : TIn R) : (tC (R := R)).run x = x.1 := rfl
/-- The lengths program returns the node lengths of the context. -/
@[simp] theorem tLens_run (x : TIn R) : (tLens (R := R)).run x = x.1.2.1 := rfl
/-- The finished program returns the finished flag of the state. -/
@[simp] theorem tDone_run (x : TIn R) : (tDone (R := R)).run x = x.2.1 := rfl
/-- The subterm program returns the tokens of the current subterm. -/
@[simp] theorem tSig_run (x : TIn R) : (tSig (R := R)).run x = x.2.2.1 := rfl
/-- The cut program returns the number of letters still to cut. -/
@[simp] theorem tCut_run (x : TIn R) : (tCut (R := R)).run x = x.2.2.2.1 := rfl
/-- The kept tokens program returns the kept tokens. -/
@[simp] theorem tAcc_run (x : TIn R) : (tAcc (R := R)).run x = x.2.2.2.2.1 := rfl
/-- The concatenation tokens program returns the concatenation tokens of the state. -/
@[simp] theorem tK_run (x : TIn R) : (tK (R := R)).run x = x.2.2.2.2.2.1 := rfl
/-- The final piece program returns the final piece. -/
@[simp] theorem tFin_run (x : TIn R) : (tFin (R := R)).run x = x.2.2.2.2.2.2 := rfl

/-- A state of a descent along a term from its fields. -/
def mkTSt (dn : Program (TIn R) Bool (tinBits R) BB) (σ : Program (TIn R) (List (Tok R)) (tinBits R) (termBits R))
    (c : Program (TIn R) ℕ (tinBits R) NB) (acc : Program (TIn R) (List (Tok R)) (tinBits R) (termBits R))
    (k : Program (TIn R) (List (Tok R)) (tinBits R) (termBits R))
    (fin : Program (TIn R) (List (Tok R)) (tinBits R) (termBits R)) :
    Program (TIn R) (TState R) (tinBits R) (tstateBits R) :=
  dn.fanout (σ.fanout (c.fanout (acc.fanout (k.fanout fin))))

/-- The state built from field programs is the tuple of their values. -/
@[simp] theorem mkTSt_run (dn : Program (TIn R) Bool (tinBits R) BB)
    (σ : Program (TIn R) (List (Tok R)) (tinBits R) (termBits R)) (c : Program (TIn R) ℕ (tinBits R) NB)
    (acc : Program (TIn R) (List (Tok R)) (tinBits R) (termBits R))
    (k : Program (TIn R) (List (Tok R)) (tinBits R) (termBits R))
    (fin : Program (TIn R) (List (Tok R)) (tinBits R) (termBits R)) (x : TIn R) :
    (mkTSt dn σ c acc k fin).run x = (dn.run x, σ.run x, c.run x, acc.run x, k.run x, fin.run x) := rfl

/-- The last token of the current subterm, its first token, the two children of a concatenation and the length
of the first child. -/
def tLast : Program (TIn R) (Tok R) (tinBits R) (tokBits R) :=
  getDP (subP ((lengthFramedList (tokBits R)).comp tSig) (constant _ NB 1)) tSig default
/-- The first token of the current subterm. -/
def tFirst : Program (TIn R) (Tok R) (tinBits R) (tokBits R) := getDP (constant _ NB 0) tSig default
/-- The current subterm without its last token. -/
def tBody : Program (TIn R) (List (Tok R)) (tinBits R) (termBits R) := (dropLastFramedList (tokBits R)).comp tSig
/-- The split point of the body of a concatenation: the number of tokens of its first child. -/
def tSplit : Program (TIn R) ℕ (tinBits R) NB := (splitProgram decoKindProgram).comp tBody
/-- The tokens of the first child of a concatenation. -/
def tLeft : Program (TIn R) (List (Tok R)) (tinBits R) (termBits R) :=
  (takeFramedList (tokBits R)).comp (tSplit.fanout tBody)
/-- The tokens of the second child of a concatenation. -/
def tRight : Program (TIn R) (List (Tok R)) (tinBits R) (termBits R) :=
  (dropVariableFramedList (tokBits R)).comp (tSplit.fanout tBody)
/-- The number of letters of the first child of a concatenation. -/
def tLeftLen : Program (TIn R) ℕ (tinBits R) NB := termLenProgram.comp (tLens.fanout tLeft)

/-- The head of a list of tokens with a default is its entry at `0` with that default. -/
theorem headD_eq_getD (σ : List (Tok R)) : σ.headD default = σ.getD 0 default :=
  List.headD_eq_getD

/-- The last token program returns the last token of the current subterm. -/
@[simp] theorem tLast_run (x : TIn R) : (tLast (R := R)).run x = x.2.2.1.getD (x.2.2.1.length - 1) default := by
  simp [tLast]
/-- The first token program returns the first token of the current subterm. -/
@[simp] theorem tFirst_run (x : TIn R) : (tFirst (R := R)).run x = x.2.2.1.headD default := by
  simp only [tFirst, getDP_run, constant_run, tSig_run]
  rw [headD_eq_getD]
/-- The first child program returns the left tokens of the current subterm. -/
@[simp] theorem tLeft_run (x : TIn R) : (tLeft (R := R)).run x = leftToks x.2.2.1 := by
  simp [tLeft, tSplit, tBody, leftToks, splitProgram_run decoKindProgram_run]
/-- The second child program returns the right tokens of the current subterm. -/
@[simp] theorem tRight_run (x : TIn R) : (tRight (R := R)).run x = rightToks x.2.2.1 := by
  simp [tRight, tSplit, tBody, rightToks, splitProgram_run decoKindProgram_run]
/-- The program of the length of the first child returns the number of letters of the left tokens. -/
@[simp] theorem tLeftLen_run (x : TIn R) : (tLeftLen (R := R)).run x = termLen x.1.2.1 (leftToks x.2.2.1) := by
  simp [tLeftLen]

end Fields

section Steps

variable (R) in
/-- **One step of the descent of a prefix along a term** as a program. -/
def termTakeStepProgram : Program (TIn R) (TState R) (tinBits R) (tstateBits R) :=
  let T : Program (TIn R) Bool (tinBits R) BB := constant _ BB true
  let F : Program (TIn R) Bool (tinBits R) BB := constant _ BB false
  let t := tFirst (R := R)
  let litP : Program (TIn R) (List (Tok R)) (tinBits R) (termBits R) :=
    singleProgram (mkTok (constant _ NB 0) ((takeFramedList slotBits).comp (tCut.fanout (tokSel t))) (constant _ NB 0)
      (constant _ permsBits default) (constant _ BB false))
  let refP : Program (TIn R) (List (Tok R)) (tinBits R) (termBits R) :=
    (refTakeProgram R).comp (tC.fanout ((tokNode t).fanout ((tokMember t).fanout ((tokOrient t).fanout tCut))))
  let leafP := ifProgram (isNatProgram (tokTag t) 0) litP (ifProgram (isNatProgram (tokTag t) 1) refP (constant _ (termBits R) [litTok []]))
  ifProgram tDone (projectSecond (dctxBits R) (tstateBits R))
    (ifProgram (isNatProgram (tokTag tLast) 2)
      (ifProgram (leP tCut tLeftLen) (mkTSt F tLeft tCut tAcc tK tFin)
        (mkTSt F tRight (subP tCut tLeftLen) (appP tAcc tLeft) (consP (constant _ (tokBits R) catTok) tK) tFin))
      (mkTSt T tSig tCut tAcc tK leafP))

/-- The step program of the prefix of a term computes the prefix step. -/
theorem termTakeStepProgram_run (C : DCtx R) (st : TState R) : (termTakeStepProgram R).run (C, st) = termTakeStep C st := by
  obtain ⟨dn, σ, c, acc, k, fin⟩ := st
  cases dn
  · simp only [termTakeStepProgram, ifProgram_run, tDone_run, isNatProgram_run, tokTag_run, tLast_run, leP_run, tCut_run,
      tLeftLen_run, mkTSt_run, tLeft_run, tRight_run, subP_run, appP_run, consP_run, tAcc_run, tK_run, tFin_run,
      tSig_run, constant_run, termTakeStep, IsCatTok]
    simp only [List.getD_eq_getElem?_getD, List.headD_eq_head?_getD]
    by_cases hc : (σ[σ.length - 1]?.getD default).1 = 2
    · simp [hc]
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, leafTake]
      simp only [Program.comp_run, Program.fanout_run, singleProgram_run, mkTok_run, tFirst_run, tokSel_run, tokNode_run,
        tokMember_run, tokOrient_run, tC_run, tCut_run, constant_run]
      simp only [List.headD_eq_head?_getD]
      by_cases h0 : (σ.head?.getD default).1 = 0
      · simp [h0, litTok]
      · by_cases h1 : (σ.head?.getD default).1 = 1
        · simp [h1]
        · simp [h0, h1]
  · simp [termTakeStepProgram, termTakeStep]

variable (R) in
/-- **One step of the descent of a suffix along a term** as a program. -/
def termDropStepProgram : Program (TIn R) (TState R) (tinBits R) (tstateBits R) :=
  let T : Program (TIn R) Bool (tinBits R) BB := constant _ BB true
  let F : Program (TIn R) Bool (tinBits R) BB := constant _ BB false
  let t := tFirst (R := R)
  let litP : Program (TIn R) (List (Tok R)) (tinBits R) (termBits R) :=
    singleProgram (mkTok (constant _ NB 0) ((dropVariableFramedList slotBits).comp (tCut.fanout (tokSel t)))
      (constant _ NB 0) (constant _ permsBits default) (constant _ BB false))
  let refP : Program (TIn R) (List (Tok R)) (tinBits R) (termBits R) :=
    (refDropProgram R).comp (tC.fanout ((tokNode t).fanout ((tokMember t).fanout ((tokOrient t).fanout tCut))))
  let leafP := ifProgram (isNatProgram (tokTag t) 0) litP (ifProgram (isNatProgram (tokTag t) 1) refP (constant _ (termBits R) [litTok []]))
  ifProgram tDone (projectSecond (dctxBits R) (tstateBits R))
    (ifProgram (isNatProgram (tokTag tLast) 2)
      (ifProgram (leP tLeftLen tCut) (mkTSt F tRight (subP tCut tLeftLen) tAcc tK tFin)
        (mkTSt F tLeft tCut (appP tRight (consP (constant _ (tokBits R) catTok) tAcc)) tK tFin))
      (mkTSt T tSig tCut tAcc tK leafP))

/-- The step program of the suffix of a term computes the suffix step. -/
theorem termDropStepProgram_run (C : DCtx R) (st : TState R) : (termDropStepProgram R).run (C, st) = termDropStep C st := by
  obtain ⟨dn, σ, c, acc, k, fin⟩ := st
  cases dn
  · simp only [termDropStepProgram, ifProgram_run, tDone_run, isNatProgram_run, tokTag_run, tLast_run, leP_run, tCut_run,
      tLeftLen_run, mkTSt_run, tLeft_run, tRight_run, subP_run, appP_run, consP_run, tAcc_run, tK_run, tFin_run,
      tSig_run, constant_run, termDropStep, IsCatTok]
    simp only [List.getD_eq_getElem?_getD, List.headD_eq_head?_getD]
    by_cases hc : (σ[σ.length - 1]?.getD default).1 = 2
    · simp [hc]
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, leafDrop]
      simp only [Program.comp_run, Program.fanout_run, singleProgram_run, mkTok_run, tFirst_run, tokSel_run, tokNode_run,
        tokMember_run, tokOrient_run, tC_run, tCut_run, constant_run]
      simp only [List.headD_eq_head?_getD]
      by_cases h0 : (σ.head?.getD default).1 = 0
      · simp [h0, litTok]
      · by_cases h1 : (σ.head?.getD default).1 = 1
        · simp [h1]
        · simp [h0, h1]
  · simp [termDropStepProgram, termDropStep]

end Steps

/-! ## The outputs of the descents along the program are small -/

section Small

/-- The iterate of a descent along the program keeps the invariant. -/
theorem iterate_ok {F : DCtx R → RState R → RState R}
    (hok : ∀ (C : DCtx R) (M m₀ k : ℕ), decoProgramBits.size C.1 ≤ M → ∀ st, RStateOK M m₀ k st →
      RStateOK M m₀ (k + 1) (F C st))
    (C : DCtx R) {M : ℕ} (hM : decoProgramBits.size C.1 ≤ M) (i : ℕ) (hi : natBitEncoding.size i ≤ M) (g : R.Perms)
    (b : Bool) (m : ℕ) : ∀ k, RStateOK M m k ((F C)^[k] (false, i, g, b, m, [], []))
  | 0 => rStateOK_mk hi le_rfl (by simp) (by simp) (by simp) (by simp)
  | k + 1 => by
      rw [Function.iterate_succ_apply']
      exact hok C M m k hM _ (iterate_ok hok C hM i hi g b m k)

/-- **The prefix of a node is made of small tokens**, at most four per node of the program and one more. -/
theorem refTakeProgram_small (C : DCtx R) {M : ℕ} (hM : decoProgramBits.size C.1 ≤ M) (i : ℕ)
    (hi : natBitEncoding.size i ≤ M) (g : R.Perms) (b : Bool) (m : ℕ) :
    (∀ t ∈ (refTakeProgram R).run (C, (i, g, b, m)), SmallTok M t) ∧
      ((refTakeProgram R).run (C, (i, g, b, m))).length ≤ 4 * (C.1.length + 1) + 1 := by
  have h := descentProgram_run (stepP := refTakeStepProgram R) (F := refTakeStep) (fun C st => refTakeStepProgram_run C st)
    (fun C M m₀ k hM st h => refTakeStep_ok C hM st h) C i g b m
  have inv := iterate_ok (F := refTakeStep) (fun C M m₀ k hM st h => refTakeStep_ok C hM st h) C hM i hi g b m
    (C.1.length + 1)
  simp only [refTakeProgram, Program.comp_run, h, takeOutProgram_run]
  generalize (refTakeStep C)^[C.1.length + 1] (false, i, g, b, m, [], []) = st at inv
  obtain ⟨_, _, ha, hat, hft, hf⟩ := inv
  refine ⟨fun t ht => ?_, ?_⟩
  · simp only [takeOut, List.mem_append, List.mem_replicate] at ht
    rcases ht with (ht | ht) | ⟨_, rfl⟩
    · exact hat t ht
    · exact hft t ht
    · exact smallTok_catTok M
  · simp only [takeOut, List.length_append, List.length_replicate]
    omega

/-- **The suffix of a node is made of small tokens**, at most two per node of the program and one more. -/
theorem refDropProgram_small (C : DCtx R) {M : ℕ} (hM : decoProgramBits.size C.1 ≤ M) (i : ℕ)
    (hi : natBitEncoding.size i ≤ M) (g : R.Perms) (b : Bool) (m : ℕ) :
    (∀ t ∈ (refDropProgram R).run (C, (i, g, b, m)), SmallTok M t) ∧
      ((refDropProgram R).run (C, (i, g, b, m))).length ≤ 4 * (C.1.length + 1) + 1 := by
  have h := descentProgram_run (stepP := refDropStepProgram R) (F := refDropStep) (fun C st => refDropStepProgram_run C st)
    (fun C M m₀ k hM st h => refDropStep_ok C hM st h) C i g b m
  have inv := iterate_ok (F := refDropStep) (fun C M m₀ k hM st h => refDropStep_ok C hM st h) C hM i hi g b m
    (C.1.length + 1)
  simp only [refDropProgram, Program.comp_run, h, dropOutProgram_run]
  generalize (refDropStep C)^[C.1.length + 1] (false, i, g, b, m, [], []) = st at inv
  obtain ⟨_, _, ha, hat, hft, hf⟩ := inv
  refine ⟨fun t ht => ?_, ?_⟩
  · simp only [dropOut, List.mem_append] at ht
    rcases ht with ht | ht
    · exact hft t ht
    · exact hat t ht
  · simp only [dropOut, List.length_append]
    omega

/-- The size of the token of an explicit word. -/
theorem litTok_size (s : SelWord R) : (tokBits R).size (litTok s) ≤ 2 * selWordBits.size s + 2 * permsSize R + 10 := by
  have hp := permsBits_size_le (R := R) default
  simp only [litTok, tokBits, decoTokBits, prodBitEncoding_size, boolBitEncoding_size]
  have h0 : natBitEncoding.size 0 = 0 := rfl
  omega

/-- A bound on the tokens of the leaf pieces of the descents along a term. -/
def leafBound (R : RecordDatum L) (M S : ℕ) : ℕ := 2 * M + 2 * S + 2 * permsSize R + 40

/-- The prefix of one token has tokens of size at most `leafBound` and at most `4 * (n + 1) + 1` tokens, for `n` the
number of nodes. -/
theorem leafTake_bound (C : DCtx R) {M S : ℕ} (hM : decoProgramBits.size C.1 ≤ M) (c : ℕ) (t : Tok R)
    (ht : (tokBits R).size t ≤ S) (hS : S ≤ M) :
    (∀ t' ∈ leafTake C c t, (tokBits R).size t' ≤ leafBound R M S) ∧
      (leafTake C c t).length ≤ 4 * (C.1.length + 1) + 1 := by
  have hl : ∀ s : SelWord R, selWordBits.size s ≤ S → (tokBits R).size (litTok s) ≤ leafBound R M S := by
    intro s hs; have := litTok_size s; simp only [leafBound]; omega
  have hsel : selWordBits.size t.2.1 ≤ S := by
    obtain ⟨a, s, i, g, b⟩ := t
    simp only [tokBits, decoTokBits, prodBitEncoding_size] at ht ⊢
    omega
  have hi : natBitEncoding.size t.2.2.1 ≤ M := by
    obtain ⟨a, s, i, g, b⟩ := t
    simp only [tokBits, decoTokBits, prodBitEncoding_size] at ht ⊢
    omega
  unfold leafTake
  split_ifs
  · refine ⟨fun t' ht' => ?_, by simp⟩
    simp only [List.mem_singleton] at ht'
    subst ht'
    exact hl _ ((by simpa [selWordBits] using listBitEncoding_size_take_le slotBits t.2.1 c : selWordBits.size (t.2.1.take c) ≤ selWordBits.size t.2.1).trans hsel)
  · obtain ⟨h1, h2⟩ := refTakeProgram_small C hM t.2.2.1 hi t.2.2.2.1 t.2.2.2.2 c
    refine ⟨fun t' ht' => (smallTok_size (h1 t' ht')).trans (by simp only [leafBound]; omega), h2⟩
  · refine ⟨fun t' ht' => ?_, by simp⟩
    simp only [List.mem_singleton] at ht'
    subst ht'
    have h2 : selWordBits.size ([] : SelWord R) = 2 := by
      simp [selWordBits, listBitEncoding_size, listEncodingTokenCount]
    have := litTok_size (R := R) []
    simp only [leafBound]
    omega

/-- The suffix of one token has tokens of size at most `leafBound` and at most `4 * (n + 1) + 1` tokens, for `n` the
number of nodes. -/
theorem leafDrop_bound (C : DCtx R) {M S : ℕ} (hM : decoProgramBits.size C.1 ≤ M) (c : ℕ) (t : Tok R)
    (ht : (tokBits R).size t ≤ S) (hS : S ≤ M) :
    (∀ t' ∈ leafDrop C c t, (tokBits R).size t' ≤ leafBound R M S) ∧
      (leafDrop C c t).length ≤ 4 * (C.1.length + 1) + 1 := by
  have hl : ∀ s : SelWord R, selWordBits.size s ≤ S → (tokBits R).size (litTok s) ≤ leafBound R M S := by
    intro s hs; have := litTok_size s; simp only [leafBound]; omega
  have hsel : selWordBits.size t.2.1 ≤ S := by
    obtain ⟨a, s, i, g, b⟩ := t
    simp only [tokBits, decoTokBits, prodBitEncoding_size] at ht ⊢
    omega
  have hi : natBitEncoding.size t.2.2.1 ≤ M := by
    obtain ⟨a, s, i, g, b⟩ := t
    simp only [tokBits, decoTokBits, prodBitEncoding_size] at ht ⊢
    omega
  unfold leafDrop
  split_ifs
  · refine ⟨fun t' ht' => ?_, by simp⟩
    simp only [List.mem_singleton] at ht'
    subst ht'
    exact hl _ ((by simpa [selWordBits] using listBitEncoding_size_drop_le slotBits t.2.1 c : selWordBits.size (t.2.1.drop c) ≤ selWordBits.size t.2.1).trans hsel)
  · obtain ⟨h1, h2⟩ := refDropProgram_small C hM t.2.2.1 hi t.2.2.2.1 t.2.2.2.2 c
    refine ⟨fun t' ht' => (smallTok_size (h1 t' ht')).trans (by simp only [leafBound]; omega), h2⟩
  · refine ⟨fun t' ht' => ?_, by simp⟩
    simp only [List.mem_singleton] at ht'
    subst ht'
    have h2 : selWordBits.size ([] : SelWord R) = 2 := by
      simp [selWordBits, listBitEncoding_size, listEncodingTokenCount]
    have := litTok_size (R := R) []
    simp only [leafBound]
    omega

end Small

/-! ## The invariant of the descents along a term -/

section Invariant

/-- **The invariant of a descent along a term** `τ₀`: the current subterm, the kept tokens and the kept
concatenations are tokens of `τ₀` or concatenations, the current subterm and the kept tokens are together at most as
many as the tokens of `τ₀`, the number of letters is at most the given one, at most `k` concatenations are kept, and
the final piece has at most `F` tokens, each of size at most `B`. -/
def TStateOK (τ₀ : List (Tok R)) (B F c₀ k : ℕ) (st : TState R) : Prop :=
  (∀ t ∈ st.2.1 ++ st.2.2.2.1 ++ st.2.2.2.2.1, t ∈ τ₀ ∨ t = catTok) ∧
    st.2.1.length + st.2.2.2.1.length ≤ τ₀.length ∧ st.2.2.1 ≤ c₀ ∧ st.2.2.2.2.1.length ≤ k ∧
    (∀ t ∈ st.2.2.2.2.2, (tokBits R).size t ≤ B) ∧ st.2.2.2.2.2.length ≤ F

/-- The empty list is not the list of tokens of a concatenation. -/
theorem not_isCatTok_nil : ¬ IsCatTok ([] : List (Tok R)) := by
  intro h
  change (0 : ℕ) = 2 at h
  omega

/-- The children of a concatenation are made of its tokens, and are shorter. -/
theorem leftToks_sub (σ : List (Tok R)) (hσ : IsCatTok σ) : (∀ t ∈ leftToks σ, t ∈ σ) ∧
    (∀ t ∈ rightToks σ, t ∈ σ) ∧ (leftToks σ).length + (rightToks σ).length + 1 ≤ σ.length := by
  rcases σ.eq_nil_or_concat with rfl | ⟨l, a, rfl⟩
  · exact absurd hσ not_isCatTok_nil
  · rw [List.concat_eq_append]
    refine ⟨fun t ht => ?_, fun t ht => ?_, ?_⟩
    · unfold leftToks at ht
      rw [List.dropLast_concat] at ht
      exact List.mem_append_left _ (List.mem_of_mem_take ht)
    · unfold rightToks at ht
      rw [List.dropLast_concat] at ht
      exact List.mem_append_left _ (List.mem_of_mem_drop ht)
    · unfold leftToks rightToks
      rw [List.dropLast_concat]
      simp only [List.length_take, List.length_drop, List.length_append, List.length_singleton]
      omega

/-- The bounds under which the descents along a term keep their invariant: the program has at most `M` bits, and
the tokens of the term, the default token and the concatenation token at most `S ≤ M` bits. -/
def TBounds (C : DCtx R) (τ₀ : List (Tok R)) (M S : ℕ) : Prop :=
  decoProgramBits.size C.1 ≤ M ∧ (∀ t ∈ τ₀, (tokBits R).size t ≤ S) ∧ S ≤ M ∧ (tokBits R).size default ≤ S ∧
    (tokBits R).size catTok ≤ S

/-- The first token of a part of the term is small. -/
theorem headD_size {C : DCtx R} {τ₀ σ : List (Tok R)} {M S : ℕ} (hb : TBounds C τ₀ M S)
    (hσ : ∀ t ∈ σ, t ∈ τ₀ ∨ t = catTok) : (tokBits R).size (σ.headD default) ≤ S := by
  obtain ⟨_, hS, _, hd, hcat⟩ := hb
  cases σ with
  | nil => exact hd
  | cons a σ =>
      rcases hσ a List.mem_cons_self with h | h
      · exact hS a h
      · rw [List.headD_cons, h]; exact hcat

/-- The leaf step of a descent keeps the invariant. -/
theorem leaf_ok (τ₀ : List (Tok R)) {B F c₀ k : ℕ} (σ acc cats fin fin' : List (Tok R)) (c : ℕ)
    (h : TStateOK τ₀ B F c₀ k (false, σ, c, acc, cats, fin)) (hfb : ∀ t ∈ fin', (tokBits R).size t ≤ B)
    (hfl : fin'.length ≤ F) : TStateOK τ₀ B F c₀ (k + 1) (true, σ, c, acc, cats, fin') := by
  obtain ⟨hmem, hlen, hc, hk, -, -⟩ := h
  exact ⟨hmem, hlen, hc, by simp only at hk ⊢; omega, hfb, hfl⟩

/-- **The descent of a prefix along a term keeps the invariant.** -/
theorem termTakeStep_ok (C : DCtx R) (τ₀ : List (Tok R)) {M S c₀ k : ℕ} (hb : TBounds C τ₀ M S) (st : TState R)
    (h : TStateOK τ₀ (leafBound R M S) (4 * (C.1.length + 1) + 1) c₀ k st) :
    TStateOK τ₀ (leafBound R M S) (4 * (C.1.length + 1) + 1) c₀ (k + 1) (termTakeStep C st) := by
  obtain ⟨dn, σ, c, acc, cats, fin⟩ := st
  have h0 := h
  obtain ⟨hmem, hlen, hc, hk, hfb, hfl⟩ := h
  simp only at hmem hlen hc hk hfb hfl
  have hσ : ∀ t ∈ σ, t ∈ τ₀ ∨ t = catTok := fun t ht => hmem t (by simp [ht])
  have hacc : ∀ t ∈ acc, t ∈ τ₀ ∨ t = catTok := fun t ht => hmem t (by simp [ht])
  have hcats : ∀ t ∈ cats, t ∈ τ₀ ∨ t = catTok := fun t ht => hmem t (by simp [ht])
  cases dn
  · simp only [termTakeStep, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hcat hle
    · obtain ⟨hl, -, hlr⟩ := leftToks_sub σ hcat
      refine ⟨fun t ht => ?_, by simp only; omega, hc, by simp only; omega, hfb, hfl⟩
      simp only [List.mem_append] at ht
      rcases ht with (ht | ht) | ht
      · exact hσ t (hl t ht)
      · exact hacc t ht
      · exact hcats t ht
    · obtain ⟨hl, hr, hlr⟩ := leftToks_sub σ hcat
      refine ⟨fun t ht => ?_, by simp only [List.length_append]; omega, by simp only; omega,
        by simp only [List.length_cons]; omega, hfb, hfl⟩
      simp only [List.mem_append, List.mem_cons] at ht
      rcases ht with (ht | ht | ht) | ht | ht
      · exact hσ t (hr t ht)
      · exact hacc t ht
      · exact hσ t (hl t ht)
      · exact Or.inr ht
      · exact hcats t ht
    · obtain ⟨b1, b2⟩ := leafTake_bound C hb.1 c (σ.headD default) (headD_size hb hσ) hb.2.2.1
      exact leaf_ok τ₀ σ acc cats fin _ c h0 b1 b2
  · simp only [termTakeStep, ↓reduceIte]
    exact ⟨hmem, hlen, hc, by simp only; omega, hfb, hfl⟩

/-- **The descent of a suffix along a term keeps the invariant.** -/
theorem termDropStep_ok (C : DCtx R) (τ₀ : List (Tok R)) {M S c₀ k : ℕ} (hb : TBounds C τ₀ M S) (st : TState R)
    (h : TStateOK τ₀ (leafBound R M S) (4 * (C.1.length + 1) + 1) c₀ k st) :
    TStateOK τ₀ (leafBound R M S) (4 * (C.1.length + 1) + 1) c₀ (k + 1) (termDropStep C st) := by
  obtain ⟨dn, σ, c, acc, cats, fin⟩ := st
  have h0 := h
  obtain ⟨hmem, hlen, hc, hk, hfb, hfl⟩ := h
  simp only at hmem hlen hc hk hfb hfl
  have hσ : ∀ t ∈ σ, t ∈ τ₀ ∨ t = catTok := fun t ht => hmem t (by simp [ht])
  have hacc : ∀ t ∈ acc, t ∈ τ₀ ∨ t = catTok := fun t ht => hmem t (by simp [ht])
  have hcats : ∀ t ∈ cats, t ∈ τ₀ ∨ t = catTok := fun t ht => hmem t (by simp [ht])
  cases dn
  · simp only [termDropStep, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hcat hle
    · obtain ⟨-, hr, hlr⟩ := leftToks_sub σ hcat
      refine ⟨fun t ht => ?_, by simp only; omega, by simp only; omega, by simp only; omega, hfb, hfl⟩
      simp only [List.mem_append] at ht
      rcases ht with (ht | ht) | ht
      · exact hσ t (hr t ht)
      · exact hacc t ht
      · exact hcats t ht
    · obtain ⟨hl, hr, hlr⟩ := leftToks_sub σ hcat
      refine ⟨fun t ht => ?_, by simp only [List.length_append, List.length_cons]; omega, hc,
        by simp only; omega, hfb, hfl⟩
      simp only [List.mem_append, List.mem_cons] at ht
      rcases ht with (ht | ht | ht | ht) | ht
      · exact hσ t (hl t ht)
      · exact hσ t (hr t ht)
      · exact Or.inr ht
      · exact hacc t ht
      · exact hcats t ht
    · obtain ⟨b1, b2⟩ := leafDrop_bound C hb.1 c (σ.headD default) (headD_size hb hσ) hb.2.2.1
      exact leaf_ok τ₀ σ acc cats fin _ c h0 b1 b2
  · simp only [termDropStep, ↓reduceIte]
    exact ⟨hmem, hlen, hc, by simp only; omega, hfb, hfl⟩

/-- The size of a state of a descent along a term. -/
theorem tstate_size_eq (st : TState R) : (tstateBits R).size st = 2 * 1 + 1 + (2 * (termBits R).size st.2.1 + 1 +
    (2 * natBitEncoding.size st.2.2.1 + 1 + (2 * (termBits R).size st.2.2.2.1 + 1 +
      (2 * (termBits R).size st.2.2.2.2.1 + 1 + (termBits R).size st.2.2.2.2.2)))) := by
  simp only [tstateBits, prodBitEncoding_size]
  rfl

/-- **The states of a descent along a term satisfying the invariant are small.** -/
theorem tstate_size_le {τ₀ : List (Tok R)} {S B F c₀ k : ℕ} (hS : ∀ t ∈ τ₀, (tokBits R).size t ≤ S)
    (hcat : (tokBits R).size catTok ≤ S) {st : TState R} (h : TStateOK τ₀ B F c₀ k st) :
    (tstateBits R).size st ≤ 4 * (τ₀.length * (S + 1)) + 4 * (k * (S + 1)) + 2 * (F * (B + 1)) +
      2 * natBitEncoding.size c₀ + 30 := by
  obtain ⟨dn, σ, c, acc, cats, fin⟩ := st
  obtain ⟨hmem, hlen, hc, hk, hfb, hfl⟩ := h
  simp only at hmem hlen hc hk hfb hfl
  have hsz : ∀ t ∈ σ ++ acc ++ cats, (tokBits R).size t ≤ S := fun t ht => by
    rcases hmem t ht with h | rfl
    · exact hS t h
    · exact hcat
  have h1 : (termBits R).size σ ≤ 2 * (σ.length * (S + 1) + 1) :=
    listBitEncoding_size_le (tokBits R) σ S (fun t ht => hsz t (by simp [ht]))
  have h2 : (termBits R).size acc ≤ 2 * (acc.length * (S + 1) + 1) :=
    listBitEncoding_size_le (tokBits R) acc S (fun t ht => hsz t (by simp [ht]))
  have h3 : (termBits R).size cats ≤ 2 * (cats.length * (S + 1) + 1) :=
    listBitEncoding_size_le (tokBits R) cats S (fun t ht => hsz t (by simp [ht]))
  have h4 : (termBits R).size fin ≤ 2 * (fin.length * (B + 1) + 1) := listBitEncoding_size_le (tokBits R) fin B hfb
  have hc' : natBitEncoding.size c ≤ natBitEncoding.size c₀ := natBitEncoding_size_mono hc
  have e1 : σ.length * (S + 1) + acc.length * (S + 1) ≤ τ₀.length * (S + 1) := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hlen
  have e2 : cats.length * (S + 1) ≤ k * (S + 1) := Nat.mul_le_mul_right _ hk
  have e3 : fin.length * (B + 1) ≤ F * (B + 1) := Nat.mul_le_mul_right _ hfl
  rw [tstate_size_eq]
  simp only
  omega

end Invariant

/-! ## The descents along a term as capped folds -/

section Fold

/-- The input of a descent along a term: the context, the tokens of the term and the number of letters. -/
abbrev TQ (R : RecordDatum L) := DCtx R × (List (Tok R) × ℕ)

/-- The encoding of the input of a descent along a term. -/
abbrev tqBits (R : RecordDatum L) : BitEncoding (TQ R) :=
  prodBitEncoding (dctxBits R) (prodBitEncoding (termBits R) NB)

/-- One step of the fold of a descent along a term: the context is kept and the state advanced; the token read is
the fuel. -/
def tDescentStepProgram (stepP : Program (TIn R) (TState R) (tinBits R) (tstateBits R)) :
    Program (TIn R × Tok R) (TIn R) (prodBitEncoding (tinBits R) (tokBits R)) (tinBits R) :=
  let x : Program _ (TIn R) _ (tinBits R) := projectFirst (tinBits R) (tokBits R)
  ((projectFirst (dctxBits R) (tstateBits R)).comp x).fanout (stepP.comp x)

/-- One fold step of a descent along a term keeps the context and runs the step program. -/
@[simp] theorem tDescentStepProgram_run (stepP : Program (TIn R) (TState R) (tinBits R) (tstateBits R)) (x : TIn R)
    (t : Tok R) : (tDescentStepProgram stepP).run (x, t) = (x.1, stepP.run x) := rfl

/-- The first state of a descent along a term. -/
def tDescentInitProgram : Program (TQ R) (TIn R) (tqBits R) (tinBits R) :=
  let q : Program (TQ R) _ (tqBits R) _ := projectSecond (dctxBits R) _
  (projectFirst (dctxBits R) _).fanout ((constant _ BB false).fanout (((projectFirst (termBits R) NB).comp q).fanout
    (((projectSecond (termBits R) NB).comp q).fanout ((constant _ (termBits R) []).fanout
      ((constant _ (termBits R) []).fanout (constant _ (termBits R) []))))))

/-- The initial state of a descent along a term: not finished, the whole term, the cut, and empty kept tokens,
concatenation tokens and final piece. -/
@[simp] theorem tDescentInitProgram_run (C : DCtx R) (ts : List (Tok R)) (c : ℕ) :
    (tDescentInitProgram (R := R)).run (C, (ts, c)) = (C, (false, ts, c, [], [], [])) := rfl

/-- The fuel of a descent along a term: one step per token of the term. -/
def tDescentFuelProgram : Program (TQ R) (List (Tok R)) (tqBits R) (termBits R) :=
  (projectFirst (termBits R) NB).comp (projectSecond (dctxBits R) _)

/-- The reset state of the cap. -/
def tDescentReset (R : RecordDatum L) : TIn R := (([], [], []), (true, [], 0, [], [], []))

/-- The constant of the cap of the descents along a term. -/
def tDescentConst (R : RecordDatum L) : ℕ := 128 * permsSize R + 8000

/-- **A descent along a term**: the state after one step per token of the term. -/
def tDescentProgram (stepP : Program (TIn R) (TState R) (tinBits R) (tstateBits R)) :
    Program (TQ R) (TState R) (tqBits R) (tstateBits R) :=
  (projectSecond (dctxBits R) (tstateBits R)).comp
    ((boundedFold (tinBits R) (tokBits R) (tDescentStepProgram stepP) (tDescentReset R) (tDescentConst R) 2).comp
      (tDescentInitProgram.fanout tDescentFuelProgram))

/-- Folding the step of a descent over `n` tokens iterates the step `n` times at the context. -/
theorem tDescent_foldl (stepP : Program (TIn R) (TState R) (tinBits R) (tstateBits R))
    (F : DCtx R → TState R → TState R) (hF : ∀ C st, stepP.run (C, st) = F C st) :
    ∀ (us : List (Tok R)) (x : TIn R),
      us.foldl (fun s u => (tDescentStepProgram stepP).run (s, u)) x = (x.1, (F x.1)^[us.length] x.2)
  | [], x => rfl
  | u :: us, x => by
      rw [List.foldl_cons, tDescentStepProgram_run, hF, tDescent_foldl stepP F hF us]
      simp only [List.length_cons]
      rw [Function.iterate_succ_apply]

/-- The default token and the concatenation token are small. -/
theorem default_tok_size : (tokBits R).size default ≤ 2 * permsSize R + 20 :=
  (smallTok_size (M := 0) (t := default) ⟨Nat.zero_le 2, rfl, Nat.le_of_eq rfl⟩).trans (by omega)

/-- The concatenation token has encoding size at most `2 * permsSize R + 20`. -/
theorem catTok_size : (tokBits R).size catTok ≤ 2 * permsSize R + 20 :=
  (smallTok_size (smallTok_catTok 0)).trans (by omega)

variable {stepP : Program (TIn R) (TState R) (tinBits R) (tstateBits R)} {F : DCtx R → TState R → TState R}

/-- **A descent along a term is the iterate of its step**, when the step keeps the invariant. -/
theorem tDescentProgram_run (hF : ∀ C st, stepP.run (C, st) = F C st)
    (hok : ∀ (C : DCtx R) (τ₀ : List (Tok R)) (M S c₀ k : ℕ), TBounds C τ₀ M S → ∀ st,
      TStateOK τ₀ (leafBound R M S) (4 * (C.1.length + 1) + 1) c₀ k st →
        TStateOK τ₀ (leafBound R M S) (4 * (C.1.length + 1) + 1) c₀ (k + 1) (F C st))
    (C : DCtx R) (ts : List (Tok R)) (c : ℕ) :
    (tDescentProgram stepP).run (C, (ts, c)) = (F C)^[ts.length] (false, ts, c, [], [], []) := by
  have e1 : (tDescentProgram stepP).run (C, (ts, c)) =
      ((boundedFold (tinBits R) (tokBits R) (tDescentStepProgram stepP) (tDescentReset R) (tDescentConst R) 2).run
        ((C, (false, ts, c, [], [], [])), ts)).2 := by
    simp only [tDescentProgram, Program.comp_run, Program.fanout_run, tDescentInitProgram_run]
    rfl
  rw [e1, boundedFold_run, tDescent_foldl stepP F hF]
  intro consumed remaining hsplit
  set n := (prodBitEncoding (tinBits R) (termBits R)).size ((C, (false, ts, c, [], [], [])), ts)
  have hst : stateAfter (tDescentStepProgram stepP).run (C, (false, ts, c, [], [], [])) consumed =
      (C, (F C)^[consumed.length] (false, ts, c, [], [], [])) := tDescent_foldl stepP F hF consumed _
  rw [hst]
  have en : n = 2 * (2 * (dctxBits R).size C + 1 + (tstateBits R).size (false, ts, c, [], [], [])) + 1 +
      (termBits R).size ts := by
    simp only [n, prodBitEncoding_size]
  have e0 := tstate_size_eq (R := R) (false, ts, c, [], [], [])
  have eC : (dctxBits R).size C = 2 * decoProgramBits.size C.1 + 1 +
      (2 * LNB.size C.2.1 + 1 + (listBitEncoding (permsBits (R := R))).size C.2.2) := by
    simp only [dctxBits, prodBitEncoding_size]
  simp only at e0
  have hCn : (dctxBits R).size C ≤ n := by omega
  have hP : decoProgramBits.size C.1 ≤ n := by omega
  have hcn : natBitEncoding.size c ≤ n := by omega
  have htsn : (termBits R).size ts ≤ n := by omega
  have hts : ts.length ≤ n := (length_le_listBitEncodingSize (tokBits R) ts).trans htsn
  have hk : consumed.length ≤ n := by
    have := congrArg List.length hsplit; simp only [List.length_append] at this; omega
  have hPl : C.1.length ≤ n := (length_le_listBitEncodingSize decoNodeBits C.1).trans hP
  set P := permsSize R with hPdef
  set S := n + 2 * P + 20 with hSdef
  have hb : TBounds C ts S S := ⟨by omega,
    fun t ht => (elementSize_le_listBitEncodingSize (tokBits R) ht).trans (show (termBits R).size ts ≤ S by omega),
    le_rfl, default_tok_size.trans (by omega), catTok_size.trans (by omega)⟩
  have inv : ∀ k : ℕ, TStateOK ts (leafBound R S S) (4 * (C.1.length + 1) + 1) c k
      ((F C)^[k] (false, ts, c, [], [], [])) := by
    intro k
    induction k with
    | zero => exact ⟨fun t ht => Or.inl (by simpa using ht), by simp, le_rfl, by simp, by simp, by simp⟩
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact hok C ts S S c k hb _ ih
  have hsz := tstate_size_le hb.2.1 hb.2.2.2.2 (inv consumed.length)
  have edin : (tinBits R).size (C, (F C)^[consumed.length] (false, ts, c, [], [], [])) =
      2 * (dctxBits R).size C + 1 + (tstateBits R).size ((F C)^[consumed.length] (false, ts, c, [], [], [])) :=
    prodBitEncoding_size _ _ _
  rw [edin]
  have hc' : natBitEncoding.size c ≤ n := hcn
  have m1 : ts.length * (S + 1) ≤ n * (S + 1) := Nat.mul_le_mul_right _ hts
  have m2 : consumed.length * (S + 1) ≤ n * (S + 1) := Nat.mul_le_mul_right _ hk
  have m3 : (4 * (C.1.length + 1) + 1) * (leafBound R S S + 1) ≤ (4 * (n + 1) + 1) * (leafBound R S S + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have x1 : n * (S + 1) = n * n + 2 * (n * P) + 21 * n := by rw [hSdef]; ring
  have x2 : (4 * (n + 1) + 1) * (leafBound R S S + 1) = 16 * (n * n) + 40 * (n * P) + 504 * n + 50 * P + 605 := by
    simp only [leafBound, hSdef, ← hPdef]; ring
  have x3 : tDescentConst R * (n + 1) ^ 2 =
      128 * (P * (n * n)) + 256 * (n * P) + 128 * P + 8000 * (n * n) + 16000 * n + 8000 := by
    simp only [tDescentConst, ← hPdef]; ring
  rw [x3]
  rw [x1] at m1 m2
  rw [x2] at m3
  generalize (tstateBits R).size ((F C)^[consumed.length] (false, ts, c, [], [], [])) = rs at hsz ⊢
  generalize n * n = nn at m1 m2 m3 ⊢
  generalize n * P = nP at m1 m2 m3 ⊢
  generalize P * nn = Pnn
  omega

end Fold

/-! ## The prefix and the suffix of a term -/

section Ops

/-- The tokens of a finished descent of a prefix along a term. -/
def termTakeOutProgram : Program (TState R) (List (Tok R)) (tstateBits R) (termBits R) :=
  let st : Program (TState R) _ (tstateBits R) _ := projectSecond BB _
  let acc : Program (TState R) (List (Tok R)) (tstateBits R) (termBits R) :=
    (projectFirst (termBits R) _).comp ((projectSecond NB _).comp ((projectSecond (termBits R) _).comp st))
  let k : Program (TState R) (List (Tok R)) (tstateBits R) (termBits R) :=
    (projectFirst (termBits R) _).comp ((projectSecond (termBits R) _).comp ((projectSecond NB _).comp
      ((projectSecond (termBits R) _).comp st)))
  let fin : Program (TState R) (List (Tok R)) (tstateBits R) (termBits R) :=
    (projectSecond (termBits R) (termBits R)).comp ((projectSecond (termBits R) _).comp ((projectSecond NB _).comp
      ((projectSecond (termBits R) _).comp st)))
  appP (appP acc fin) k

/-- The output program of the prefix returns the prefix read from the final state. -/
@[simp] theorem termTakeOutProgram_run (st : TState R) : (termTakeOutProgram (R := R)).run st = termTakeOut st := rfl

/-- The tokens of a finished descent of a suffix along a term. -/
def termDropOutProgram : Program (TState R) (List (Tok R)) (tstateBits R) (termBits R) :=
  let st : Program (TState R) _ (tstateBits R) _ := projectSecond BB _
  let acc : Program (TState R) (List (Tok R)) (tstateBits R) (termBits R) :=
    (projectFirst (termBits R) _).comp ((projectSecond NB _).comp ((projectSecond (termBits R) _).comp st))
  let fin : Program (TState R) (List (Tok R)) (tstateBits R) (termBits R) :=
    (projectSecond (termBits R) (termBits R)).comp ((projectSecond (termBits R) _).comp ((projectSecond NB _).comp
      ((projectSecond (termBits R) _).comp st)))
  appP fin acc

/-- The output program of the suffix returns the suffix read from the final state. -/
@[simp] theorem termDropOutProgram_run (st : TState R) : (termDropOutProgram (R := R)).run st = termDropOut st := rfl

variable (R) in
/-- **The tokens of the first `c` letters of a term**, by one descent along the term. -/
def termTakeProgram : Program (TQ R) (List (Tok R)) (tqBits R) (termBits R) :=
  termTakeOutProgram.comp (tDescentProgram (termTakeStepProgram R))

variable (R) in
/-- **The tokens of all but the first `c` letters of a term**, by one descent along the term. -/
def termDropProgram : Program (TQ R) (List (Tok R)) (tqBits R) (termBits R) :=
  termDropOutProgram.comp (tDescentProgram (termDropStepProgram R))

/-- **The program of the prefix of a term** gives the tokens of `DecoSel.take`, on the terms without the slots of
the duplications of COPY. -/
theorem termTakeProgram_run (D : DecoReading R) (C : DCtx R) (hC : C.Fits D) (τ : DecoSel R R.Perms) (hτ : NoDupRef τ)
    (c : ℕ) : (termTakeProgram R).run (C, (τ.tokens, c)) = (DecoSel.take C.1 D c τ).tokens := by
  have h := tDescentProgram_run (stepP := termTakeStepProgram R) (F := termTakeStep) (fun C st => termTakeStepProgram_run C st)
    (fun C τ₀ M S c₀ k hb st h => termTakeStep_ok C τ₀ hb st h) C τ.tokens c
  simp only [termTakeProgram, Program.comp_run, h, termTakeOutProgram_run]
  rw [(termTake_iterate hC τ hτ c [] [] [] τ.tokens.length (by rw [DecoSel.length_tokens])).2]
  simp

/-- **The program of the suffix of a term** gives the tokens of `DecoSel.drop`, on the terms without the slots of
the duplications of COPY. -/
theorem termDropProgram_run (D : DecoReading R) (C : DCtx R) (hC : C.Fits D) (τ : DecoSel R R.Perms) (hτ : NoDupRef τ)
    (c : ℕ) : (termDropProgram R).run (C, (τ.tokens, c)) = (DecoSel.drop C.1 D c τ).tokens := by
  have h := tDescentProgram_run (stepP := termDropStepProgram R) (F := termDropStep) (fun C st => termDropStepProgram_run C st)
    (fun C τ₀ M S c₀ k hb st h => termDropStep_ok C τ₀ hb st h) C τ.tokens c
  simp only [termDropProgram, Program.comp_run, h, termDropOutProgram_run]
  rw [(termDrop_iterate hC τ hτ c [] [] [] τ.tokens.length (by rw [DecoSel.length_tokens])).2]
  simp

end Ops

end SymPlGH.Evaluation.Odd.Record.EvenProg
