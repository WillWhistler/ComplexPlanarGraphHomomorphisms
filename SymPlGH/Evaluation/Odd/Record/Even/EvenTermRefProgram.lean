module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenTermRef
public import SymPlGH.Util.ArithClose

/-!
# The prefixes and suffixes of a node as programs

Lemma 14.37. The steps of the two descents along the program
(`refTakeStepProgram`, `refDropStepProgram`) and the descents themselves, each a capped fold with one step per node of the
program and one more (`refTakeProgram`, `refDropProgram`), giving the postfix tokens of `DecoSel.refTake` and
`DecoSel.refDrop` (`refTakeProgram_run`, `refDropProgram_run`). Every state holds a node of the program or the given
one, the given number of letters or less, and boundedly many references per step, so it is quadratic in the input
(`RStateOK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Record.Direct (DecoProgram DecoNode DecoLetter DecoWord Letter Word decoNodeBits decoProgramBits
  decoNodeCode)
open SymPlGH.Record.Direct.CompileProg (NB BB LNB ifProgram ifProgram_run decoCodeProgram decoCodeProgram_run lensOf
  lensOf_getD)

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}

/-- The encoding of the state of a descent. -/
abbrev rstateBits (R : RecordDatum L) : BitEncoding (RState R) :=
  prodBitEncoding BB (prodBitEncoding NB (prodBitEncoding (permsBits (R := R)) (prodBitEncoding BB
    (prodBitEncoding NB (prodBitEncoding (termBits R) (termBits R))))))

/-- The input of a step of a descent. -/
abbrev DIn (R : RecordDatum L) := DCtx R × RState R

/-- The encoding of the input of a step of a descent. -/
abbrev dinBits (R : RecordDatum L) : BitEncoding (DIn R) := prodBitEncoding (dctxBits R) (rstateBits R)

section Fields

/-- The fields of the context and the state of a descent as programs. -/
def dP : Program (DIn R) DecoProgram (dinBits R) decoProgramBits :=
  (projectFirst _ _).comp (projectFirst (dctxBits R) (rstateBits R))
/-- The node lengths of the context of a descent. -/
def dLens : Program (DIn R) (List ℕ) (dinBits R) LNB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst (dctxBits R) (rstateBits R)))
/-- The decoration values of the context of a descent. -/
def dVals : Program (DIn R) (List R.Perms) (dinBits R) (listBitEncoding permsBits) :=
  (projectSecond _ _).comp ((projectSecond _ _).comp (projectFirst (dctxBits R) (rstateBits R)))
/-- Whether the descent is finished. -/
def dDone : Program (DIn R) Bool (dinBits R) BB := (projectFirst _ _).comp (projectSecond (dctxBits R) (rstateBits R))
/-- The current node of the descent. -/
def dI : Program (DIn R) ℕ (dinBits R) NB :=
  (projectFirst NB _).comp ((projectSecond BB _).comp (projectSecond (dctxBits R) (rstateBits R)))
/-- The member label of the descent. -/
def dG : Program (DIn R) R.Perms (dinBits R) permsBits :=
  (projectFirst permsBits _).comp ((projectSecond NB _).comp ((projectSecond BB _).comp
    (projectSecond (dctxBits R) (rstateBits R))))
/-- The orientation of the descent. -/
def dB : Program (DIn R) Bool (dinBits R) BB :=
  (projectFirst BB _).comp ((projectSecond (permsBits (R := R)) _).comp ((projectSecond NB _).comp
    ((projectSecond BB _).comp (projectSecond (dctxBits R) (rstateBits R)))))
/-- The number of letters of the descent. -/
def dM : Program (DIn R) ℕ (dinBits R) NB :=
  (projectFirst NB _).comp ((projectSecond BB _).comp ((projectSecond (permsBits (R := R)) _).comp
    ((projectSecond NB _).comp ((projectSecond BB _).comp (projectSecond (dctxBits R) (rstateBits R))))))
/-- The kept references of the descent. -/
def dAcc : Program (DIn R) (List (Tok R)) (dinBits R) (termBits R) :=
  (projectFirst (termBits R) _).comp ((projectSecond NB _).comp ((projectSecond BB _).comp
    ((projectSecond (permsBits (R := R)) _).comp ((projectSecond NB _).comp ((projectSecond BB _).comp
      (projectSecond (dctxBits R) (rstateBits R)))))))
/-- The final piece of the descent. -/
def dFin : Program (DIn R) (List (Tok R)) (dinBits R) (termBits R) :=
  (projectSecond (termBits R) (termBits R)).comp ((projectSecond NB _).comp ((projectSecond BB _).comp
    ((projectSecond (permsBits (R := R)) _).comp ((projectSecond NB _).comp ((projectSecond BB _).comp
      (projectSecond (dctxBits R) (rstateBits R)))))))

/-- The decorated program field returns the decorated program of the context. -/
@[simp] theorem dProgram_run (x : DIn R) : (dP (R := R)).run x = x.1.1 := rfl
/-- The lengths program returns the node lengths of the context. -/
@[simp] theorem dLens_run (x : DIn R) : (dLens (R := R)).run x = x.1.2.1 := rfl
/-- The values program returns the decoration values of the context. -/
@[simp] theorem dVals_run (x : DIn R) : (dVals (R := R)).run x = x.1.2.2 := rfl
/-- The finished program returns the finished flag of the state. -/
@[simp] theorem dDone_run (x : DIn R) : (dDone (R := R)).run x = x.2.1 := rfl
/-- The node program returns the current node. -/
@[simp] theorem dI_run (x : DIn R) : (dI (R := R)).run x = x.2.2.1 := rfl
/-- The member program returns the member label. -/
@[simp] theorem dG_run (x : DIn R) : (dG (R := R)).run x = x.2.2.2.1 := rfl
/-- The orientation program returns the orientation. -/
@[simp] theorem dB_run (x : DIn R) : (dB (R := R)).run x = x.2.2.2.2.1 := rfl
/-- The letters program returns the number of letters. -/
@[simp] theorem dM_run (x : DIn R) : (dM (R := R)).run x = x.2.2.2.2.2.1 := rfl
/-- The kept references program returns the kept references. -/
@[simp] theorem dAcc_run (x : DIn R) : (dAcc (R := R)).run x = x.2.2.2.2.2.2.1 := rfl
/-- The final piece program returns the final piece. -/
@[simp] theorem dFin_run (x : DIn R) : (dFin (R := R)).run x = x.2.2.2.2.2.2.2 := rfl

/-- A state of a descent from its fields. -/
def mkSt (dn : Program (DIn R) Bool (dinBits R) BB) (i : Program (DIn R) ℕ (dinBits R) NB)
    (g : Program (DIn R) R.Perms (dinBits R) permsBits) (b : Program (DIn R) Bool (dinBits R) BB)
    (m : Program (DIn R) ℕ (dinBits R) NB) (acc fin : Program (DIn R) (List (Tok R)) (dinBits R) (termBits R)) :
    Program (DIn R) (RState R) (dinBits R) (rstateBits R) :=
  dn.fanout (i.fanout (g.fanout (b.fanout (m.fanout (acc.fanout fin)))))

/-- The state built from field programs is the tuple of their values. -/
@[simp] theorem mkSt_run (dn i g b m acc fin) (x : DIn R) :
    (mkSt dn i g b m acc fin).run x = (dn.run x, i.run x, g.run x, b.run x, m.run x, acc.run x, fin.run x) := rfl

/-- The token of a reference as a program. -/
def refTokProgram (i : Program (DIn R) ℕ (dinBits R) NB) (g : Program (DIn R) R.Perms (dinBits R) permsBits)
    (b : Program (DIn R) Bool (dinBits R) BB) : Program (DIn R) (Tok R) (dinBits R) (tokBits R) :=
  (constant _ NB 1).fanout ((constant _ selWordBits []).fanout (i.fanout (g.fanout b)))

/-- The reference token program returns the reference token of its values. -/
@[simp] theorem refTokProgram_run (i g b) (x : DIn R) : (refTokProgram i g b).run x = refTok (i.run x) (g.run x) (b.run x) := rfl

/-- The product of two members as a program. -/
def mulP (g h : Program (DIn R) R.Perms (dinBits R) permsBits) : Program (DIn R) R.Perms (dinBits R) permsBits :=
  (ofFiniteDomain (prodBitEncoding permsBits permsBits) permsBits fun p : R.Perms × R.Perms => p.1 * p.2).comp
    (g.fanout h)

/-- The product program returns the product of the labels. -/
@[simp] theorem mulP_run (g h) (x : DIn R) : (mulP g h).run x = g.run x * h.run x := rfl

end Fields

section Steps

/-- The code of the node of a descent and the lengths of nodes. -/
def dCode : Program (DIn R) (ℕ × ℕ × ℕ × ℕ × Bool) (dinBits R) SymPlGH.Record.Direct.decoCodeBits :=
  decoCodeProgram.comp (getDP dI dP .empty)
/-- The tag of the code of the current node. -/
def dTag : Program (DIn R) ℕ (dinBits R) NB := (projectFirst NB _).comp (dCode (R := R))
/-- The first argument of the code of the current node. -/
def dA1 : Program (DIn R) ℕ (dinBits R) NB := (projectFirst NB _).comp ((projectSecond NB _).comp (dCode (R := R)))
/-- The second argument of the code of the current node. -/
def dA2 : Program (DIn R) ℕ (dinBits R) NB :=
  (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp (dCode (R := R))))
/-- The length of a node of the context. -/
def dLen (j : Program (DIn R) ℕ (dinBits R) NB) : Program (DIn R) ℕ (dinBits R) NB := getDP j dLens 0

/-- The tag program returns the tag of the code of the current node. -/
@[simp] theorem dTag_run (x : DIn R) : (dTag (R := R)).run x = (decoNodeCode (x.1.1.getD x.2.2.1 .empty)).1 := by
  simp [dTag, dCode]
/-- The first argument program returns the first argument of the code of the current node. -/
@[simp] theorem dA1_run (x : DIn R) : (dA1 (R := R)).run x = (decoNodeCode (x.1.1.getD x.2.2.1 .empty)).2.1 := by
  simp [dA1, dCode]
/-- The second argument program returns the second argument of the code of the current node. -/
@[simp] theorem dA2_run (x : DIn R) : (dA2 (R := R)).run x = (decoNodeCode (x.1.1.getD x.2.2.1 .empty)).2.2.1 := by
  simp [dA2, dCode]
/-- The length program returns the length of the given node, or `0`. -/
@[simp] theorem dLen_run (j) (x : DIn R) : (dLen j).run x = x.1.2.1.getD (j.run x) 0 := by
  simp [dLen]

variable (R) in
/-- **One step of the descent of a prefix** as a program. -/
def refTakeStepProgram : Program (DIn R) (RState R) (dinBits R) (rstateBits R) :=
  let T : Program (DIn R) Bool (dinBits R) BB := constant _ BB true
  let F : Program (DIn R) Bool (dinBits R) BB := constant _ BB false
  let litNil : Program (DIn R) (List (Tok R)) (dinBits R) (termBits R) := constant _ _ [litTok []]
  let stop := mkSt T dI dG dB dM dAcc litNil
  let catT := ifProgram (leP dM (dLen dA1)) (mkSt F dA1 dG T dM dAcc dFin)
    (mkSt F dA2 dG T (subP dM (dLen dA1)) (appP dAcc (singleProgram (refTokProgram dA1 dG T))) dFin)
  let catF := ifProgram (leP dM (dLen dA2)) (mkSt F dA2 dG F dM dAcc dFin)
    (mkSt F dA1 dG F (subP dM (dLen dA2)) (appP dAcc (singleProgram (refTokProgram dA2 dG F))) dFin)
  let eCat := ifProgram (ltP dA1 dI) (ifProgram (ltP dA2 dI) (ifProgram dB catT catF) (mkSt F dA1 dG dB dM dAcc dFin))
    (ifProgram (ltP dA2 dI) (mkSt F dA2 dG dB dM dAcc dFin) stop)
  let eDual := ifProgram (ltP dA1 dI) (mkSt F dA1 dG (notP dB) dM dAcc dFin) stop
  let eDeco := ifProgram (ltP dA2 dI) (mkSt F dA2 (mulP dG (getDP dA1 dVals 1)) dB dM dAcc dFin) stop
  let node := ifProgram (isNatProgram dTag 2) eCat (ifProgram (isNatProgram dTag 3) eDual (ifProgram (isNatProgram dTag 4) eDeco stop))
  ifProgram dDone (projectSecond (dctxBits R) (rstateBits R))
    (ifProgram (leP (dLen dI) dM) (mkSt T dI dG dB dM dAcc (singleProgram (refTokProgram dI dG dB))) node)

/-- The step program of the prefix of a node computes the prefix step. -/
theorem refTakeStepProgram_run (C : DCtx R) (st : RState R) : (refTakeStepProgram R).run (C, st) = refTakeStep C st := by
  obtain ⟨P, lens, vals⟩ := C
  obtain ⟨dn, i, g, b, m, acc, fin⟩ := st
  cases dn
  · simp only [refTakeStepProgram, ifProgram_run, dDone_run, leP_run, dLen_run, dI_run, dM_run, mkSt_run, refTakeStep,
      List.getD_eq_getElem?_getD, dTag_run, isNatProgram_run]
    by_cases hle : lens[i]?.getD 0 ≤ m
    · simp [hle]
    · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
      rcases hn : P[i]?.getD .empty with _ | ⟨⟨x, o⟩, ⟨y, z⟩⟩ | ⟨l, r⟩ | j | ⟨h, j⟩ <;>
        simp [hn, decoNodeCode, List.getD_eq_getElem?_getD]
  · simp [refTakeStepProgram, refTakeStep]


variable (R) in
/-- **One step of the descent of a suffix** as a program. -/
def refDropStepProgram : Program (DIn R) (RState R) (dinBits R) (rstateBits R) :=
  let T : Program (DIn R) Bool (dinBits R) BB := constant _ BB true
  let F : Program (DIn R) Bool (dinBits R) BB := constant _ BB false
  let litNil : Program (DIn R) (List (Tok R)) (dinBits R) (termBits R) := constant _ _ [litTok []]
  let catT : Program (DIn R) (Tok R) (dinBits R) (tokBits R) := constant _ _ catTok
  let stop := mkSt T dI dG dB dM dAcc litNil
  let cT := ifProgram (leP (dLen dA1) dM) (mkSt F dA2 dG T (subP dM (dLen dA1)) dAcc dFin)
    (mkSt F dA1 dG T dM (consP (refTokProgram dA2 dG T) (consP catT dAcc)) dFin)
  let cF := ifProgram (leP (dLen dA2) dM) (mkSt F dA1 dG F (subP dM (dLen dA2)) dAcc dFin)
    (mkSt F dA2 dG F dM (consP (refTokProgram dA1 dG F) (consP catT dAcc)) dFin)
  let eCat := ifProgram (ltP dA1 dI) (ifProgram (ltP dA2 dI) (ifProgram dB cT cF) (mkSt F dA1 dG dB dM dAcc dFin))
    (ifProgram (ltP dA2 dI) (mkSt F dA2 dG dB dM dAcc dFin) stop)
  let eDual := ifProgram (ltP dA1 dI) (mkSt F dA1 dG (notP dB) dM dAcc dFin) stop
  let eDeco := ifProgram (ltP dA2 dI) (mkSt F dA2 (mulP dG (getDP dA1 dVals 1)) dB dM dAcc dFin) stop
  let node := ifProgram (isNatProgram dTag 2) eCat (ifProgram (isNatProgram dTag 3) eDual (ifProgram (isNatProgram dTag 4) eDeco stop))
  ifProgram dDone (projectSecond (dctxBits R) (rstateBits R))
    (ifProgram (isNatProgram dM 0) (mkSt T dI dG dB dM dAcc (singleProgram (refTokProgram dI dG dB))) (ifProgram (leP (dLen dI) dM) stop node))

/-- The step program of the suffix of a node computes the suffix step. -/
theorem refDropStepProgram_run (C : DCtx R) (st : RState R) : (refDropStepProgram R).run (C, st) = refDropStep C st := by
  obtain ⟨P, lens, vals⟩ := C
  obtain ⟨dn, i, g, b, m, acc, fin⟩ := st
  cases dn
  · simp only [refDropStepProgram, ifProgram_run, dDone_run, leP_run, dLen_run, dI_run, dM_run, mkSt_run, isNatProgram_run,
      refDropStep, List.getD_eq_getElem?_getD, dTag_run]
    by_cases h0 : m = 0
    · simp [h0]
    by_cases hle : lens[i]?.getD 0 ≤ m
    · simp [h0, hle]
    · simp only [h0, hle, decide_false, Bool.false_eq_true, ↓reduceIte]
      rcases hn : P[i]?.getD .empty with _ | ⟨⟨x, o⟩, ⟨y, z⟩⟩ | ⟨l, r⟩ | j | ⟨h, j⟩ <;>
        simp [hn, decoNodeCode, List.getD_eq_getElem?_getD]
  · simp [refDropStepProgram, refDropStep]

end Steps

/-! ## The invariant of the descents -/

section Invariant

/-- A token of a descent: a reference, a concatenation or the empty word, with a node of at most `M` bits. -/
def SmallTok (M : ℕ) (t : Tok R) : Prop := t.1 ≤ 2 ∧ t.2.1 = [] ∧ natBitEncoding.size t.2.2.1 ≤ M

/-- **The invariant of the descents** after `k` steps: a node of at most `M` bits, at most the given number of
letters, at most two kept tokens per step and one final token, all small. -/
def RStateOK (M m₀ k : ℕ) (st : RState R) : Prop :=
  natBitEncoding.size st.2.1 ≤ M ∧ st.2.2.2.2.1 ≤ m₀ ∧ st.2.2.2.2.2.1.length ≤ 2 * k ∧
    (∀ t ∈ st.2.2.2.2.2.1, SmallTok M t) ∧ (∀ t ∈ st.2.2.2.2.2.2, SmallTok M t) ∧ st.2.2.2.2.2.2.length ≤ 1

/-- A reference token to a node of size at most `M` is small. -/
theorem smallTok_refTok {M i : ℕ} (g : R.Perms) (b : Bool) (h : natBitEncoding.size i ≤ M) :
    SmallTok M (refTok i g b) := ⟨by simp [refTok], rfl, h⟩

/-- The empty literal token is small. -/
theorem smallTok_litTok (M : ℕ) : SmallTok M (litTok (R := R) []) :=
  ⟨by simp [litTok], rfl, by simp [litTok]⟩

/-- The concatenation token is small. -/
theorem smallTok_catTok (M : ℕ) : SmallTok M (catTok (R := R)) :=
  ⟨by simp [catTok], rfl, by simp [catTok]⟩

/-- The fields of a node of the program have at most as many bits as the program. -/
theorem code_fields_le (P : DecoProgram) (i : ℕ) :
    natBitEncoding.size (decoNodeCode (P.getD i .empty)).2.1 ≤ decoProgramBits.size P ∧
      natBitEncoding.size (decoNodeCode (P.getD i .empty)).2.2.1 ≤ decoProgramBits.size P := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : P[i]? with
  | none => simp [decoNodeCode]
  | some n =>
      have hn := elementSize_le_listBitEncodingSize decoNodeBits (List.mem_of_getElem? hi)
      have hc : decoNodeBits.size n = SymPlGH.Record.Direct.decoCodeBits.size (decoNodeCode n) := rfl
      simp only [Option.getD_some, decoProgramBits]
      generalize decoNodeCode n = c at hc ⊢
      obtain ⟨t, a1, a2, a3, o⟩ := c
      simp only [SymPlGH.Record.Direct.decoCodeBits, prodBitEncoding_size, boolBitEncoding_size] at hc
      dsimp only
      constructor <;> omega


/-- A descent state with a small node, a letter count at most `m₀`, at most `2 * k` small kept references and at most
one small final token satisfies the state bound. -/
theorem rStateOK_mk {M m₀ k i m : ℕ} {g : R.Perms} {b dn : Bool} {acc fin : List (Tok R)}
    (hi : natBitEncoding.size i ≤ M) (hm : m ≤ m₀) (ha : acc.length ≤ 2 * k) (hat : ∀ t ∈ acc, SmallTok M t)
    (hft : ∀ t ∈ fin, SmallTok M t) (hf : fin.length ≤ 1) : RStateOK M m₀ k (dn, i, g, b, m, acc, fin) :=
  ⟨hi, hm, ha, hat, hft, hf⟩

/-- The arguments of every node of a program of size at most `M` have size at most `M`. -/
theorem node_fields {P : DecoProgram} {M i : ℕ} (hM : decoProgramBits.size P ≤ M) :
    (∀ l r, P.getD i .empty = .cat l r → natBitEncoding.size l ≤ M ∧ natBitEncoding.size r ≤ M) ∧
    (∀ j, P.getD i .empty = .dual j → natBitEncoding.size j ≤ M) ∧
    (∀ h j, P.getD i .empty = .deco h j → natBitEncoding.size h ≤ M ∧ natBitEncoding.size j ≤ M) := by
  obtain ⟨c1, c2⟩ := code_fields_le P i
  refine ⟨fun l r hn => ?_, fun j hn => ?_, fun h j hn => ?_⟩ <;> rw [hn] at c1 c2 <;>
    simp only [decoNodeCode] at c1 c2 <;> omega

/-- **The descent of a prefix keeps the invariant.** -/
theorem refTakeStep_ok (C : DCtx R) {M m₀ k : ℕ} (hM : decoProgramBits.size C.1 ≤ M) (st : RState R)
    (h : RStateOK M m₀ k st) : RStateOK M m₀ (k + 1) (refTakeStep C st) := by
  obtain ⟨P, lens, vals⟩ := C
  obtain ⟨dn, i, g, b, m, acc, fin⟩ := st
  obtain ⟨hi, hm, ha, hat, hft, hf⟩ := h
  simp only at hi hm ha hat hft hf
  obtain ⟨nc, nd, ne⟩ := node_fields (i := i) hM
  cases dn
  · simp only [refTakeStep, Bool.false_eq_true, ↓reduceIte]
    by_cases hle : lens.getD i 0 ≤ m
    · simp only [hle, ↓reduceIte]
      exact rStateOK_mk hi hm (by len_tac) hat (by simpa using smallTok_refTok g b hi) (by simp)
    simp only [hle, ↓reduceIte]
    rcases hn : P.getD i .empty with _ | ⟨⟨x, o⟩, ⟨y, z⟩⟩ | ⟨l, r⟩ | j | ⟨hh, j⟩
    · exact rStateOK_mk hi hm (by len_tac) hat (by simpa using smallTok_litTok M) (by simp)
    · exact rStateOK_mk hi hm (by len_tac) hat (by simpa using smallTok_litTok M) (by simp)
    · obtain ⟨hl, hr⟩ := nc l r hn
      simp only
      split_ifs
      all_goals first
        | exact rStateOK_mk hl hm (by len_tac) hat hft hf
        | exact rStateOK_mk hr hm (by len_tac) hat hft hf
        | exact rStateOK_mk hi hm (by len_tac) hat (by simpa using smallTok_litTok M) (by simp)
        | exact rStateOK_mk hr (by omega) (by len_tac)
            (by intro t ht; simp only [List.mem_append, List.mem_singleton] at ht
                rcases ht with ht | rfl
                · exact hat t ht
                · exact smallTok_refTok _ _ hl) hft hf
        | exact rStateOK_mk hl (by omega) (by len_tac)
            (by intro t ht; simp only [List.mem_append, List.mem_singleton] at ht
                rcases ht with ht | rfl
                · exact hat t ht
                · exact smallTok_refTok _ _ hr) hft hf
    · have hj := nd j hn
      simp only
      split_ifs
      · exact rStateOK_mk hj hm (by len_tac) hat hft hf
      · exact rStateOK_mk hi hm (by len_tac) hat (by simpa using smallTok_litTok M) (by simp)
    · have hj := (ne hh j hn).2
      simp only
      split_ifs
      · exact rStateOK_mk hj hm (by len_tac) hat hft hf
      · exact rStateOK_mk hi hm (by len_tac) hat (by simpa using smallTok_litTok M) (by simp)
  · simp only [refTakeStep, ↓reduceIte]
    exact rStateOK_mk hi hm (by len_tac) hat hft hf

/-- **The descent of a suffix keeps the invariant.** -/
theorem refDropStep_ok (C : DCtx R) {M m₀ k : ℕ} (hM : decoProgramBits.size C.1 ≤ M) (st : RState R)
    (h : RStateOK M m₀ k st) : RStateOK M m₀ (k + 1) (refDropStep C st) := by
  obtain ⟨P, lens, vals⟩ := C
  obtain ⟨dn, i, g, b, m, acc, fin⟩ := st
  obtain ⟨hi, hm, ha, hat, hft, hf⟩ := h
  simp only at hi hm ha hat hft hf
  obtain ⟨nc, nd, ne⟩ := node_fields (i := i) hM
  cases dn
  · simp only [refDropStep, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : m = 0
    · simp only [h0, ↓reduceIte]
      exact rStateOK_mk hi (by omega) (by len_tac) hat (by simpa using smallTok_refTok g b hi) (by simp)
    simp only [h0, ↓reduceIte]
    by_cases hle : lens.getD i 0 ≤ m
    · simp only [hle, ↓reduceIte]
      exact rStateOK_mk hi hm (by len_tac) hat (by simpa using smallTok_litTok M) (by simp)
    simp only [hle, ↓reduceIte]
    have cons2 : ∀ {x : ℕ} (g' : R.Perms) (b' : Bool), natBitEncoding.size x ≤ M →
        ∀ t ∈ refTok x g' b' :: catTok :: acc, SmallTok M t := by
      intro x g' b' hx t ht
      simp only [List.mem_cons] at ht
      rcases ht with rfl | rfl | ht
      · exact smallTok_refTok _ _ hx
      · exact smallTok_catTok M
      · exact hat t ht
    rcases hn : P.getD i .empty with _ | ⟨⟨x, o⟩, ⟨y, z⟩⟩ | ⟨l, r⟩ | j | ⟨hh, j⟩
    · exact rStateOK_mk hi hm (by len_tac) hat (by simpa using smallTok_litTok M) (by simp)
    · exact rStateOK_mk hi hm (by len_tac) hat (by simpa using smallTok_litTok M) (by simp)
    · obtain ⟨hl, hr⟩ := nc l r hn
      simp only
      split_ifs
      all_goals first
        | exact rStateOK_mk hl (by omega) (by len_tac) hat hft hf
        | exact rStateOK_mk hr (by omega) (by len_tac) hat hft hf
        | exact rStateOK_mk hi hm (by len_tac) hat (by simpa using smallTok_litTok M) (by simp)
        | exact rStateOK_mk hl hm (by len_tac) (cons2 _ _ hr) hft hf
        | exact rStateOK_mk hr hm (by len_tac) (cons2 _ _ hl) hft hf
    · have hj := nd j hn
      simp only
      split_ifs
      · exact rStateOK_mk hj hm (by len_tac) hat hft hf
      · exact rStateOK_mk hi hm (by len_tac) hat (by simpa using smallTok_litTok M) (by simp)
    · have hj := (ne hh j hn).2
      simp only
      split_ifs
      · exact rStateOK_mk hj hm (by len_tac) hat hft hf
      · exact rStateOK_mk hi hm (by len_tac) hat (by simpa using smallTok_litTok M) (by simp)
  · simp only [refDropStep, ↓reduceIte]
    exact rStateOK_mk hi hm (by len_tac) hat hft hf

end Invariant

/-! ## The descents as capped folds -/

section Descent

/-- The input of a descent: the context, and the node, member, orientation and number of letters. -/
abbrev DQ (R : RecordDatum L) := DCtx R × (ℕ × R.Perms × Bool × ℕ)

/-- The encoding of the input of a descent. -/
abbrev dqBits (R : RecordDatum L) : BitEncoding (DQ R) :=
  prodBitEncoding (dctxBits R) (prodBitEncoding NB (prodBitEncoding (permsBits (R := R)) (prodBitEncoding BB NB)))

/-- One step of the fold of a descent: the context is kept, the state advanced. -/
def descentStepProgram (stepP : Program (DIn R) (RState R) (dinBits R) (rstateBits R)) :
    Program (DIn R × Unit) (DIn R) (prodBitEncoding (dinBits R) unitBitEncoding) (dinBits R) :=
  let x : Program _ (DIn R) _ (dinBits R) := projectFirst (dinBits R) unitBitEncoding
  ((projectFirst (dctxBits R) (rstateBits R)).comp x).fanout (stepP.comp x)

/-- One fold step of a descent keeps the context and runs the step program. -/
@[simp] theorem descentStepProgram_run (stepP : Program (DIn R) (RState R) (dinBits R) (rstateBits R)) (x : DIn R)
    (u : Unit) : (descentStepProgram stepP).run (x, u) = (x.1, stepP.run x) := rfl

/-- The first state of a descent. -/
def descentInitProgram : Program (DQ R) (DIn R) (dqBits R) (dinBits R) :=
  let q : Program (DQ R) _ (dqBits R) _ := projectSecond (dctxBits R) _
  let q1 : Program (DQ R) _ (dqBits R) _ := (projectSecond NB _).comp q
  let q2 : Program (DQ R) _ (dqBits R) _ := (projectSecond (permsBits (R := R)) _).comp q1
  (projectFirst (dctxBits R) _).fanout ((constant _ BB false).fanout (((projectFirst NB _).comp q).fanout
    (((projectFirst permsBits _).comp q1).fanout (((projectFirst BB NB).comp q2).fanout
      (((projectSecond BB NB).comp q2).fanout ((constant _ (termBits R) []).fanout (constant _ (termBits R) [])))))))

/-- The initial state of a descent: not finished, the node, the label, the orientation, the letter count, and nothing
kept. -/
@[simp] theorem descentInitProgram_run (C : DCtx R) (i : ℕ) (g : R.Perms) (b : Bool) (m : ℕ) :
    (descentInitProgram (R := R)).run (C, (i, g, b, m)) = (C, (false, i, g, b, m, [], [])) := rfl

/-- The fuel of a descent: one step per node of the program and one more. -/
def descentFuelProgram : Program (DQ R) (List Unit) (dqBits R) (listBitEncoding unitBitEncoding) :=
  consP (constant (dqBits R) unitBitEncoding ()) ((mapFramedList (constant decoNodeBits unitBitEncoding ())).comp
    ((projectFirst _ _).comp (projectFirst (dctxBits R) _)))

/-- The fuel of a descent has one unit per node and one more. -/
@[simp] theorem descentFuelProgram_run (q : DQ R) :
    (descentFuelProgram (R := R)).run q = () :: q.1.1.map (fun _ => ()) := by
  simp only [descentFuelProgram, consP_run, Program.comp_run, mapFramedList_run, projectFirst_run, constant_run]

/-- The reset state of the cap. -/
def descentReset (R : RecordDatum L) : DIn R := (([], [], []), (true, 0, 1, false, 0, [], []))

/-- The constant of the cap of the descents. -/
def descentConst (R : RecordDatum L) : ℕ := 64 * permsSize R + 4000

/-- **A descent along the program**: the state after one step per node and one more. -/
def descentProgram (stepP : Program (DIn R) (RState R) (dinBits R) (rstateBits R)) :
    Program (DQ R) (RState R) (dqBits R) (rstateBits R) :=
  (projectSecond (dctxBits R) (rstateBits R)).comp
    ((boundedFold (dinBits R) unitBitEncoding (descentStepProgram stepP) (descentReset R) (descentConst R) 2).comp
      (descentInitProgram.fanout descentFuelProgram))

/-- Folding the step of a descent over `n` units iterates the step `n` times at the context. -/
theorem descent_foldl (stepP : Program (DIn R) (RState R) (dinBits R) (rstateBits R))
    (F : DCtx R → RState R → RState R) (hF : ∀ C st, stepP.run (C, st) = F C st) :
    ∀ (us : List Unit) (x : DIn R),
      us.foldl (fun s u => (descentStepProgram stepP).run (s, u)) x = (x.1, (F x.1)^[us.length] x.2)
  | [], x => rfl
  | u :: us, x => by
      rw [List.foldl_cons, descentStepProgram_run, hF, descent_foldl stepP F hF us]
      simp only [List.length_cons]
      rw [Function.iterate_succ_apply]

/-- A small token has encoding size at most `2 * M + 2 * permsSize R + 20`. -/
theorem smallTok_size {M : ℕ} {t : Tok R} (h : SmallTok M t) : (tokBits R).size t ≤ 2 * M + 2 * permsSize R + 20 := by
  obtain ⟨a, s, i, g, b⟩ := t
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  subst h2
  have ha : natBitEncoding.size a ≤ 2 := (natBitEncoding_size_mono h1).trans (by decide)
  have hg := permsBits_size_le (R := R) g
  have hs : (selWordBits (R := R)).size [] = 2 := by simp [selWordBits, listBitEncoding_size, listEncodingTokenCount]
  simp only [tokBits, decoTokBits, prodBitEncoding_size, boolBitEncoding_size, hs]
  omega

/-- A term of small tokens has encoding size at most the list bound at the size of a small token. -/
theorem termBits_size_small {M : ℕ} (ts : List (Tok R)) (h : ∀ t ∈ ts, SmallTok M t) :
    (termBits R).size ts ≤ 2 * (ts.length * (2 * M + 2 * permsSize R + 21) + 1) :=
  listBitEncoding_size_le _ _ _ fun t ht => smallTok_size (h t ht)

/-- The size of a state of a descent. -/
theorem rstate_size_eq (st : RState R) : (rstateBits R).size st = 2 * 1 + 1 + (2 * natBitEncoding.size st.2.1 + 1 +
    (2 * (permsBits (R := R)).size st.2.2.1 + 1 + (2 * 1 + 1 + (2 * natBitEncoding.size st.2.2.2.2.1 + 1 +
      (2 * (termBits R).size st.2.2.2.2.2.1 + 1 + (termBits R).size st.2.2.2.2.2.2))))) := by
  simp only [rstateBits, prodBitEncoding_size]
  rfl

/-- The states of a descent satisfying the invariant fit the cap. -/
theorem rstate_size_le {M m₀ k : ℕ} {st : RState R} (h : RStateOK M m₀ k st) :
    (rstateBits R).size st ≤ 2 * M + 2 * permsSize R + 2 * natBitEncoding.size m₀ + 30 +
      4 * (2 * k * (2 * M + 2 * permsSize R + 21) + 1) + 2 * (2 * M + 2 * permsSize R + 21) + 2 := by
  obtain ⟨dn, i, g, b, m, acc, fin⟩ := st
  obtain ⟨hi, hmm, ha, hat, hft, hf⟩ := h
  simp only at hi hmm ha hat hft hf
  have hg := permsBits_size_le (R := R) g
  have hm' : natBitEncoding.size m ≤ natBitEncoding.size m₀ := natBitEncoding_size_mono hmm
  have hA := termBits_size_small acc hat
  have hF := termBits_size_small fin hft
  have hA' : acc.length * (2 * M + 2 * permsSize R + 21) ≤ 2 * k * (2 * M + 2 * permsSize R + 21) :=
    Nat.mul_le_mul_right _ ha
  have hF' : fin.length * (2 * M + 2 * permsSize R + 21) ≤ 1 * (2 * M + 2 * permsSize R + 21) :=
    Nat.mul_le_mul_right _ hf
  rw [rstate_size_eq]
  simp only
  omega

variable {stepP : Program (DIn R) (RState R) (dinBits R) (rstateBits R)} {F : DCtx R → RState R → RState R}

/-- **A descent is the iterate of its step**, when the step keeps the invariant. -/
theorem descentProgram_run (hF : ∀ C st, stepP.run (C, st) = F C st)
    (hok : ∀ (C : DCtx R) (M m₀ k : ℕ), decoProgramBits.size C.1 ≤ M → ∀ st, RStateOK M m₀ k st →
      RStateOK M m₀ (k + 1) (F C st))
    (C : DCtx R) (i : ℕ) (g : R.Perms) (b : Bool) (m : ℕ) :
    (descentProgram stepP).run (C, (i, g, b, m)) = (F C)^[C.1.length + 1] (false, i, g, b, m, [], []) := by
  have e1 : (descentProgram stepP).run (C, (i, g, b, m)) =
      ((boundedFold (dinBits R) unitBitEncoding (descentStepProgram stepP) (descentReset R) (descentConst R) 2).run
        ((C, (false, i, g, b, m, [], [])), () :: C.1.map (fun _ => ()))).2 := by
    simp only [descentProgram, Program.comp_run, Program.fanout_run, descentInitProgram_run, descentFuelProgram_run]
    rfl
  rw [e1, boundedFold_run, descent_foldl stepP F hF]
  · simp
  · intro consumed remaining hsplit
    set n := (prodBitEncoding (dinBits R) (listBitEncoding unitBitEncoding)).size
      ((C, (false, i, g, b, m, [], [])), () :: C.1.map (fun _ => ()))
    have hst : stateAfter (descentStepProgram stepP).run (C, (false, i, g, b, m, [], [])) consumed =
        (C, (F C)^[consumed.length] (false, i, g, b, m, [], [])) := descent_foldl stepP F hF consumed _
    rw [hst]
    have en : n = 2 * (2 * (dctxBits R).size C + 1 + (rstateBits R).size (false, i, g, b, m, [], [])) + 1 +
        (listBitEncoding unitBitEncoding).size (() :: C.1.map (fun _ => ())) := by
      simp only [n, prodBitEncoding_size]
    have e0 := rstate_size_eq (R := R) (false, i, g, b, m, [], [])
    have eC : (dctxBits R).size C = 2 * decoProgramBits.size C.1 + 1 +
        (2 * LNB.size C.2.1 + 1 + (listBitEncoding (permsBits (R := R))).size C.2.2) := by
      simp only [dctxBits, prodBitEncoding_size]
    simp only at e0
    have hP : decoProgramBits.size C.1 ≤ n := by omega
    have hi : natBitEncoding.size i ≤ n := by omega
    have hmn : natBitEncoding.size m ≤ n := by omega
    have hk : consumed.length ≤ n + 1 := by
      have h1 : consumed.length ≤ C.1.length + 1 := by
        have := congrArg List.length hsplit; simp at this; omega
      have h2 : C.1.length ≤ decoProgramBits.size C.1 := length_le_listBitEncodingSize decoNodeBits C.1
      omega
    have inv : ∀ k : ℕ, RStateOK n m k ((F C)^[k] (false, i, g, b, m, [], [])) := by
      intro k
      induction k with
      | zero => exact rStateOK_mk hi le_rfl (by simp) (by simp) (by simp) (by simp)
      | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact hok C n m k hP _ ih
    have hsz := rstate_size_le (inv consumed.length)
    have edin : (dinBits R).size (C, (F C)^[consumed.length] (false, i, g, b, m, [], [])) =
        2 * (dctxBits R).size C + 1 + (rstateBits R).size ((F C)^[consumed.length] (false, i, g, b, m, [], [])) :=
      prodBitEncoding_size _ _ _
    rw [edin]
    have hCn : (dctxBits R).size C ≤ n := by omega
    have hk' : 2 * consumed.length * (2 * n + 2 * permsSize R + 21) ≤
        2 * ((n + 1) * (2 * n + 2 * permsSize R + 21)) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hk)
    simp only [descentConst]
    generalize 2 * consumed.length * (2 * n + 2 * permsSize R + 21) = c at hk' hsz
    generalize (rstateBits R).size ((F C)^[consumed.length] (false, i, g, b, m, [], [])) = rs at hsz ⊢
    generalize (dctxBits R).size C = dc at hCn ⊢
    generalize permsSize R = K at hk' hsz ⊢
    nlinarith [Nat.zero_le (n * K), Nat.zero_le (n * n), Nat.zero_le (K * n * n)]

/-- The tokens of a finished prefix descent. -/
def takeOutProgram : Program (RState R) (List (Tok R)) (rstateBits R) (termBits R) :=
  let acc : Program (RState R) (List (Tok R)) (rstateBits R) (termBits R) :=
    (projectFirst (termBits R) _).comp ((projectSecond NB _).comp ((projectSecond BB _).comp
      ((projectSecond permsBits _).comp ((projectSecond NB _).comp (projectSecond BB _)))))
  let fin : Program (RState R) (List (Tok R)) (rstateBits R) (termBits R) :=
    (projectSecond (termBits R) _).comp ((projectSecond NB _).comp ((projectSecond BB _).comp
      ((projectSecond permsBits _).comp ((projectSecond NB _).comp (projectSecond BB _)))))
  appP (appP acc fin) ((mapFramedList (constant (tokBits R) (tokBits R) catTok)).comp acc)

/-- The output program of the prefix of a node returns the prefix read from the final state. -/
@[simp] theorem takeOutProgram_run (st : RState R) : (takeOutProgram (R := R)).run st = takeOut st := by
  simp only [takeOutProgram, takeOut, appP_run, Program.comp_run, mapFramedList_run, projectFirst_run,
    projectSecond_run]
  rw [show (constant (tokBits R) (tokBits R) catTok).run = fun _ => catTok from rfl, List.map_const']

/-- The tokens of a finished suffix descent. -/
def dropOutProgram : Program (RState R) (List (Tok R)) (rstateBits R) (termBits R) :=
  let acc : Program (RState R) (List (Tok R)) (rstateBits R) (termBits R) :=
    (projectFirst (termBits R) _).comp ((projectSecond NB _).comp ((projectSecond BB _).comp
      ((projectSecond permsBits _).comp ((projectSecond NB _).comp (projectSecond BB _)))))
  let fin : Program (RState R) (List (Tok R)) (rstateBits R) (termBits R) :=
    (projectSecond (termBits R) _).comp ((projectSecond NB _).comp ((projectSecond BB _).comp
      ((projectSecond permsBits _).comp ((projectSecond NB _).comp (projectSecond BB _)))))
  appP fin acc

/-- The output program of the suffix of a node returns the suffix read from the final state. -/
@[simp] theorem dropOutProgram_run (st : RState R) : (dropOutProgram (R := R)).run st = dropOut st := by
  simp [dropOutProgram, dropOut]

variable (R) in
/-- **The tokens of the first `m` letters of a node**, by one descent. -/
def refTakeProgram : Program (DQ R) (List (Tok R)) (dqBits R) (termBits R) :=
  takeOutProgram.comp (descentProgram (refTakeStepProgram R))

variable (R) in
/-- **The tokens of all but the first `m` letters of a node**, by one descent. -/
def refDropProgram : Program (DQ R) (List (Tok R)) (dqBits R) (termBits R) :=
  dropOutProgram.comp (descentProgram (refDropStepProgram R))

/-- In a context fitting the reading, the prefix program of a reference returns the tokens of the prefix of the
reference. -/
theorem refTakeProgram_run (D : DecoReading R) (C : DCtx R) (hC : C.Fits D) (i : ℕ) (g : R.Perms) (b : Bool)
    (m : ℕ) : (refTakeProgram R).run (C, (i, g, b, m)) = (DecoSel.refTake C.1 D i g b m).tokens := by
  have h := descentProgram_run (stepP := refTakeStepProgram R) (F := refTakeStep) (fun C st => refTakeStepProgram_run C st)
    (fun C M m₀ k hM st h => refTakeStep_ok C hM st h) C i g b m
  simp only [refTakeProgram, Program.comp_run, h, takeOutProgram_run]
  rw [(refTake_iterate D hC i g b m [] [] (C.1.length + 1) (by omega)).2]
  simp

/-- In a context fitting the reading, the suffix program of a reference returns the tokens of the suffix of the
reference. -/
theorem refDropProgram_run (D : DecoReading R) (C : DCtx R) (hC : C.Fits D) (i : ℕ) (g : R.Perms) (b : Bool)
    (m : ℕ) : (refDropProgram R).run (C, (i, g, b, m)) = (DecoSel.refDrop C.1 D i g b m).tokens := by
  have h := descentProgram_run (stepP := refDropStepProgram R) (F := refDropStep) (fun C st => refDropStepProgram_run C st)
    (fun C M m₀ k hM st h => refDropStep_ok C hM st h) C i g b m
  simp only [refDropProgram, Program.comp_run, h, dropOutProgram_run]
  rw [(refDrop_iterate D hC i g b m [] [] (C.1.length + 1) (by omega)).2]
  simp

end Descent

end SymPlGH.Evaluation.Odd.Record.EvenProg
