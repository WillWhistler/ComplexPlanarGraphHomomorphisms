module

public import SymPlGH.Paper.Section14PlusDiscFamilyExtract
public import SymPlGH.Paper.Section14RecordPlusDecoProgramLinFold
public import SymPlGH.Paper.Section14RecordPlusDecoProgramLegs

/-!
# The pass over the tokens as a program (Lemma 14.36)

The step of the pass over the tokens of a symbolic disc (`mStep`) is written in one form (`mStepN`): the entry of a
disc that is not skipped is put in front of the entries, and the expected parts of the popped part are put on the
stack (`pushesOf`). The readout test of a pairing reads, for every port of the paired string, whether all its letters
(forwards or dual) pass, from two tables (`leafOfT`). The step is a program (`mStepP`, `mStepP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run notP notP_run andP andP_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run natProgram natProgram_run lengthProgram lengthProgram_run takeP takeP_run dropP dropP_run
  natMulProgram natMulProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run consP
  consP_run isNatProgram isNatProgram_run)

variable {P : PlusData}

/-! ## The step in one form -/

/-- The readout test from the tables of the nodes whose letters all pass, forwards (`tf`) and dual (`td`). -/
def leafOfT (tf td : List Bool) (Y : List SItem) : Bool :=
  !Y.all fun q => if q.2 then td.getD q.1 true else tf.getD q.1 true

variable (leafOf : List SItem → Bool) (Bd : ℕ)

/-- **The parts expected after a token** read at a part of the kind `k` at the position `pos`. -/
def pushesOf (k : ℕ) (pos : List Step) (t : DTok P) : List MFrame :=
  if k = 0 then
    if t.1 = 0 then [(1, pos.take Bd, false)]
    else if t.1 = 1 then [(2, [], false), (1, posAdd Bd pos [Step.compR], false)]
    else if t.1 = 2 then [(2, [], false), (0, posAdd Bd pos [Step.compR, Step.compR, Step.tens_r, Step.tens_l], false)]
    else if t.1 = 4 then [(0, posAdd Bd pos [Step.compL], leafOf (t.2.1.getD 2 []))]
    else if t.1 = 5 then [(0, posAdd Bd pos [Step.compR, Step.tens_l], false)]
    else []
  else if k = 1 then
    if t.1 = 7 then [(0, posAdd Bd pos [Step.tens_l], false), (1, posAdd Bd pos [Step.tens_r], false)]
    else if t.1 = 8 then [(1, posAdd Bd pos [Step.tens_r], false)]
    else []
  else if t.1 = 11 ∨ t.1 = 12 then [(2, [], false), (2, [], false)] else []

/-- **The step of the pass in one form.** -/
def mStepN (s : MState P) (t : DTok P) : MState P :=
  match s.2 with
  | [] => s
  | fr :: st =>
      (if fr.1 = 0 ∧ fr.2.2 = false then (t.1, t.2.1.headD [], fr.2.1.take Bd, t.2.2.2.1) :: s.1 else s.1,
        pushesOf leafOf Bd fr.1 fr.2.1 t ++ st)

theorem mStepN_eq (s : MState P) (t : DTok P) : mStepN leafOf Bd s t = mStep leafOf Bd s t := by
  obtain ⟨o, st⟩ := s
  rcases st with _ | ⟨⟨k, pos, skip⟩, st⟩
  · rfl
  obtain ⟨tg, rest⟩ := t
  simp only [mStepN, mStep, pushesOf]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [true_and, ↓reduceIte]
    have ho : (if skip = false then (tg, rest.1.headD [], pos.take Bd, rest.2.2.1) :: o else o) =
        (if skip then o else (tg, rest.1.headD [], pos.take Bd, rest.2.2.1) :: o) := by cases skip <;> rfl
    rw [ho]
    by_cases h0 : tg = 0
    · simp only [h0, ↓reduceIte, List.cons_append, List.nil_append]
    by_cases h1 : tg = 1
    · simp only [h1, ↓reduceIte, List.cons_append, List.nil_append, show (1 : ℕ) ≠ 0 by omega]
    by_cases h2 : tg = 2
    · simp only [h2, ↓reduceIte, List.cons_append, List.nil_append, show (2 : ℕ) ≠ 0 by omega,
        show (2 : ℕ) ≠ 1 by omega]
    by_cases h4 : tg = 4
    · simp only [h4, ↓reduceIte, List.cons_append, List.nil_append, show (4 : ℕ) ≠ 0 by omega,
        show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 2 by omega]
    by_cases h5 : tg = 5
    · simp only [h5, ↓reduceIte, List.cons_append, List.nil_append, show (5 : ℕ) ≠ 0 by omega,
        show (5 : ℕ) ≠ 1 by omega, show (5 : ℕ) ≠ 2 by omega, show (5 : ℕ) ≠ 4 by omega]
    · simp only [h0, h1, h2, h4, h5, ↓reduceIte, List.nil_append]
  · simp only [hk0, false_and, ↓reduceIte]
    by_cases hk1 : k = 1
    · subst hk1
      by_cases h7 : tg = 7
      · simp only [h7, ↓reduceIte, List.cons_append, List.nil_append]
      by_cases h8 : tg = 8
      · simp only [h8, ↓reduceIte, List.cons_append, List.nil_append, show (8 : ℕ) ≠ 7 by omega]
      · simp only [h7, h8, ↓reduceIte, List.nil_append]
    · simp only [hk1, ↓reduceIte]
      split_ifs <;> simp only [List.cons_append, List.nil_append]

/-! ## Encodings -/

variable (P) in
/-- The encoding of the raw entries. -/
abbrev rentryBits : BitEncoding (REntry P) :=
  prodBitEncoding NB (prodBitEncoding swBits (prodBitEncoding stepsBits (listBitEncoding (compressBits (S := P.R.signature)))))

/-- The encoding of the expected parts. -/
abbrev mframeBits : BitEncoding MFrame := prodBitEncoding NB (prodBitEncoding stepsBits BB)

variable (P) in
/-- The encoding of the states of the pass. -/
abbrev mstateBits : BitEncoding (MState P) := prodBitEncoding (listBitEncoding (rentryBits P)) (listBitEncoding mframeBits)

/-- **An element of the pass**: a token, all tokens, and the two tables of the readout test. -/
abbrev MElem (P : PlusData) : Type := DTok P × (List (DTok P) × (List Bool × List Bool))

variable (P) in
/-- The encoding of the elements of the pass. -/
abbrev melemBits : BitEncoding (MElem P) :=
  prodBitEncoding (dtokBits P) (prodBitEncoding (dtoksBits P) (prodBitEncoding (listBitEncoding BB) (listBitEncoding BB)))

/-- The step of the pass at an element. -/
def mStepE (s : MState P) (x : MElem P) : MState P := mStepN (leafOfT x.2.2.1 x.2.2.2) (4 * x.2.1.length) s x.1

/-! ## The program -/

section Prog

variable (P) in
/-- The input of the step. -/
abbrev MIB : BitEncoding (MState P × MElem P) := prodBitEncoding (mstateBits P) (melemBits P)

/-- The parts of the input. -/
abbrev miS : Program (MState P × MElem P) (MState P) (MIB P) (mstateBits P) := projectFirst _ _
abbrev miX : Program (MState P × MElem P) (MElem P) (MIB P) (melemBits P) := projectSecond _ _
abbrev miT : Program (MState P × MElem P) (DTok P) (MIB P) (dtokBits P) := (projectFirst _ _).comp miX
abbrev miToks : Program (MState P × MElem P) (List (DTok P)) (MIB P) (dtoksBits P) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp miX)
abbrev miTf : Program (MState P × MElem P) (List Bool) (MIB P) (listBitEncoding BB) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp miX))
abbrev miTd : Program (MState P × MElem P) (List Bool) (MIB P) (listBitEncoding BB) :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp miX))
abbrev miOut : Program (MState P × MElem P) (List (REntry P)) (MIB P) (listBitEncoding (rentryBits P)) :=
  (projectFirst _ _).comp miS
abbrev miStack : Program (MState P × MElem P) (List MFrame) (MIB P) (listBitEncoding mframeBits) :=
  (projectSecond _ _).comp miS
abbrev miFr : Program (MState P × MElem P) MFrame (MIB P) mframeBits := getDP (natProgram 0) miStack (0, [], false)
abbrev miK : Program (MState P × MElem P) ℕ (MIB P) NB := (projectFirst _ _).comp miFr
abbrev miPos : Program (MState P × MElem P) (List Step) (MIB P) stepsBits :=
  (projectFirst _ _).comp ((projectSecond _ _).comp miFr)
abbrev miSkip : Program (MState P × MElem P) Bool (MIB P) BB := (projectSecond _ _).comp ((projectSecond _ _).comp miFr)
abbrev miTag : Program (MState P × MElem P) ℕ (MIB P) NB := (projectFirst _ _).comp miT
abbrev miWords : Program (MState P × MElem P) (List (List SItem)) (MIB P) (listBitEncoding swBits) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp miT)
abbrev miLocs : Program (MState P × MElem P) (List (CExpr P.R.signature)) (MIB P)
    (listBitEncoding (compressBits (S := P.R.signature))) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp miT)))
abbrev miBd : Program (MState P × MElem P) ℕ (MIB P) NB := natMulProgram (natProgram 4) (lengthProgram miToks)

/-- A position with steps added, cut at the bound. -/
def miPosAdd (st : List Step) : Program (MState P × MElem P) (List Step) (MIB P) stepsBits :=
  takeP miBd (appP miPos (constant _ stepsBits st))

/-- An expected part. -/
def miFrame (k : ℕ) (pos : Program (MState P × MElem P) (List Step) (MIB P) stepsBits)
    (skip : Program (MState P × MElem P) Bool (MIB P) BB) : Program (MState P × MElem P) MFrame (MIB P) mframeBits :=
  (natProgram k).fanout (pos.fanout skip)

/-- The readout test of the paired string of a pairing token. -/
def miLeaf : Program (MState P × MElem P) Bool (MIB P) BB :=
  let Y : Program (MState P × MElem P) (List SItem) (MIB P) swBits := getDP (natProgram 2) miWords []
  let look : Program (SItem × (MState P × MElem P)) Bool (prodBitEncoding sitemBits (MIB P)) BB :=
    ifProgram ((projectSecond NB BB).comp (entProgram _))
      (getDP ((projectFirst NB BB).comp (entProgram _)) (inProgram miTd) true)
      (getDP ((projectFirst NB BB).comp (entProgram _)) (inProgram miTf) true)
  notP (allBoolFramedListProgram.comp (mapWithProgram Y look))

/-- **The parts expected after the token**, as a program. -/
def miPushes : Program (MState P × MElem P) (List MFrame) (MIB P) (listBitEncoding mframeBits) :=
  let nil : Program (MState P × MElem P) (List MFrame) (MIB P) (listBitEncoding mframeBits) :=
    constant _ (listBitEncoding mframeBits) []
  let fT : Program (MState P × MElem P) Bool (MIB P) BB := constant _ BB false
  let term := miFrame 2 (constant _ stepsBits []) fT
  ifProgram (isNatProgram miK 0)
    (ifProgram (isNatProgram miTag 0) (singleProgram (miFrame 1 (takeP miBd miPos) fT))
    (ifProgram (isNatProgram miTag 1) (Evaluation.Odd.Record.EvenProg.consP term (singleProgram (miFrame 1 (miPosAdd [Step.compR]) fT)))
    (ifProgram (isNatProgram miTag 2)
      (Evaluation.Odd.Record.EvenProg.consP term (singleProgram (miFrame 0 (miPosAdd [Step.compR, Step.compR, Step.tens_r, Step.tens_l]) fT)))
    (ifProgram (isNatProgram miTag 4) (singleProgram (miFrame 0 (miPosAdd [Step.compL]) miLeaf))
    (ifProgram (isNatProgram miTag 5) (singleProgram (miFrame 0 (miPosAdd [Step.compR, Step.tens_l]) fT)) nil)))))
  (ifProgram (isNatProgram miK 1)
    (ifProgram (isNatProgram miTag 7)
      (Evaluation.Odd.Record.EvenProg.consP (miFrame 0 (miPosAdd [Step.tens_l]) fT) (singleProgram (miFrame 1 (miPosAdd [Step.tens_r]) fT)))
    (ifProgram (isNatProgram miTag 8) (singleProgram (miFrame 1 (miPosAdd [Step.tens_r]) fT)) nil))
  (ifProgram (isNatProgram miTag 11) (Evaluation.Odd.Record.EvenProg.consP term (singleProgram term))
    (ifProgram (isNatProgram miTag 12) (Evaluation.Odd.Record.EvenProg.consP term (singleProgram term)) nil)))

/-- The entry of the token. -/
def miEntry : Program (MState P × MElem P) (REntry P) (MIB P) (rentryBits P) :=
  miTag.fanout ((getDP (natProgram 0) miWords []).fanout ((takeP miBd miPos).fanout miLocs))

/-- **The step of the pass**, as a program. -/
def mStepP : Program (MState P × MElem P) (MState P) (MIB P) (mstateBits P) :=
  ifProgram (isNatProgram (lengthProgram miStack) 0) miS
    ((ifProgram (andP (isNatProgram miK 0) (notP miSkip)) (Evaluation.Odd.Record.EvenProg.consP miEntry miOut) miOut).fanout
      (appP miPushes (dropP (natProgram 1) miStack)))

/-- **The program computes the step of the pass.** -/
theorem mStepP_run (s : MState P) (x : MElem P) : (mStepP (P := P)).run (s, x) = mStepE s x := by
  obtain ⟨o, st⟩ := s
  obtain ⟨t, toks, tf, td⟩ := x
  rcases st with _ | ⟨⟨k, pos, skip⟩, st⟩
  · simp [mStepP, mStepE, mStepN]
  simp only [mStepP, mStepE, mStepN, ifProgram_run, isNatProgram_run, lengthProgram_run, Program.comp_run,
    projectFirst_run, projectSecond_run, List.length_cons, Nat.add_one_ne_zero, decide_false, Bool.false_eq_true,
    ↓reduceIte, Program.fanout_run, andP_run, notP_run, getDP_run, natProgram_run, List.getD_cons_zero,
    Evaluation.Odd.Record.EvenProg.consP_run, appP_run, dropP_run, List.drop_succ_cons, List.drop_zero]
  congr 1
  · by_cases hk : k = 0 <;> cases skip <;>
      simp [hk, miEntry, natMulProgram_run, lengthProgram_run] <;> cases t.2.1 <;> rfl
  · congr 1
    simp only [miPushes, pushesOf, miFrame, miPosAdd, posAdd, miLeaf, leafOfT, ifProgram_run, isNatProgram_run,
      Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, getDP_run, natProgram_run,
      List.getD_cons_zero, singleProgram_run, Evaluation.Odd.Record.EvenProg.consP_run, constant_run, takeP_run,
      appP_run, natMulProgram_run, lengthProgram_run, notP_run, allBoolFramedListProgram_run, mapWithProgram_run,
      entProgram_run, inProgram_run]
    by_cases hk0 : k = 0
    · subst hk0
      by_cases h0 : t.1 = 0
      · simp [h0]
      by_cases h1 : t.1 = 1
      · simp [h1]
      by_cases h2 : t.1 = 2
      · simp [h2]
      by_cases h4 : t.1 = 4
      · simp [h4, foldl_and_true, List.all_eq]
      by_cases h5 : t.1 = 5
      · simp [h5]
      · simp [h0, h1, h2, h4, h5]
    · by_cases hk1 : k = 1
      · subst hk1
        by_cases h7 : t.1 = 7
        · simp [h7]
        by_cases h8 : t.1 = 8
        · simp [h8]
        · simp [h7, h8]
      · by_cases h11 : t.1 = 11
        · simp [hk0, hk1, h11]
        by_cases h12 : t.1 = 12
        · simp [hk0, hk1, h12]
        · simp [hk0, hk1, h11, h12]

end Prog

/-! ## The growth of the state -/

section Size

theorem tokenCount_ge {α : Type} (e : BitEncoding α) : ∀ l : List α, l.length + 1 ≤ listEncodingTokenCount e l
  | [] => by simp [listEncodingTokenCount]
  | x :: l => by have := tokenCount_ge e l; simp [listEncodingTokenCount]; omega

/-- A list has at least twice its length in size. -/
theorem lsize_ge_length {α : Type} (e : BitEncoding α) (l : List α) : 2 * (l.length + 1) ≤ (listBitEncoding e).size l := by
  rw [listBitEncoding_size]; have := tokenCount_ge e l; omega

theorem tokenCount_le {α : Type} (e : BitEncoding α) (M : ℕ) : ∀ l : List α, (∀ x ∈ l, e.size x ≤ M) →
    listEncodingTokenCount e l ≤ l.length * (M + 1) + 1
  | [], _ => by simp [listEncodingTokenCount]
  | x :: l, h => by
      have h1 := h x List.mem_cons_self
      have h2 := tokenCount_le e M l fun y hy => h y (List.mem_cons_of_mem _ hy)
      simp only [listEncodingTokenCount, List.length_cons]
      nlinarith

/-- A list of values of size at most `M` has size at most `2 (n (M + 1) + 1)`. -/
theorem lsize_le_of_forall {α : Type} (e : BitEncoding α) (M : ℕ) (l : List α) (h : ∀ x ∈ l, e.size x ≤ M) :
    (listBitEncoding e).size l ≤ 2 * (l.length * (M + 1) + 1) := by
  rw [listBitEncoding_size]; have := tokenCount_le e M l h; omega

/-- A member of a list is at most the list in size. -/
theorem size_le_lsize_of_mem {α : Type} (e : BitEncoding α) : ∀ (l : List α) (x : α), x ∈ l →
    e.size x ≤ (listBitEncoding e).size l
  | [], _, h => by simp at h
  | y :: l, x, h => by
      rw [listBitEncoding_size_cons']
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := size_le_lsize_of_mem e l x h; omega

theorem stepBits_size_le (s : Step) : stepBits.size s ≤ 2 := by
  cases s <;> simp [stepBits, injBits_size, stepCode, natBitEncoding_size_eq_natSize] <;> decide

theorem stepsBits_size_le (l : List Step) : stepsBits.size l ≤ 2 * (l.length * 3 + 1) :=
  lsize_le_of_forall stepBits 2 l fun s _ => stepBits_size_le s

theorem mframe_size_le {k : ℕ} (hk : k ≤ 2) (pos : List Step) (b : Bool) :
    mframeBits.size (k, pos, b) ≤ 12 * pos.length + 11 := by
  simp only [mframeBits, prodBitEncoding_size]
  have h1 : natBitEncoding.size k ≤ natBitEncoding.size 2 := natBitEncoding_size_mono hk
  have h2 : natBitEncoding.size 2 = 2 := by rw [natBitEncoding_size_eq_natSize]; decide
  have h3 := stepsBits_size_le pos
  have h4 : boolBitEncoding.size b = 1 := by cases b <;> rfl
  simp only [NB, BB] at *
  omega

theorem pushesOf_size_le (k : ℕ) (pos : List Step) (t : DTok P) (leafOf : List SItem → Bool) (Bd : ℕ) :
    (listBitEncoding mframeBits).size (pushesOf leafOf Bd k pos t) ≤ 2 * (2 * (12 * Bd + 12) + 1) := by
  have hlen : (pushesOf leafOf Bd k pos t).length ≤ 2 := by
    unfold pushesOf; split_ifs <;> simp
  have hmem : ∀ f ∈ pushesOf leafOf Bd k pos t, mframeBits.size f ≤ 12 * Bd + 11 := by
    intro f hf
    have hf2 : f.1 ≤ 2 ∧ f.2.1.length ≤ Bd := by
      unfold pushesOf at hf
      split_ifs at hf <;> simp at hf <;> (try rcases hf with rfl | rfl) <;> (try subst hf) <;> simp [posAdd]
    obtain ⟨k', p', b⟩ := f
    simp only at hf2
    have := mframe_size_le (k := k') hf2.1 p' b
    omega
  have := lsize_le_of_forall mframeBits (12 * Bd + 11) _ hmem
  nlinarith

end Size

section Size2

theorem rentry_size_le (t : DTok P) (pos : List Step) (Bd : ℕ) :
    (rentryBits P).size (t.1, t.2.1.headD [], pos.take Bd, t.2.2.2.1) ≤ 5 * (dtokBits P).size t + 12 * Bd + 7 := by
  obtain ⟨tg, wsd, pc, lc, fl⟩ := t
  have hT : (dtokBits P).size (tg, wsd, pc, lc, fl) = 2 * natBitEncoding.size tg + 1 +
      (2 * (listBitEncoding swBits).size wsd + 1 + (2 * (optionBitEncoding (spieceBits P)).size pc + 1 +
        (2 * (listBitEncoding (compressBits (S := P.R.signature))).size lc + 1 + natBitEncoding.size fl))) := by
    simp only [dtokBits, prodBitEncoding_size]
  have hE : (rentryBits P).size (tg, wsd.headD [], pos.take Bd, lc) = 2 * natBitEncoding.size tg + 1 +
      (2 * swBits.size (wsd.headD []) + 1 + (2 * stepsBits.size (pos.take Bd) + 1 +
        (listBitEncoding (compressBits (S := P.R.signature))).size lc)) := by
    simp only [rentryBits, prodBitEncoding_size]
  have hport : swBits.size (wsd.headD []) ≤ (listBitEncoding swBits).size wsd := by
    cases wsd with
    | nil => show swBits.size [] ≤ (listBitEncoding swBits).size []; rw [lsize_nil, lsize_nil]
    | cons w rest => exact size_le_lsize_of_mem swBits _ w List.mem_cons_self
  have hpos : stepsBits.size (pos.take Bd) ≤ 2 * (Bd * 3 + 1) := by
    have := stepsBits_size_le (pos.take Bd)
    have : (pos.take Bd).length ≤ Bd := by simp
    nlinarith
  simp only at hT hE ⊢
  rw [hE, hT]
  omega

/-- **The step of the pass grows the state by at most `116 · |x| + 82`.** -/
theorem mStepE_size (s : MState P) (x : MElem P) :
    (mstateBits P).size (mStepE s x) ≤ (mstateBits P).size s + 116 * (melemBits P).size x + 82 := by
  obtain ⟨o, st⟩ := s
  obtain ⟨t, toks, tf, td⟩ := x
  have hX : (melemBits P).size (t, toks, tf, td) = 2 * (dtokBits P).size t + 1 +
      (2 * (dtoksBits P).size toks + 1 + (2 * (listBitEncoding BB).size tf + 1 + (listBitEncoding BB).size td)) := by
    simp only [melemBits, prodBitEncoding_size]
  have htoks := lsize_ge_length (dtokBits P) toks
  rcases st with _ | ⟨fr, st⟩
  · simp only [mStepE, mStepN]; omega
  simp only [mStepE, mStepN]
  have hS : ∀ (o' : List (REntry P)) (st' : List MFrame),
      (mstateBits P).size (o', st') = 2 * (listBitEncoding (rentryBits P)).size o' + 1 +
        (listBitEncoding mframeBits).size st' := fun _ _ => by simp only [mstateBits, prodBitEncoding_size]
  rw [hS, hS]
  have hpush := pushesOf_size_le fr.1 fr.2.1 t (leafOfT tf td) (4 * toks.length)
  have happ := lsize_append_le mframeBits (pushesOf (leafOfT tf td) (4 * toks.length) fr.1 fr.2.1 t) st
  have hcons : (listBitEncoding mframeBits).size st ≤ (listBitEncoding mframeBits).size (fr :: st) := by
    rw [listBitEncoding_size_cons']; omega
  have hent := rentry_size_le t fr.2.1 (4 * toks.length)
  have hout : (listBitEncoding (rentryBits P)).size
      (if fr.1 = 0 ∧ fr.2.2 = false then (t.1, t.2.1.headD [], fr.2.1.take (4 * toks.length), t.2.2.2.1) :: o else o) ≤
      (listBitEncoding (rentryBits P)).size o + 2 * (5 * (dtokBits P).size t + 12 * (4 * toks.length) + 8) := by
    split_ifs
    · rw [listBitEncoding_size_cons']; omega
    · omega
  simp only [MFrame] at hpush
  nlinarith

end Size2

end SymPlGH.Paper.Section14Record
