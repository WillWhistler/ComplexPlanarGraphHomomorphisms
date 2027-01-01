module

public import SymPlGH.Paper.Section14DecorationsProgramPoly
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramFold
public import SymPlGH.Even.Direct.LabelledTextLiftsProgram
public import SymPlGH.Even.Direct.RReduceProgram
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListCons
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListAttachRetained
public import SymPlGH.Complexity.Structured.Finite

/-!
# The run of the sequence of multiplications of Lemma 14.47 as a program (for Lemma 14.36)

The bijections `a_o`, `b₁`, `b₂`, `b` of Lemma 14.47 are obtained by the multiplications of a sequence that does not
depend on the labels (`RibbonDiagram.slp`, printed by `slpProgram`), run on the lists of the leaves. In the proof of
Lemma 14.36 they are read at a tuple: the sequence is run in a finite group on the values of the leaves at the tuple.
This file runs a sequence of instructions in a finite group by a program: the registers written so far are kept in a
list, newest first, and every instruction multiplies the values of two registers, read from the list or, for a register
not yet written, from the values at the start (`env0`).

* `slpLookup`, `slpStep`: the value of a register after a list of written registers, one instruction;
* `runInstrs_eq_slpLookup`: **the run of a list of instructions reads the registers of the list of written registers**;
* `slpEvalP`, `slpEvalP_run`: **the program of the run** of a list of instructions at the values of the leaves read by a
  program at a context, read at a register.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run listBitEncoding_size_eq_sum)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run ltP ltP_run isNatProgram isNatProgram_run boundedFold
  boundedFold_run)
open SymPlGH.Record.Direct (finTypeBits)
open SymPlGH.Complexity.TM2ThreadedListFold (stateAfter)

variable {M : Type} [Group M] [Fintype M] [DecidableEq M]

/-! ## The semantics -/

/-- The instruction of a code. -/
def Instr.ofCode (c : InstrC) : Instr := ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2⟩

theorem Instr.ofCode_code (i : Instr) : Instr.ofCode i.code = i := rfl

/-- **The value of a register** after a list of written registers (newest first), the value at the start at a register
not written: the value of the leaf `j` at the register `(0, j, _, _)`, `1` at the others. -/
def slpLookup (acc : List (Reg × M)) (lv : ℕ → M) (x : Reg) : M :=
  if (acc.map Prod.fst).idxOf x < acc.length then ((acc.map Prod.snd)[(acc.map Prod.fst).idxOf x]?).getD 1
  else if x.1 = 0 then lv x.2.1 else 1

/-- **One instruction** on the list of written registers. -/
def slpStep (lv : ℕ → M) (acc : List (Reg × M)) (c : InstrC) : List (Reg × M) :=
  (c.1, invIf (slpLookup acc lv c.2.1) c.2.2.1 * invIf (slpLookup acc lv c.2.2.2.1) c.2.2.2.2) :: acc

omit [Fintype M] [DecidableEq M] in
theorem slpLookup_nil (lv : ℕ → M) (x : Reg) : slpLookup [] lv x = env0 lv x := by
  simp [slpLookup, env0]

omit [Fintype M] [DecidableEq M] in
theorem slpLookup_cons (acc : List (Reg × M)) (lv : ℕ → M) (d : Reg) (v : M) (x : Reg) :
    slpLookup ((d, v) :: acc) lv x = if x = d then v else slpLookup acc lv x := by
  unfold slpLookup
  simp only [List.map_cons, List.length_cons]
  by_cases h : x = d
  · subst h
    rw [List.idxOf_cons_self]
    simp
  · rw [List.idxOf_cons_ne _ (Ne.symm h)]
    simp only [h, ite_false, List.getElem?_cons_succ, Nat.succ_lt_succ_iff]

/-- **The run of a list of instructions reads the registers of the list of written registers.** -/
theorem runInstrs_eq_slpLookup (lv : ℕ → M) (L : List Instr) (x : Reg) :
    runInstrs L (env0 lv) x = slpLookup ((L.map Instr.code).foldl (slpStep lv) []) lv x := by
  induction L using List.reverseRecOn generalizing x with
  | nil => exact (slpLookup_nil lv x).symm
  | append_singleton L i ih =>
      have k1 : ((L ++ [i]).map Instr.code).foldl (slpStep lv) [] =
          slpStep lv ((L.map Instr.code).foldl (slpStep lv) []) i.code := by
        rw [List.map_append, List.foldl_append]
        rfl
      have k2 : runInstrs (L ++ [i]) (env0 lv) =
          stepInstr (runInstrs L (env0 lv)) i := by
        unfold runInstrs
        rw [List.foldl_append]
        rfl
      rw [k1, k2, slpStep, slpLookup_cons]
      simp only [stepInstr, Function.update_apply, Instr.val, Instr.code]
      by_cases h : x = i.dst
      · simp only [h, ite_true]
        rw [ih, ih]
      · simp only [h, ite_false]
        exact ih x

/-! ## The program -/

variable {Ctx : Type} {eC : BitEncoding Ctx} (leafP : Program (Ctx × ℕ) M (prodBitEncoding eC NB) (finTypeBits M))

variable (M) in
/-- The encoding of the written registers. -/
abbrev slpAccB : BitEncoding (List (Reg × M)) := listBitEncoding (prodBitEncoding regB (finTypeBits M))

/-- The encoding of an instruction with the context of the values of the leaves. -/
abbrev slpEntryB (eC : BitEncoding Ctx) : BitEncoding (InstrC × Ctx) := prodBitEncoding InstrB eC

/-- The lookup of a register as a program, the value of a leaf read by `leafP` at the context. -/
def slpLookupP {I : Type} {eI : BitEncoding I} (accP : Program I (List (Reg × M)) eI (slpAccB M))
    (ctxP : Program I Ctx eI eC) (xP : Program I Reg eI regB) : Program I M eI (finTypeBits M) :=
  let idxP : Program I ℕ eI NB :=
    (firstIndexFramedList regB).comp (xP.fanout ((mapFramedList (projectFirst regB (finTypeBits M))).comp accP))
  ifProgram (ltP idxP ((lengthFramedList _).comp accP))
    ((selectFramedListGetD (finTypeBits M) 1).comp
      (idxP.fanout ((mapFramedList (projectSecond regB (finTypeBits M))).comp accP)))
    (ifProgram (isNatProgram ((projectFirst _ _).comp xP) 0)
      (leafP.comp (ctxP.fanout ((projectFirst _ _).comp ((projectSecond _ _).comp xP))))
      (constant _ _ 1))

omit [DecidableEq M] in
theorem slpLookupP_run {I : Type} {eI : BitEncoding I} (accP : Program I (List (Reg × M)) eI (slpAccB M))
    (ctxP : Program I Ctx eI eC) (xP : Program I Reg eI regB) (i : I) :
    (slpLookupP leafP accP ctxP xP).run i =
      slpLookup (accP.run i) (fun j => leafP.run (ctxP.run i, j)) (xP.run i) := by
  have e1 : (projectFirst regB (finTypeBits M)).run = Prod.fst := funext fun p => projectFirst_run _ _ p
  have e2 : (projectSecond regB (finTypeBits M)).run = Prod.snd := funext fun p => projectSecond_run _ _ p
  simp only [slpLookupP, ifProgram_run, ltP_run, Program.comp_run, Program.fanout_run, firstIndexFramedList_run,
    mapFramedList_run, e1, e2]
  simp only [lengthFramedList_run, selectFramedListGetD_run, isNatProgram_run,
    projectFirst_run, projectSecond_run, constant_run, slpLookup, List.length_map]
  split_ifs <;> simp_all

/-- The product of the two values of an instruction, as a program of finite domain. -/
def slpMulP : Program (M × Bool × M × Bool) M
    (prodBitEncoding (finTypeBits M) (prodBitEncoding BB (prodBitEncoding (finTypeBits M) BB))) (finTypeBits M) :=
  ofFiniteDomain _ _ fun p => invIf p.1 p.2.1 * invIf p.2.2.1 p.2.2.2

/-- **One instruction as a program**, on the written registers and the instruction with the context. -/
def slpStepP : Program (List (Reg × M) × (InstrC × Ctx)) (List (Reg × M))
    (prodBitEncoding (slpAccB M) (slpEntryB eC)) (slpAccB M) :=
  let accP : Program (List (Reg × M) × (InstrC × Ctx)) (List (Reg × M)) (prodBitEncoding (slpAccB M) (slpEntryB eC))
      (slpAccB M) := projectFirst _ _
  let ctxP : Program (List (Reg × M) × (InstrC × Ctx)) Ctx (prodBitEncoding (slpAccB M) (slpEntryB eC)) eC :=
    (projectSecond _ _).comp (projectSecond _ _)
  let cP : Program (List (Reg × M) × (InstrC × Ctx)) InstrC (prodBitEncoding (slpAccB M) (slpEntryB eC)) InstrB :=
    (projectFirst _ _).comp (projectSecond _ _)
  let aP := (projectFirst _ _).comp ((projectSecond _ _).comp cP)
  let iaP := (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp cP))
  let bP := (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp cP)))
  let ibP := (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp cP)))
  (consFramedList (prodBitEncoding regB (finTypeBits M))).comp
    ((((projectFirst _ _).comp cP).fanout (slpMulP.comp ((slpLookupP leafP accP ctxP aP).fanout
      (iaP.fanout ((slpLookupP leafP accP ctxP bP).fanout ibP))))).fanout accP)

theorem slpStepP_run (acc : List (Reg × M)) (c : InstrC) (ctx : Ctx) :
    (slpStepP leafP).run (acc, (c, ctx)) = slpStep (fun j => leafP.run (ctx, j)) acc c := by
  simp only [slpStepP, Program.comp_run, Program.fanout_run, consFramedList_run, projectFirst_run,
    projectSecond_run, slpLookupP_run, slpMulP, ofFiniteDomain_run, slpStep]

/-- The largest size of an encoded member of the group. -/
def slpValMax : ℕ := (Finset.univ : Finset M).sup (finTypeBits M).size

omit [Group M] [DecidableEq M] in
theorem slpVal_le (v : M) : (finTypeBits M).size v ≤ slpValMax (M := M) :=
  Finset.le_sup (f := (finTypeBits M).size) (Finset.mem_univ v)

/-- The written registers grow by at most the size of the entries and a constant per entry. -/
theorem slpStep_fold_size (lf : Ctx → ℕ → M) (l : List (InstrC × Ctx)) (acc : List (Reg × M)) :
    (((l.foldl (fun s e => slpStep (lf e.2) s e.1) acc).map
      fun p => (prodBitEncoding regB (finTypeBits M)).size p + 1).sum)
      ≤ (acc.map fun p => (prodBitEncoding regB (finTypeBits M)).size p + 1).sum +
        (l.map fun e => (slpEntryB eC).size e + slpValMax (M := M) + 2).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons e l ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      refine le_trans (ih _) ?_
      have hd : ∀ v : M, (prodBitEncoding regB (finTypeBits M)).size (e.1.1, v) ≤
          (slpEntryB eC).size e + slpValMax (M := M) + 1 := by
        intro v
        simp only [prodBitEncoding_size]
        have := slpVal_le v
        omega
      have := hd (invIf (slpLookup acc (lf e.2) e.1.2.1) e.1.2.2.1 *
        invIf (slpLookup acc (lf e.2) e.1.2.2.2.1) e.1.2.2.2.2)
      simp only [slpStep, List.map_cons, List.sum_cons]
      omega

/-- The constant of the size bound of the run. -/
def slpCap : ℕ := 2 * (slpValMax (M := M) + 3)

/-- **The program of the run of a list of instructions** at the values of the leaves read by `leafP` at a context,
read at a register. -/
def slpEvalP : Program ((List InstrC × Ctx) × Reg) M
    (prodBitEncoding (prodBitEncoding (listBitEncoding InstrB) eC) regB) (finTypeBits M) :=
  let entriesP : Program ((List InstrC × Ctx) × Reg) (List (InstrC × Ctx))
      (prodBitEncoding (prodBitEncoding (listBitEncoding InstrB) eC) regB) (listBitEncoding (slpEntryB eC)) :=
    (attachRetainedToFramedList InstrB eC).comp (projectFirst _ _)
  let foldP : Program (List (Reg × M) × List (InstrC × Ctx)) (List (Reg × M))
      (prodBitEncoding (slpAccB M) (listBitEncoding (slpEntryB eC))) (slpAccB M) :=
    boundedFold (slpAccB M) (slpEntryB eC) (slpStepP leafP) [] (slpCap (M := M)) 1
  slpLookupP leafP (foldP.comp ((constant _ (slpAccB M) []).fanout entriesP))
    ((projectSecond _ _).comp (projectFirst _ _)) (projectSecond _ _)

theorem slpEvalP_fold (L : List InstrC) (ctx : Ctx) :
    (boundedFold (slpAccB M) (slpEntryB eC) (slpStepP leafP) [] (slpCap (M := M)) 1).run
      ([], L.map fun c => (c, ctx)) = L.foldl (slpStep (fun j => leafP.run (ctx, j))) [] := by
  rw [boundedFold_run]
  · rw [List.foldl_map]
    congr 1
    funext s c
    exact slpStepP_run leafP s c ctx
  · intro consumed remaining h
    have hst : stateAfter (slpStepP leafP).run [] consumed =
        consumed.foldl (fun s e => slpStep (fun j => leafP.run (e.2, j)) s e.1) [] := by
      unfold stateAfter
      congr 1
      funext s e
      exact slpStepP_run leafP s e.1 e.2
    rw [hst, listBitEncoding_size_eq_sum]
    have h1 := slpStep_fold_size (eC := eC) (fun c j => leafP.run (c, j)) consumed []
    simp only [List.map_nil, List.sum_nil, Nat.zero_add] at h1
    have h2 : (consumed.map fun e => (slpEntryB eC).size e + slpValMax (M := M) + 2).sum ≤
        (slpValMax (M := M) + 2) * (listBitEncoding (slpEntryB eC)).size (L.map fun c => (c, ctx)) := by
      have hsub : (consumed.map fun e => (slpEntryB eC).size e + 1).sum ≤
          ((L.map fun c => (c, ctx)).map fun e => (slpEntryB eC).size e + 1).sum := by
        rw [h, List.map_append, List.sum_append]
        omega
      have hs := listBitEncoding_size_eq_sum (slpEntryB eC) (L.map fun c => (c, ctx))
      have hle : (consumed.map fun e => (slpEntryB eC).size e + slpValMax (M := M) + 2).sum ≤
          (consumed.map fun e => (slpValMax (M := M) + 2) * ((slpEntryB eC).size e + 1)).sum :=
        List.sum_le_sum fun e _ => by nlinarith
      rw [List.sum_map_mul_left] at hle
      rw [hs]
      nlinarith
    rw [prodBitEncoding_size, pow_one, slpCap]
    nlinarith

/-- **The program computes the run of the list of instructions** at the values of the leaves read by `leafP` at the
context, at the register. -/
theorem slpEvalP_run (L : List Instr) (ctx : Ctx) (x : Reg) :
    (slpEvalP leafP).run ((L.map Instr.code, ctx), x) = runInstrs L (env0 fun j => leafP.run (ctx, j)) x := by
  rw [runInstrs_eq_slpLookup]
  simp only [slpEvalP, slpLookupP_run, Program.comp_run, Program.fanout_run, constant_run, projectFirst_run,
    projectSecond_run, attachRetainedToFramedList_run]
  rw [slpEvalP_fold]

end SymPlGH.Paper.Section14Record
