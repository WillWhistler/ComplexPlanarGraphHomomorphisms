module

public import SymPlGH.Even.Direct.OrbitKeysProgBound

/-!
# The parities of the codes of a function program of marks, as a program

See Lemma 14.34.

Every node of a function program of marks flips the orientation by a parity: a base node by its code, a composite by
the sum of the parities of its two nodes (`parityStep`). One pass over the nodes lists the parities (`paritiesFrom`),
and the parity of a code is the entry of the list (`bitOf_eq`); the pass is a program (`fpBitsProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.OrbitKeys

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.Algorithm.Bands
open SymPlGH.Record.Direct.CompileProg (NB BB fNCB fnNodeBits fnNodeCode ifProgram ifProgram_run xorP xorProgram_run optCase
  optCase_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run getDP getDP_run)

/-- **The parity of a node** from the parities of the nodes before it. -/
def parityStep (acc : List Bool) : FnNode Bool → Bool
  | .base b => b
  | .comp a c => xor (acc.getD a false) (acc.getD c false)

/-- The parities of the nodes after those of a prefix. -/
def paritiesFrom (acc : List Bool) (fp : List (FnNode Bool)) : List Bool :=
  fp.foldl (fun acc n => acc ++ [parityStep acc n]) acc

/-- The values of a function program of flips are the flips of its parities. -/
theorem fnValuesFrom_paritiesFrom : ∀ (fp : List (FnNode Bool)) (acc : List Bool),
    fnValuesFrom flipB (acc.map flipB) fp = (paritiesFrom acc fp).map flipB
  | [], acc => rfl
  | n :: fp, acc => by
      have e : n.read flipB (acc.map flipB) = flipB (parityStep acc n) := by
        cases n with
        | base b => rfl
        | comp a c => simp only [FnNode.read, getD_map_flipB, flipB_comp, parityStep]
      show fnValuesFrom flipB (acc.map flipB ++ [n.read flipB (acc.map flipB)]) fp = _
      rw [e, show acc.map flipB ++ [flipB (parityStep acc n)] = (acc ++ [parityStep acc n]).map flipB by simp]
      exact fnValuesFrom_paritiesFrom fp _

/-- **The parity of a code is the entry of the list of the parities.** -/
theorem bitOf_eq (fp : List (FnNode Bool)) (f : ℕ) : bitOf fp f = (paritiesFrom [] fp).getD f false := by
  have h := fnValuesFrom_paritiesFrom fp []
  rw [List.map_nil] at h
  unfold bitOf fnEval
  rw [h, getD_map_flipB]
  simp [flipB]

/-- The parities extend the accumulator by one entry per node. -/
theorem paritiesFrom_append : ∀ (fp : List (FnNode Bool)) (acc : List Bool),
    ∃ new, paritiesFrom acc fp = acc ++ new ∧ new.length = fp.length
  | [], acc => ⟨[], by simp [paritiesFrom], rfl⟩
  | n :: fp, acc => by
      obtain ⟨new, h1, h2⟩ := paritiesFrom_append fp (acc ++ [parityStep acc n])
      refine ⟨parityStep acc n :: new, ?_, by simp [h2]⟩
      show paritiesFrom (acc ++ [parityStep acc n]) fp = _
      rw [h1]
      simp

/-- The code of a node of a function program of marks. -/
def fnCodeBP : Program (FnNode Bool) (Option Bool × ℕ × ℕ) (fnNodeBits BB) (fNCB BB) :=
  Program.ofEncodedWord (fNCB BB) (encodeAsBits (fnNodeBits BB)) fnNodeCode fun _ => rfl

/-- Running the program `fnCodeBP` on `n` returns `fnNodeCode n`. -/
@[simp] theorem fnCodeBP_run (n : FnNode Bool) : fnCodeBP.run n = fnNodeCode n := rfl

/-- One node of the parities: the parity of the node written after the parities before it. -/
def parityS (s : List Bool × FnNode Bool) : List Bool := s.1 ++ [parityStep s.1 s.2]

/-- One node of the parities, as a program. -/
def parityClient0 : Program (List Bool × FnNode Bool) (List Bool) (prodBitEncoding (listBitEncoding BB)
    (fnNodeBits BB)) (listBitEncoding BB) :=
  let I := prodBitEncoding (listBitEncoding BB) (fnNodeBits BB)
  let acc : Program _ (List Bool) I (listBitEncoding BB) := projectFirst _ _
  let code : Program _ (Option Bool × ℕ × ℕ) I (fNCB BB) := fnCodeBP.comp (projectSecond _ _)
  let o : Program _ (Option Bool) I (optionBitEncoding BB) := (projectFirst _ _).comp code
  let a : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectSecond _ _).comp code)
  let c : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond _ _).comp code)
  appP acc (singleProgram (optCase o false (projectFirst BB I) (xorP (getDP a acc false) (getDP c acc false))))

/-- Running the program `parityClient0` on `s` returns `parityS s`. -/
theorem parityClient0_run (s : List Bool × FnNode Bool) : parityClient0.run s = parityS s := by
  obtain ⟨acc, n⟩ := s
  cases n with
  | base b =>
      simp only [parityClient0, appP_run, singleProgram_run, optCase_run, Program.comp_run, projectFirst_run,
        projectSecond_run, fnCodeBP_run, fnNodeCode, parityS, parityStep]
  | comp a c =>
      simp only [parityClient0, appP_run, singleProgram_run, optCase_run, Program.comp_run, projectFirst_run,
        projectSecond_run, fnCodeBP_run, fnNodeCode, parityS, parityStep, xorProgram_run, getDP_run]

/-- One node of the parities, its run the step. -/
def parityClient : Program (List Bool × FnNode Bool) (List Bool) (prodBitEncoding (listBitEncoding BB)
    (fnNodeBits BB)) (listBitEncoding BB) :=
  parityClient0.transport parityS parityClient0_run

/-- The constant of the bound of the states of the parities. -/
def parityConstant : ℕ := 10

/-- The intermediate states of the parity fold are bounded by a monomial in the input size. -/
theorem parity_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound (listBitEncoding BB) (fnNodeBits BB) parityS
      (monomialMajorant parityConstant 1) := by
  intro st entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding (listBitEncoding BB) (fnNodeBits BB)).size (st, entries) =
      2 * (listBitEncoding BB).size st + 1 + (listBitEncoding (fnNodeBits BB)).size entries :=
    prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding (listBitEncoding BB) (fnNodeBits BB)).size (st, entries) = A at hin ⊢
  have run : TM2ThreadedListFold.stateAfter parityS st consumed = paritiesFrom st consumed := rfl
  rw [run]
  obtain ⟨new, h1, h2⟩ := paritiesFrom_append consumed st
  rw [h1]
  have hc : consumed.length ≤ A := by
    have := length_le_listBitEncodingSize (fnNodeBits BB) entries
    have : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  have happ := listBitEncoding_size_append BB st new
  have hnew : (listBitEncoding BB).size new ≤ 2 * (new.length * (1 + 1) + 1) :=
    listBitEncoding_size_le BB new 1 fun b _ => by simp [boolBitEncoding_size]
  rw [monomialMajorant_eval, parityConstant, pow_one]
  omega

/-- **The parities of the nodes of a function program of marks**, as a program. -/
def fpBitsProgram : Program (List (FnNode Bool)) (List Bool) (listBitEncoding (fnNodeBits BB)) (listBitEncoding BB) :=
  (threadedListFold (listBitEncoding BB) (fnNodeBits BB) parityClient parityConstant 1 parity_prefixBound).comp
    ((constant _ (listBitEncoding BB) []).fanout (Program.identity _))

/-- **The program lists the parities of the codes**: its entry at a code is the parity of the code. -/
theorem fpBitsProgram_run (fp : List (FnNode Bool)) : fpBitsProgram.run fp = paritiesFrom [] fp := by
  simp only [fpBitsProgram, Program.comp_run, Program.fanout_run, constant_run, Program.identity_run]
  rfl

/-- The bit of a function is read off the parities computed by the program. -/
theorem bitOf_fpBitsP (fp : List (FnNode Bool)) : bitOf fp = fun f => (fpBitsProgram.run fp).getD f false := by
  funext f
  rw [fpBitsProgram_run, bitOf_eq]

end SymPlGH.Record.Direct.OrbitKeys
