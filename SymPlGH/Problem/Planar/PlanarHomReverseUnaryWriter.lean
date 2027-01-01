module

public import SymPlGH.Problem.Planar.PlanarHomReverseEdgeListWriter
public import PlanarHom.StackTransfer
public import Mathlib.Tactic

/-!
# Source unary vertex rows in the public graph word

The source represents a vertex count by one true bit per vertex. The
public graph word uses one `Γ′.bit true` symbol per vertex. This finite
TM2 emits that symbol's exact three-bit code for each source marker.
-/

@[expose] public section

namespace PlanarCounting.Statement.ReverseUnary

open Turing Turing.TM2 PlanarHom.Complexity
open PlanarHom.MachineComposition

/-- The stacks of the machine. -/
inductive Stack | input | output deriving DecidableEq
instance : Fintype Stack where
  elems := { .input, .output }
  complete x := by cases x <;> simp

/-- The control labels of the machine. -/
inductive Label | scan | reverse | halt deriving DecidableEq
instance : Fintype Label where
  elems := { .scan, .reverse, .halt }
  complete x := by cases x <;> simp

/-- The local state of the machine. -/
abbrev State := Unit × Option Bool
/-- The instructions of the stack machine writing the unary rows. -/
abbrev Instr := Stmt (fun _ : Stack => Bool) Label State

/-- The contents of the two stacks. -/
def store (input output : Bits) : Stack → Bits
  | .input => input
  | .output => output

/-- The instruction jumping to a label. -/
def goto (label : Label) : Instr :=
  .load (fun _ => ((), none)) (.goto fun _ => label)

/-- The program of the unary row writer, by label. -/
def program : Label → Instr
  | .scan =>
      .pop .input (fun v bit => (v.1, bit)) <|
        .branch (fun v => v.2.isSome)
          (.push .output (fun _ => true) <|
            .push .output (fun _ => false) <|
              .push .output (fun _ => false) (goto .scan))
          (goto .reverse)
  | .reverse =>
      transferStmt .output .input id id .reverse .halt
  | .halt => .halt

/-- The finite TM2 machine of this file. -/
def machine : FinTM2 where
  K := Stack
  Γ := fun _ => Bool
  k₀ := .input
  k₁ := .input
  Λ := Label
  main := .scan
  σ := State
  initialState := ((), none)
  Γk₀Fin := inferInstance
  m := program

/-- The configuration with label `label`, the empty local state `((), none)`, and stacks `store
    input output`. -/
def cfg (label : Label) (input output : Bits) : machine.Cfg :=
  ⟨some label, ((), none), store input output⟩

/-- The configuration after `n` machine steps, if the machine has not halted. -/
abbrev iter (n : ℕ) (c : machine.Cfg) : Option machine.Cfg :=
  (fun c : Option machine.Cfg => c.bind machine.step)^[n] (some c)

private theorem iter_step {c d : machine.Cfg}
    (h : machine.step c = some d) : iter 1 c = some d := by
  change (some c).bind machine.step = some d
  simpa only [Option.bind_some] using h

private theorem iter_trans {c d e : machine.Cfg} {n m : ℕ}
    (h : iter n c = some d) (h' : iter m d = some e) :
    iter (m + n) c = some e := by
  unfold iter at *
  rw [Function.iterate_add_apply, h]
  exact h'

private theorem scan_bit (bit : Bool) (input out : Bits) :
    machine.step (cfg .scan (bit :: input) out) =
      some (cfg .scan input ([false, false, true] ++ out)) := by
  simp [machine, FinTM2.step, step, program, goto, stepAux,
    cfg, store]
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · funext stack
    cases stack <;> rfl

private theorem scan_end (out : Bits) :
    machine.step (cfg .scan [] out) =
      some (cfg .reverse [] out) := by
  simp [machine, FinTM2.step, step, program, goto, stepAux,
    cfg, store]
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · funext stack
    cases stack <;> rfl

/-- The target word of `n` empty unary rows. -/
def targetWord (n : ℕ) : Bits :=
  (List.replicate n [true, false, false]).flatten

private theorem targetWord_succ (n : ℕ) :
    targetWord (n + 1) = targetWord n ++ [true, false, false] := by
  simp [targetWord, List.replicate_succ']

private theorem targetWord_reverse_comm (n : ℕ) :
    (targetWord n).reverse ++ [false, false, true] =
      [false, false, true] ++ (targetWord n).reverse := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [targetWord_succ, List.reverse_append, ih]

private theorem scan_run (input out : Bits) :
    iter (input.length + 1) (cfg .scan input out) =
      some (cfg .reverse [] ((targetWord input.length).reverse ++ out)) := by
  induction input generalizing out with
  | nil =>
      simpa [targetWord] using iter_step (scan_end out)
  | cons bit input ih =>
      have hs := iter_step (scan_bit bit input out)
      have hr := iter_trans hs (ih ([false, false, true] ++ out))
      have hword :
          (targetWord input.length).reverse ++
              ([false, false, true] ++ out) =
            (targetWord (input.length + 1)).reverse ++ out := by
        calc
          _ = ((targetWord input.length).reverse ++
              [false, false, true]) ++ out := by rw [List.append_assoc]
          _ = ([false, false, true] ++
              (targetWord input.length).reverse) ++ out := by
                rw [targetWord_reverse_comm]
          _ = _ := by
            rw [targetWord_succ, List.reverse_append]
            rfl
      rw [hword] at hr
      simpa [Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using hr

private theorem reverse_bit (bit : Bool) (input out : Bits) :
    machine.step (cfg .reverse input (bit :: out)) =
      some (cfg .reverse (bit :: input) out) := by
  simp [machine, FinTM2.step, step, program, transferStmt,
    stepAux, cfg, store]
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · funext stack
    cases stack <;> rfl

private theorem reverse_end (input : Bits) :
    machine.step (cfg .reverse input []) =
      some (cfg .halt input []) := by
  simp [machine, FinTM2.step, step, program, transferStmt,
    stepAux, cfg, store]
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · funext stack
    cases stack <;> rfl

private theorem reverse_run (out input : Bits) :
    iter (out.length + 1) (cfg .reverse input out) =
      some (cfg .halt (out.reverse ++ input) []) := by
  induction out generalizing input with
  | nil =>
      simpa using iter_step (reverse_end input)
  | cons bit out ih =>
      have hs := iter_step (reverse_bit bit input out)
      have hr := iter_trans hs (ih (bit :: input))
      simpa [List.reverse_cons, List.append_assoc,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr

private theorem halt_step (word : Bits) :
    machine.step (cfg .halt word []) =
      some (haltList machine word) := by
  change some (stepAux (machine.m .halt) ((), none)
    (store word [])) = _
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · funext stack
    cases stack <;> simp [machine, program, stepAux,
      store, haltList, Eq.mpr]

theorem targetWord_eq_public (n : ℕ) :
    targetWord n =
      SymPlGH.Bridge.encodeAlphabetWord (encodeUnaryNat n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [targetWord_succ, ih]
      simp [encodeUnaryNat, List.replicate_succ',
        SymPlGH.Bridge.encodeAlphabetWord,
        SymPlGH.Bridge.encodeAlphabetSymbol]

theorem PlanarHomReverseUnaryWriter.run (n : ℕ) :
    iter (4 * n + 3)
      (initList machine (BitEncoding.unaryNat.encode n)) =
        some (haltList machine (targetWord n)) := by
  have hi : initList machine (BitEncoding.unaryNat.encode n) =
      cfg .scan (List.replicate n true) [] := by
    apply cfg_ext
    · rfl
    · rfl
    · funext stack
      cases stack <;>
        simp [machine, initList, cfg, store,
          BitEncoding.unaryNat,
          PlanarHom.InputLengthMachine.unary_eq_replicate,
          Eq.mpr]
  rw [hi]
  have hs := scan_run (List.replicate n true) []
  simp only [List.length_replicate, List.append_nil] at hs
  have hr := reverse_run (targetWord n).reverse []
  simp only [List.reverse_reverse, List.append_nil] at hr
  have hh := iter_step (halt_step (targetWord n))
  have h := iter_trans (iter_trans hs hr) hh
  have hlen : (targetWord n).length = n * 3 := by
    simp [targetWord, List.length_flatten]
  simp only [List.length_reverse, hlen] at h
  have htime : 4 * n + 3 = 1 + (n * 3 + 1 + (n + 1)) := by
    omega
  rw [htime]
  exact h
open PlanarHomReverseUnaryWriter

/-- The source unary word is converted to the exact bitized public vertex
row in linear standard-TM2 time. -/
noncomputable def writer :
    Turing.TM2ComputableInPolyTime
      BitEncoding.unaryNat.encode
      (fun n => SymPlGH.Bridge.encodeAlphabetWord
        (encodeUnaryNat n))
      (id : ℕ → ℕ) where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 4 * Polynomial.X + Polynomial.C 3
  outputsFun n := {
    steps := 4 * n + 3
    evals_in_steps := by
      simp only [Equiv.refl, Option.map_some]
      simp only [machine, List.map_id, id_eq]
      have hflip (tm : FinTM2) :
          (flip bind tm.step :
            Option tm.Cfg → Option tm.Cfg) =
          (fun c => c.bind tm.step) := by
        funext c
        rfl
      rw [hflip]
      simpa only [machine, iter, targetWord_eq_public] using run n
    steps_le_m := by
      simp [BitEncoding.unaryNat,
        PlanarHom.InputLengthMachine.unary_eq_replicate]
  }

end PlanarCounting.Statement.ReverseUnary
