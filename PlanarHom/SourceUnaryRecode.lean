module

public import PlanarHom.LocalUnaryRecode

/-!
# Local unary count to the source unary word

The local count uses two-bit tokens, one for each unit and one terminator.
The source certificate generator reads one true bit per witness choice. This
finite-control TM2 reads the local tokens and writes exactly that source word.
-/

@[expose] public section

namespace PlanarHom.SourceUnaryRecode

open Turing Turing.TM2 PlanarHom.Complexity PlanarHom.MachineComposition

inductive Stack | input | output deriving DecidableEq
instance : Fintype Stack where
  elems := { .input, .output }
  complete x := by cases x <;> simp

inductive Label | scan | halt deriving DecidableEq
instance : Fintype Label where
  elems := { .scan, .halt }
  complete x := by cases x <;> simp

abbrev State := Unit × Option Bool
abbrev Statement := Stmt (fun _ : Stack => Bool) Label State

def store (input output : Bits) : Stack → Bits
  | .input => input
  | .output => output

def goto (label : Label) : Statement :=
  .load (fun _ => ((), none)) (.goto (fun _ => label))

def program : Label → Statement
  | .scan =>
      .pop .input (fun v _ => v) <|
        .pop .input (fun v bit => (v.1, bit)) <|
          .branch (fun v => v.2.getD false)
            (goto .halt)
            (.push .output (fun _ => true) (goto .scan))
  | .halt => .halt

def machine : FinTM2 where
  K := Stack
  Γ := fun _ => Bool
  k₀ := .input
  k₁ := .output
  Λ := Label
  main := .scan
  σ := State
  initialState := ((), none)
  Γk₀Fin := inferInstance
  m := program

def cfg (label : Label) (input output : Bits) : machine.Cfg :=
  ⟨some label, ((), none), store input output⟩

abbrev iter (n : ℕ) (c : machine.Cfg) : Option machine.Cfg :=
  (fun c : Option machine.Cfg => c.bind machine.step)^[n] (some c)

theorem iter_step {c d : machine.Cfg} (h : machine.step c = some d) :
    iter 1 c = some d := by
  change (some c).bind machine.step = some d
  simpa only [Option.bind_some] using h

theorem iter_trans {c d e : machine.Cfg} {n m : ℕ}
    (h : iter n c = some d) (h' : iter m d = some e) :
    iter (m + n) c = some e := by
  unfold iter at *
  rw [Function.iterate_add_apply, h]
  exact h'

private theorem scan_unit (input output : Bits) :
    machine.step (cfg .scan (true :: false :: input) output) =
      some (cfg .scan input (true :: output)) := by
  simp [machine, FinTM2.step, step, program, goto, stepAux, cfg, store]
  apply congrArg some
  apply MachineComposition.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

private theorem scan_end (output : Bits) :
    machine.step (cfg .scan [true, true] output) =
      some (cfg .halt [] output) := by
  simp [machine, FinTM2.step, step, program, goto, stepAux, cfg, store]
  apply congrArg some
  apply MachineComposition.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem scan_run (n : ℕ) (output : Bits) :
    iter (n + 1) (cfg .scan (LocalUnaryRecode.localWord n) output) =
      some (cfg .halt [] (List.replicate n true ++ output)) := by
  induction n generalizing output with
  | zero => simpa [LocalUnaryRecode.localWord] using
      iter_step (scan_end output)
  | succ n ih =>
      have hs := iter_step (scan_unit (LocalUnaryRecode.localWord n) output)
      have hr := iter_trans hs (ih (true :: output))
      have hrep : List.replicate n true ++ true :: output =
          List.replicate (n + 1) true ++ output := by
        rw [List.replicate_succ']
        simp [List.append_assoc]
      rw [hrep] at hr
      simpa [LocalUnaryRecode.localWord, Nat.add_comm,
        Nat.add_left_comm, Nat.add_assoc] using hr

private theorem halt_step (word : Bits) :
    machine.step (cfg .halt [] word) =
      some (haltList machine word) := by
  change some (stepAux (machine.m .halt) ((), none) (store [] word)) = _
  apply congrArg some
  apply MachineComposition.cfg_ext
  · rfl
  · rfl
  · funext k
    cases k <;> simp [machine, program, stepAux, store,
      haltList, Eq.mpr]

def runSteps (n : ℕ) : ℕ := n + 2

theorem run (n : ℕ) :
    iter (runSteps n)
      (initList machine (SymPlGH.unaryNatBitEncoding.encode n)) =
        some (haltList machine (BitEncoding.unaryNat.encode n)) := by
  have hi : initList machine (SymPlGH.unaryNatBitEncoding.encode n) =
      cfg .scan (LocalUnaryRecode.localWord n) [] := by
    rw [← LocalUnaryRecode.localWord_eq_encoding]
    apply MachineComposition.cfg_ext
    · rfl
    · rfl
    · funext k
      cases k <;> simp [machine, initList, cfg, store, Eq.mpr]
  rw [hi]
  have hs := scan_run n []
  simp only [List.append_nil] at hs
  have hh := iter_step (halt_step (List.replicate n true))
  have h := iter_trans hs hh
  simpa [runSteps, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
    BitEncoding.unaryNat, InputLengthMachine.unary_eq_replicate] using h

/-- The source's unary certificate length is printed in linear time from the
local token encoding, with every bit written by the TM2. -/
noncomputable def computer :
    TM2ComputableInPolyTime SymPlGH.unaryNatBitEncoding.encode
      BitEncoding.unaryNat.encode id where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + Polynomial.C 2
  outputsFun n := {
    steps := runSteps n
    evals_in_steps := by
      simp only [Equiv.refl, Option.map_some]
      change (flip bind machine.step)^[runSteps n]
        (some (initList machine ((SymPlGH.unaryNatBitEncoding.encode n).map id))) =
          some (haltList machine ((BitEncoding.unaryNat.encode n).map id))
      have hflip : (flip bind machine.step : Option machine.Cfg → Option machine.Cfg) =
          (fun c => c.bind machine.step) := by
        funext c
        rfl
      rw [hflip]
      simpa only [machine, FinTM2.step, List.map_id, iter] using run n
    steps_le_m := by
      have hlen := SymPlGH.unaryNatBitEncoding_size n
      change (SymPlGH.unaryNatBitEncoding.encode n).length =
        2 * (n + 1) at hlen
      simp [runSteps, Polynomial.eval_add, Polynomial.eval_X]
      omega }

theorem fp_recode :
    FP (BitEncoding.ofLocal SymPlGH.unaryNatBitEncoding)
      BitEncoding.unaryNat id :=
  ⟨computer⟩

end PlanarHom.SourceUnaryRecode
