module

public import PlanarHom.InputLengthMachine
public import PlanarHom.LocalProgramBridge
public import SymPlGH.Encoding.UnaryNatural
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Source unary vertex count to local unary dimension word

The source represents a vertex count by one bit per vertex. The local
complexity encoding represents it by one two-bit unit-list token per vertex
and a final token. The machine below reads each source marker and writes one
local marker, with no binary numerical conversion.
-/

@[expose] public section

namespace PlanarHom.LocalUnaryRecode

open Turing Turing.TM2 PlanarHom.Complexity PlanarHom.MachineComposition

inductive Stack | input | output deriving DecidableEq
instance : Fintype Stack where
  elems := { .input, .output }
  complete x := by cases x <;> simp

inductive Label | scan | reverse | halt deriving DecidableEq
instance : Fintype Label where
  elems := { .scan, .reverse, .halt }
  complete x := by cases x <;> simp

abbrev State := Unit × Option Bool
abbrev Statement := Stmt (fun _ : Stack => Bool) Label State

def store (input output : Bits) : Stack → Bits
  | .input => input
  | .output => output

def goto (l : Label) : Statement :=
  .load (fun _ => ((), none)) (.goto (fun _ => l))

def program : Label → Statement
  | .scan =>
      .pop .input (fun v b => (v.1, b)) <|
        .branch (fun v => v.2.isSome)
          (.push .output (fun _ => true) <|
            .push .output (fun _ => false) (goto .scan))
          (.push .output (fun _ => true) <|
            .push .output (fun _ => true) (goto .reverse))
  | .reverse => transferStmt .output .input id id .reverse .halt
  | .halt => .halt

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

def cfg (l : Label) (input output : Bits) : machine.Cfg :=
  ⟨some l, ((), none), store input output⟩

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

private theorem scan_bit (bit : Bool) (input out : Bits) :
    machine.step (cfg .scan (bit :: input) out) =
      some (cfg .scan input (false :: true :: out)) := by
  simp [machine, FinTM2.step, step, program, goto, stepAux, cfg, store]
  apply congrArg some
  apply MachineComposition.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

private theorem scan_end (out : Bits) :
    machine.step (cfg .scan [] out) =
      some (cfg .reverse [] (true :: true :: out)) := by
  simp [machine, FinTM2.step, step, program, goto, stepAux, cfg, store]
  apply congrArg some
  apply MachineComposition.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

def localWord : ℕ → Bits
  | 0 => [true, true]
  | n + 1 => [true, false] ++ localWord n

theorem scan_run (input out : Bits) :
    iter (input.length + 1) (cfg .scan input out) =
      some (cfg .reverse []
        (true :: true :: (List.replicate input.length [true, false]).flatten.reverse ++ out)) := by
  induction input generalizing out with
  | nil => simpa using iter_step (scan_end out)
  | cons bit input ih =>
      have hs := iter_step (scan_bit bit input out)
      have h := iter_trans hs (ih (false :: true :: out))
      simpa [List.replicate_succ, List.flatten_cons,
        List.reverse_append, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h

private theorem reverse_bit (bit : Bool) (input out : Bits) :
    machine.step (cfg .reverse input (bit :: out)) =
      some (cfg .reverse (bit :: input) out) := by
  simp [machine, FinTM2.step, step, program, transferStmt,
    stepAux, cfg, store]
  apply congrArg some
  apply MachineComposition.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

private theorem reverse_end (input : Bits) :
    machine.step (cfg .reverse input []) =
      some (cfg .halt input []) := by
  simp [machine, FinTM2.step, step, program, transferStmt,
    stepAux, cfg, store]
  apply congrArg some
  apply MachineComposition.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem reverse_run (out input : Bits) :
    iter (out.length + 1) (cfg .reverse input out) =
      some (cfg .halt (out.reverse ++ input) []) := by
  induction out generalizing input with
  | nil => simpa using iter_step (reverse_end input)
  | cons bit out ih =>
      have hs := iter_step (reverse_bit bit input out)
      have h := iter_trans hs (ih (bit :: input))
      simpa [List.reverse_cons, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h

private theorem halt_step (word : Bits) :
    machine.step (cfg .halt word []) = some (haltList machine word) := by
  change some (stepAux (machine.m .halt) ((), none) (store word [])) = _
  apply congrArg some
  apply MachineComposition.cfg_ext
  · rfl
  · rfl
  · funext k
    cases k <;> simp [machine, program, stepAux, store,
      haltList, Eq.mpr]

theorem localWord_eq_encoding (n : ℕ) :
    localWord n = SymPlGH.unaryNatBitEncoding.encode n := by
  induction n with
  | zero =>
      simp [localWord, SymPlGH.unaryNatBitEncoding,
        SymPlGH.listBitEncoding_encode_nil]
  | succ n ih =>
      rw [localWord, SymPlGH.unaryNatBitEncoding]
      simp only [List.replicate_succ,
        SymPlGH.listBitEncoding_encode_cons]
      simpa [SymPlGH.framedListElement,
        SymPlGH.unitBitEncoding,
        SymPlGH.unaryNatBitEncoding] using congrArg
          (fun word : Bits => [true, false] ++ word) ih

theorem localWord_eq_flatten (n : ℕ) :
    localWord n = (List.replicate n [true, false]).flatten ++ [true, true] := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [localWord, List.replicate_succ, ih]

def runSteps (n : ℕ) : ℕ := 3 * n + 5

theorem run (n : ℕ) :
    iter (runSteps n) (initList machine (BitEncoding.unaryNat.encode n)) =
      some (haltList machine (SymPlGH.unaryNatBitEncoding.encode n)) := by
  let source := BitEncoding.unaryNat.encode n
  have hi : initList machine source = cfg .scan source [] := by
    apply MachineComposition.cfg_ext
    · rfl
    · rfl
    · funext k
      cases k <;> simp [machine, initList, cfg, store, Eq.mpr]
  rw [hi]
  have h₁ := scan_run source []
  simp only [List.append_nil] at h₁
  let body := (List.replicate source.length [true, false]).flatten
  have h₂ := reverse_run (true :: true :: body.reverse) []
  simp only [List.append_nil] at h₂
  have h₃ := iter_step (halt_step (true :: true :: body.reverse).reverse)
  have h := iter_trans (iter_trans h₁ h₂) h₃
  convert h using 1
  · simp [runSteps, source, body, BitEncoding.unaryNat_length,
      List.length_flatten]
    congr 1
    omega
  · congr 1
    rw [← localWord_eq_encoding, localWord_eq_flatten]
    simp [source, body, List.reverse_cons, BitEncoding.unaryNat_length]

/-- Standard TM2 conversion with three transitions per physical source
vertex marker, up to a fixed terminal cost. -/
noncomputable def computer :
    TM2ComputableInPolyTime BitEncoding.unaryNat.encode
      SymPlGH.unaryNatBitEncoding.encode id where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 3 * Polynomial.X + Polynomial.C 5
  outputsFun n := {
    steps := runSteps n
    evals_in_steps := by
      simp only [Equiv.refl, Option.map_some]
      change (flip bind machine.step)^[runSteps n]
        (some (initList machine ((BitEncoding.unaryNat.encode n).map id))) =
          some (haltList machine ((SymPlGH.unaryNatBitEncoding.encode n).map id))
      have hflip : (flip bind machine.step : Option machine.Cfg → Option machine.Cfg) =
          (fun c => c.bind machine.step) := by
        funext c
        rfl
      rw [hflip]
      simpa only [machine, FinTM2.step, List.map_id, iter] using run n
    steps_le_m := by
      simp [runSteps, BitEncoding.unaryNat_length,
        Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X] }

theorem fp_recode :
    FP BitEncoding.unaryNat
      (BitEncoding.ofLocal SymPlGH.unaryNatBitEncoding) id :=
  ⟨computer⟩

end PlanarHom.LocalUnaryRecode
