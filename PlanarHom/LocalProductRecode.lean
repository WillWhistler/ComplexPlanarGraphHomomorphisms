module

public import PlanarHom.LocalListRecode
public import SymPlGH.Encoding.Product

/-!
# Streaming source product frames into local product frames

The source product escapes its first field with `true` payload markers and a
`false` terminator. The local product uses the opposite markers. This
standard TM2 changes those markers, copies both payloads, and leaves the
semantic pair untouched.
-/

@[expose] public section

namespace PlanarHom.LocalProductRecode

open Turing Turing.TM2 PlanarHom.Complexity PlanarHom.MachineComposition

inductive Stack | input | output deriving DecidableEq
instance : Fintype Stack where
  elems := { .input, .output }
  complete x := by cases x <;> simp

inductive Label | first | second | reverse | halt deriving DecidableEq
instance : Fintype Label where
  elems := { .first, .second, .reverse, .halt }
  complete x := by cases x <;> simp

abbrev State := Unit × Option Bool
abbrev Statement := Stmt (fun _ : Stack => Bool) Label State

def store (input output : Bits) : Stack → Bits
  | .input => input
  | .output => output

def goto (l : Label) : Statement :=
  .load (fun _ => ((), none)) (.goto (fun _ => l))

def program : Label → Statement
  | .first =>
      .pop .input (fun v b => (v.1, b)) <|
        .branch (fun v => v.2.getD false)
          (.pop .input (fun v b => (v.1, b)) <|
            .push .output (fun _ => false) <|
              .push .output (fun v => v.2.getD false) (goto .first))
          (.push .output (fun _ => true) (goto .second))
  | .second =>
      .pop .input (fun v b => (v.1, b)) <|
        .branch (fun v => v.2.isSome)
          (.push .output (fun v => v.2.getD false) (goto .second))
          (goto .reverse)
  | .reverse => transferStmt .output .input id id .reverse .halt
  | .halt => .halt

def machine : FinTM2 where
  K := Stack
  Γ := fun _ => Bool
  k₀ := .input
  k₁ := .input
  Λ := Label
  main := .first
  σ := State
  initialState := ((), none)
  Γk₀Fin := inferInstance
  m := program

def cfg (l : Label) (input output : Bits) : machine.Cfg :=
  ⟨some l, ((), none), store input output⟩

abbrev iter (n : ℕ) (c : machine.Cfg) : Option machine.Cfg :=
  (fun x : Option machine.Cfg => x.bind machine.step)^[n] (some c)

private theorem iter_step {c d : machine.Cfg} (h : machine.step c = some d) :
    iter 1 c = some d := by
  change (some c).bind machine.step = some d
  simpa only [Option.bind_some] using h

private theorem iter_trans {c d e : machine.Cfg} {n m : ℕ}
    (h : iter n c = some d) (h' : iter m d = some e) :
    iter (m + n) c = some e := by
  unfold iter at *
  rw [Function.iterate_add_apply, h]
  exact h'

private theorem first_bit (b : Bool) (remaining out : Bits) :
    machine.step (cfg .first (true :: b :: remaining) out) =
      some (cfg .first remaining (b :: false :: out)) := by
  simp [machine, FinTM2.step, step, program, goto, stepAux, cfg, store]
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

private theorem first_end (remaining out : Bits) :
    machine.step (cfg .first (false :: remaining) out) =
      some (cfg .second remaining (true :: out)) := by
  simp [machine, FinTM2.step, step, program, goto, stepAux, cfg, store]
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem first_run (word suffix out : Bits) :
    iter (word.length + 1)
      (cfg .first (BitEncoding.frame word ++ suffix) out) =
      some (cfg .second suffix
        ((SymPlGH.productFirstFrame word).reverse ++ out)) := by
  induction word generalizing out with
  | nil =>
      simpa [BitEncoding.frame, SymPlGH.productFirstFrame] using
        iter_step (first_end suffix out)
  | cons b word ih =>
      have hs := iter_step (first_bit b (BitEncoding.frame word ++ suffix) out)
      have h := iter_trans hs (ih (b :: false :: out))
      simpa [BitEncoding.frame, SymPlGH.productFirstFrame,
        List.reverse_append, List.append_assoc, Nat.add_comm,
        Nat.add_left_comm, Nat.add_assoc] using h

private theorem second_bit (b : Bool) (remaining out : Bits) :
    machine.step (cfg .second (b :: remaining) out) =
      some (cfg .second remaining (b :: out)) := by
  simp [machine, FinTM2.step, step, program, goto, stepAux, cfg, store]
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

private theorem second_end (out : Bits) :
    machine.step (cfg .second [] out) =
      some (cfg .reverse [] out) := by
  simp [machine, FinTM2.step, step, program, goto, stepAux, cfg, store]
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem second_run (suffix out : Bits) :
    iter (suffix.length + 1) (cfg .second suffix out) =
      some (cfg .reverse [] (suffix.reverse ++ out)) := by
  induction suffix generalizing out with
  | nil => simpa using iter_step (second_end out)
  | cons b suffix ih =>
      have hs := iter_step (second_bit b suffix out)
      have h := iter_trans hs (ih (b :: out))
      simpa [List.reverse_cons, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h

private theorem reverse_bit (b : Bool) (input out : Bits) :
    machine.step (cfg .reverse input (b :: out)) =
      some (cfg .reverse (b :: input) out) := by
  simp [machine, FinTM2.step, step, program, transferStmt,
    stepAux, cfg, store]
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

private theorem reverse_end (input : Bits) :
    machine.step (cfg .reverse input []) =
      some (cfg .halt input []) := by
  simp [machine, FinTM2.step, step, program, transferStmt,
    stepAux, cfg, store]
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem reverse_run (out input : Bits) :
    iter (out.length + 1) (cfg .reverse input out) =
      some (cfg .halt (out.reverse ++ input) []) := by
  induction out generalizing input with
  | nil => simpa using iter_step (reverse_end input)
  | cons b out ih =>
      have hs := iter_step (reverse_bit b input out)
      have h := iter_trans hs (ih (b :: input))
      simpa [List.reverse_cons, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h

private theorem halt_step (word : Bits) :
    machine.step (cfg .halt word []) = some (haltList machine word) := by
  change some (stepAux (machine.m .halt) ((), none) (store word [])) = _
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · funext k
    cases k <;> simp [machine, program, stepAux, store,
      haltList, Eq.mpr]

/-- The local product encoding retains both original element codewords. -/
def localProductEncoding {α β : Type} (ea : BitEncoding α)
    (eb : BitEncoding β) : BitEncoding (α × β) where
  encode pair := (SymPlGH.prodBitEncoding ea.toFinEncoding
    eb.toFinEncoding).encode pair
  decode := (SymPlGH.prodBitEncoding ea.toFinEncoding
    eb.toFinEncoding).decode
  decode_encode := (SymPlGH.prodBitEncoding ea.toFinEncoding
    eb.toFinEncoding).decode_encode

def runSteps (first second : Bits) : ℕ :=
  first.length + 1 + second.length + 1 +
    (SymPlGH.productFirstFrame first ++ second).length + 1 + 1

theorem run (first second : Bits) :
    iter (runSteps first second)
      (initList machine (BitEncoding.frame first ++ second)) =
        some (haltList machine
          (SymPlGH.productFirstFrame first ++ second)) := by
  have hi : initList machine (BitEncoding.frame first ++ second) =
      cfg .first (BitEncoding.frame first ++ second) [] := by
    apply cfg_ext
    · rfl
    · rfl
    · funext k
      cases k <;> simp [machine, initList, cfg, store, Eq.mpr]
  rw [hi]
  have h₁ := first_run first second []
  simp only [List.append_nil] at h₁
  have h₂ := second_run second
    (SymPlGH.productFirstFrame first).reverse
  have h₃ := reverse_run
    (second.reverse ++ (SymPlGH.productFirstFrame first).reverse) []
  simp only [List.append_nil] at h₃
  have h₄ := iter_step (halt_step
    (second.reverse ++ (SymPlGH.productFirstFrame first).reverse).reverse)
  have h := iter_trans (iter_trans (iter_trans h₁ h₂) h₃) h₄
  convert h using 1
  · simp [runSteps, List.length_reverse]
    congr 1
    omega
  · simp [List.reverse_append]

theorem runSteps_linear (first second : Bits) :
    runSteps first second ≤
      3 * (BitEncoding.frame first ++ second).length + 4 := by
  simp [runSteps, BitEncoding.frame_length,
    SymPlGH.productFirstFrame_length]
  omega

/-- Exact linear-time conversion from a source product code to the local
product code. Both component payloads are copied without decoding. -/
noncomputable def computer {α β : Type} (ea : BitEncoding α)
    (eb : BitEncoding β) :
    TM2ComputableInPolyTime (ea.prod eb).encode
      (localProductEncoding ea eb).encode id where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 3 * Polynomial.X + Polynomial.C 4
  outputsFun pair := {
    steps := runSteps (ea.encode pair.1) (eb.encode pair.2)
    evals_in_steps := by
      simp only [Equiv.refl, Option.map_some]
      change (flip bind machine.step)^[runSteps (ea.encode pair.1) (eb.encode pair.2)]
        (some (initList machine (((ea.prod eb).encode pair).map id))) =
          some (haltList machine
            (((localProductEncoding ea eb).encode pair).map id))
      have hflip : (flip bind machine.step : Option machine.Cfg → Option machine.Cfg) =
          (fun c => c.bind machine.step) := by
        funext c
        rfl
      rw [hflip]
      simp only [machine, List.map_id]
      change iter (runSteps (ea.encode pair.1) (eb.encode pair.2))
        (initList machine
          (BitEncoding.frame (ea.encode pair.1) ++ eb.encode pair.2)) =
          some (haltList machine
            (SymPlGH.productFirstFrame (ea.encode pair.1) ++ eb.encode pair.2))
      exact run (ea.encode pair.1) (eb.encode pair.2)
    steps_le_m := by
      simpa [BitEncoding.prod, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        using runSteps_linear (ea.encode pair.1) (eb.encode pair.2) }

theorem fp_recode {α β : Type} (ea : BitEncoding α)
    (eb : BitEncoding β) :
    FP (ea.prod eb) (localProductEncoding ea eb) id := ⟨computer ea eb⟩

end PlanarHom.LocalProductRecode
