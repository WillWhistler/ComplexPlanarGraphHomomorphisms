module

public import PlanarHom.StackTransfer
public import PlanarHom.ListCodecMachines
public import SymPlGH.Encoding.List
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Streaming conversion of source list frames to local list tokens

The source graph code stores a binary length header and separately escaped
elements. The local list format stores payload tokens, separators and a final
token. This machine consumes the source header and streams each element's
payload into the local format. It never decodes an element or charges it as
an atomic operation.
-/

@[expose] public section

namespace PlanarHom.LocalListRecode

open Turing Turing.TM2 PlanarHom.Complexity PlanarHom.MachineComposition

inductive Stack | input | output deriving DecidableEq
instance : Fintype Stack where
  elems := { .input, .output }
  complete x := by cases x <;> simp

inductive Label | header | body | finish | reverse | halt deriving DecidableEq
instance : Fintype Label where
  elems := { .header, .body, .finish, .reverse, .halt }
  complete x := by cases x <;> simp

abbrev State := Unit × Option Bool
abbrev Statement := Stmt (fun _ : Stack => Bool) Label State

def store (input output : Bits) : Stack → Bits
  | .input => input
  | .output => output

def goto (l : Label) : Statement :=
  .load (fun _ => ((), none)) (.goto (fun _ => l))

def program : Label → Statement
  | .header =>
      .pop .input (fun v b => (v.1, b)) <|
        .branch (fun v => v.2.getD false)
          (.pop .input (fun v b => (v.1, b)) (goto .header))
          (goto .body)
  | .body =>
      .pop .input (fun v b => (v.1, b)) <|
        .branch (fun v => v.2.isSome)
          (.branch (fun v => v.2.getD false)
            (.pop .input (fun v b => (v.1, b)) <|
              .push .output (fun _ => false) <|
                .push .output (fun v => v.2.getD false) (goto .body))
            (.push .output (fun _ => true) <|
              .push .output (fun _ => false) (goto .body)))
          (goto .finish)
  | .finish =>
      .push .output (fun _ => true) <|
        .push .output (fun _ => true) (goto .reverse)
  | .reverse =>
      transferStmt .output .input id id .reverse .halt
  | .halt => .halt

def machine : FinTM2 where
  K := Stack
  Γ := fun _ => Bool
  k₀ := .input
  k₁ := .input
  Λ := Label
  main := .header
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

private theorem header_bit (b : Bool) (xs out : Bits) :
    machine.step (cfg .header (true :: b :: xs) out) =
      some (cfg .header xs out) := by
  simp [machine, FinTM2.step, step, program, goto, stepAux, cfg, store]
  apply congrArg some
  apply MachineComposition.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

private theorem header_end (xs out : Bits) :
    machine.step (cfg .header (false :: xs) out) =
      some (cfg .body xs out) := by
  simp [machine, FinTM2.step, step, program, goto, stepAux, cfg, store]
  apply congrArg some
  apply MachineComposition.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem header_run (word xs out : Bits) :
    iter (word.length + 1) (cfg .header (BitEncoding.frame word ++ xs) out) =
      some (cfg .body xs out) := by
  induction word with
  | nil => simpa [BitEncoding.frame] using
      iter_step (header_end xs out)
  | cons b word ih =>
      have hs := iter_step (header_bit b (BitEncoding.frame word ++ xs) out)
      have h := iter_trans hs ih
      simpa [BitEncoding.frame, Nat.add_comm, Nat.add_left_comm,
        Nat.add_assoc] using h

private theorem body_bit (b : Bool) (xs out : Bits) :
    machine.step (cfg .body (true :: b :: xs) out) =
      some (cfg .body xs (b :: false :: out)) := by
  simp [machine, FinTM2.step, step, program, goto, stepAux, cfg, store]
  apply congrArg some
  apply MachineComposition.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

private theorem body_separator (xs out : Bits) :
    machine.step (cfg .body (false :: xs) out) =
      some (cfg .body xs (false :: true :: out)) := by
  simp [machine, FinTM2.step, step, program, goto, stepAux, cfg, store]
  apply congrArg some
  apply MachineComposition.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

private theorem body_end (out : Bits) :
    machine.step (cfg .body [] out) = some (cfg .finish [] out) := by
  simp [machine, FinTM2.step, step, program, goto, stepAux, cfg, store]
  apply congrArg some
  apply MachineComposition.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem frame_run (word xs out : Bits) :
    iter (word.length + 1) (cfg .body (BitEncoding.frame word ++ xs) out) =
      some (cfg .body xs
        ((SymPlGH.framedListPayload word ++ [true, false]).reverse ++ out)) := by
  induction word generalizing out with
  | nil =>
      simpa [BitEncoding.frame, SymPlGH.framedListPayload] using
        iter_step (body_separator xs out)
  | cons b word ih =>
      have hs := iter_step (body_bit b (BitEncoding.frame word ++ xs) out)
      have h := iter_trans hs (ih (b :: false :: out))
      simpa [BitEncoding.frame, SymPlGH.framedListPayload,
        List.reverse_append, List.append_assoc, Nat.add_comm,
        Nat.add_left_comm, Nat.add_assoc] using h

def localBody : List Bits → Bits
  | [] => []
  | word :: words =>
      (SymPlGH.framedListPayload word ++ [true, false]) ++ localBody words

def bodyCost (words : List Bits) : ℕ :=
  (words.map (fun word => word.length + 1)).sum + 1

theorem body_run (words : List Bits) (out : Bits) :
    iter (bodyCost words) (cfg .body (BitEncoding.frames words) out) =
      some (cfg .finish [] ((localBody words).reverse ++ out)) := by
  induction words generalizing out with
  | nil =>
      simpa [bodyCost, localBody, BitEncoding.frames] using
        iter_step (body_end out)
  | cons word words ih =>
      have hs := frame_run word (BitEncoding.frames words) out
      have h := iter_trans hs
        (ih ((SymPlGH.framedListPayload word ++ [true, false]).reverse ++ out))
      simpa [bodyCost, localBody, BitEncoding.frames, List.reverse_append,
        List.append_assoc, Nat.add_comm, Nat.add_left_comm,
        Nat.add_assoc] using h

private theorem finish_step (out : Bits) :
    machine.step (cfg .finish [] out) =
      some (cfg .reverse [] (true :: true :: out)) := by
  simp [machine, FinTM2.step, step, program, goto, stepAux, cfg, store]
  apply congrArg some
  apply MachineComposition.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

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
    machine.step (cfg .halt word []) =
      some (haltList machine word) := by
  change some (stepAux (machine.m .halt) ((), none) (store word [])) = _
  apply congrArg some
  apply MachineComposition.cfg_ext
  · rfl
  · rfl
  · funext k
    cases k <;> simp [machine, program, stepAux, store,
      haltList, Eq.mpr]

/-- The output word has exactly the local list-token syntax. -/
def localListEncoding {α : Type} (e : BitEncoding α) : BitEncoding (List α) where
  encode xs := (SymPlGH.listBitEncoding e.toFinEncoding).encode xs
  decode := (SymPlGH.listBitEncoding e.toFinEncoding).decode
  decode_encode := (SymPlGH.listBitEncoding e.toFinEncoding).decode_encode

theorem localBody_map {α : Type} (e : BitEncoding α) (xs : List α) :
    localBody (xs.map e.encode) =
      SymPlGH.framedListBody e.toFinEncoding xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp [localBody, SymPlGH.framedListBody,
        SymPlGH.framedListElement, BitEncoding.toFinEncoding, ih]

theorem localListEncoding_word {α : Type} (e : BitEncoding α)
    (xs : List α) :
    (localListEncoding e).encode xs =
      localBody (xs.map e.encode) ++ [true, true] := by
  rw [localBody_map]
  exact SymPlGH.listBitEncoding_encode_eq_body e.toFinEncoding xs

def runSteps {α : Type} (e : BitEncoding α) (xs : List α) : ℕ :=
  (BitEncoding.nat.encode xs.length).length + 1 +
    bodyCost (xs.map e.encode) + 1 +
      (localBody (xs.map e.encode)).length + 3 + 1

theorem run {α : Type} (e : BitEncoding α) (xs : List α) :
    iter (runSteps e xs) (initList machine (e.list.encode xs)) =
      some (haltList machine ((localListEncoding e).encode xs)) := by
  let words := xs.map e.encode
  let body := localBody words
  let header := BitEncoding.nat.encode xs.length
  have hi : initList machine (e.list.encode xs) =
      cfg .header (BitEncoding.frame header ++ BitEncoding.frames words) [] := by
    apply MachineComposition.cfg_ext
    · rfl
    · rfl
    · funext k
      cases k <;> simp [machine, initList, cfg, store,
        BitEncoding.list, header, words, Eq.mpr]
  rw [hi]
  have h₁ := header_run header (BitEncoding.frames words) []
  have h₂ := body_run words []
  simp only [List.append_nil] at h₂
  have h₃ := iter_step (finish_step body.reverse)
  have h₄ := reverse_run (true :: true :: body.reverse) []
  simp only [List.append_nil] at h₄
  have h₅ := iter_step (halt_step (true :: true :: body.reverse).reverse)
  have h := iter_trans (iter_trans (iter_trans (iter_trans h₁ h₂) h₃) h₄) h₅
  convert h using 1
  · simp [runSteps, body, words, header, bodyCost, List.length_reverse]
    congr 1
    omega
  · simp [localListEncoding_word, body, words, List.reverse_cons]

theorem runSteps_linear {α : Type} (e : BitEncoding α) (xs : List α) :
    runSteps e xs ≤ 4 * (e.list.encode xs).length + 10 := by
  have hbody : (localBody (xs.map e.encode)).length =
      2 * ((xs.map fun x => (e.encode x).length).sum) + 2 * xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        simp [localBody, SymPlGH.framedListPayload_length,
          ih, List.length_append]
        omega
  have hcost : bodyCost (xs.map e.encode) =
      ((xs.map fun x => (e.encode x).length).sum) + xs.length + 1 := by
    have aux (words : List Bits) :
        bodyCost words = (words.map List.length).sum + words.length + 1 := by
      induction words with
      | nil => rfl
      | cons word words ih =>
          simp only [bodyCost, List.map_cons, List.sum_cons,
            List.length_cons] at ih ⊢
          omega
    simpa only [List.map_map, Function.comp_def, List.length_map] using
      aux (xs.map e.encode)
  simp only [runSteps]
  rw [hbody, hcost]
  simp only [BitEncoding.list, List.length_append,
    BitEncoding.frame_length, BitEncoding.frames_length, List.length_map,
    List.map_map, Function.comp_def]
  omega

/-- Exact polynomial-time conversion between the two public list formats.
The element codewords themselves are copied without decoding or rewriting. -/
noncomputable def computer {α : Type} (e : BitEncoding α) :
    TM2ComputableInPolyTime e.list.encode (localListEncoding e).encode id where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 4 * Polynomial.X + Polynomial.C 10
  outputsFun xs := {
    steps := runSteps e xs
    evals_in_steps := by
      simp only [Equiv.refl, Option.map_some]
      change (flip bind machine.step)^[runSteps e xs]
        (some (initList machine ((e.list.encode xs).map id))) =
          some (haltList machine (((localListEncoding e).encode xs).map id))
      have hflip : (flip bind machine.step : Option machine.Cfg → Option machine.Cfg) =
          (fun c => c.bind machine.step) := by
        funext c
        rfl
      rw [hflip]
      simpa only [machine, FinTM2.step, List.map_id, iter] using run e xs
    steps_le_m := by
      simpa [Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X] using runSteps_linear e xs }

theorem fp_recode {α : Type} (e : BitEncoding α) :
    FP e.list (localListEncoding e) id := ⟨computer e⟩

/-- The same concrete machine at the local structured-program interface. -/
noncomputable def localProgram {α : Type} (e : BitEncoding α) :
    SymPlGH.Complexity.Structured.Program (List α) (List α)
      e.list.toFinEncoding
      (SymPlGH.listBitEncoding e.toFinEncoding) :=
  SymPlGH.Complexity.Structured.Program.ofPolytime
    e.list.toFinEncoding
    (SymPlGH.listBitEncoding e.toFinEncoding) id ⟨computer e⟩

@[simp] theorem localProgram_run {α : Type} (e : BitEncoding α)
    (xs : List α) : (localProgram e).run xs = xs := rfl

end PlanarHom.LocalListRecode
