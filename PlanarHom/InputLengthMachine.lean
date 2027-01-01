/-
Copied from `planar-homomorphisms-lean/PlanarHom/InputLengthMachine.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
The stack extensionality import and raw-encoding API are adapted to this repository.
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.StackTransfer
public import PlanarHom.Complexity
public import Mathlib.Tactic.DeriveFintype

/-! Actual unary measurement of an input codeword, with one transition per bit. -/

@[expose] public section

namespace PlanarHom.InputLengthMachine
open Turing Turing.TM2 PlanarHom.Complexity PlanarHom.MachineComposition

inductive Stack | input | output deriving DecidableEq
instance : Fintype Stack where
  elems := { .input, .output }
  complete x := by cases x <;> simp

inductive Label | scan | halt deriving DecidableEq
instance : Fintype Label where
  elems := { .scan, .halt }
  complete x := by cases x <;> simp

def machine : FinTM2 where
  K:=Stack
  Γ:=fun _=>Bool
  k₀:=.input
  k₁:=.output
  Λ:=Label
  main:=.scan
  σ:=Unit × Option Bool
  initialState:=((),none)
  Γk₀Fin:=inferInstance
  m | .scan => transferStmt .input .output id (fun _=>true) .scan .halt
    | .halt => .halt

def store (xs ys : Bits) : Stack→Bits | .input=>xs | .output=>ys

@[simp] theorem unary_eq_replicate (n : ℕ) :
    Computability.unaryEncodeNat n=List.replicate n true := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [Computability.unaryEncodeNat,List.replicate_succ] using congrArg (List.cons true) ih

theorem mapped_reverse (xs : Bits) :
    (xs.map (fun _=>true)).reverse=Computability.unaryEncodeNat xs.length := by
  simp [unary_eq_replicate]

theorem run (xs : Bits) :
    (fun c : Option machine.Cfg=>c.bind machine.step)^[xs.length+2]
      (some (initList machine xs))=
        some (haltList machine (Computability.unaryEncodeNat xs.length)) := by
  have h:=transfer_run machine.m Stack.input Stack.output (by intro h; cases h)
    id (fun _=>true) Label.scan Label.halt rfl () none (store xs [])
  have hi : initList machine xs=⟨some .scan,((),none),store xs []⟩ := by
    apply MachineComposition.cfg_ext <;> try rfl
    funext k; cases k <;> rfl
  have hs : transferStore Stack.input Stack.output (fun _ : Bool=>true) (store xs [])=
      store [] (Computability.unaryEncodeNat xs.length) := by
    funext k; cases k <;> simp [transferStore,store]
  rw [hi]
  rw [show xs.length+2=1+(xs.length+1) by omega]
  rw [Function.iterate_add_apply]
  have hr : (fun c : Option machine.Cfg=>c.bind machine.step)^[xs.length+1]
      (some ⟨some .scan,((),none),store xs []⟩)=
        some ⟨some .halt,((),none),store [] (Computability.unaryEncodeNat xs.length)⟩ := by
    change (fun c : Option machine.Cfg => c.bind machine.step)^[xs.length + 1]
      (some ⟨some .scan, ((), none), store xs []⟩) = _ at h
    rw [h]
    congr 1
    apply MachineComposition.cfg_ext
    · rfl
    · rfl
    · exact hs
  rw [hr]
  change some (stepAux (machine.m .halt) ((),none) (store [] (Computability.unaryEncodeNat xs.length))) = _
  congr 1
  apply MachineComposition.cfg_ext
  · rfl
  · rfl
  · funext k
    cases k with
    | input => simp [machine, store, stepAux, haltList]
    | output =>
      simp [machine, store, stepAux, haltList]
      simp [Eq.mpr]

/-- This outputs unary input length for any typed code, not a binary-to-unary
conversion without a size bound. -/
noncomputable def computer {α : Type} (ea : BitEncoding α) :
    TM2ComputableInPolyTime ea.encode BitEncoding.unaryNat.encode
      (fun a=>(ea.encode a).length) where
  tm:=machine
  inputAlphabet:=Equiv.refl Bool
  outputAlphabet:=Equiv.refl Bool
  time:=Polynomial.X+Polynomial.C 2
  outputsFun a:={
    steps:=(ea.encode a).length+2
    evals_in_steps:=by
      simp only [Equiv.refl, Option.map_some, BitEncoding.unaryNat]
      simp only [machine, List.map_id]
      change (flip bind machine.step)^[(ea.encode a).length + 2]
        (some (initList machine (ea.encode a))) =
          some (haltList machine (Computability.unaryEncodeNat (ea.encode a).length))
      have hflip : (flip bind machine.step : Option machine.Cfg → Option machine.Cfg) =
          (fun c => c.bind machine.step) := by
        funext c
        rfl
      rw [hflip]
      exact run (ea.encode a)
    steps_le_m:=by simp [BitEncoding.encode] }

end PlanarHom.InputLengthMachine
