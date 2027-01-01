/-
Adapted from `planar-homomorphisms-lean/PlanarHom/BoundedUnaryMachineCore.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ConstantMachines
public import PlanarHom.BinarySubtractionMachine
public import PlanarHom.BinaryGcdBits
public import PlanarHom.OracleReductionComposition

/-! A size-honest binary-to-unary converter, bounded by an explicitly unary cap. -/

@[expose] public section

namespace PlanarHom.BoundedUnaryMachines
open Turing Turing.TM2 PlanarHom.Complexity PlanarHom.MachineComposition
open PlanarHom.BinaryArithmetic

/-- This oracle uses padded-bit arithmetic on arbitrary words; its typed
canonical-input behavior is proved separately below. -/
def predecessorBits (xs : Bits) : Bits := subBits xs [true]

@[simp] theorem predecessor_encode (n : ℕ) :
    predecessorBits (BitEncoding.nat.encode n)=BitEncoding.nat.encode (n-1) := by
  simpa [predecessorBits,BitEncoding.nat,Computability.encodeNat,Computability.encodeNum,Computability.encodePosNum] using subBits_encodeNat n 1

noncomputable def subtractionRawComputer :
    TM2ComputableInPolyTime (BitEncoding.bits.prod BitEncoding.bits).toFinEncoding.encode
      BitEncoding.bits.toFinEncoding.encode (fun p=>subBits p.1 p.2) where
  tm:=subtractionMachine false
  inputAlphabet:=Equiv.refl Bool
  outputAlphabet:=Equiv.refl Bool
  time:=Polynomial.C 2*Polynomial.X+Polynomial.C 2
  outputsFun p:=by
    have h:=subtraction_outputs false p.1 p.2
    have ht : 4*p.1.length+2*p.2.length+4=2*(2*p.1.length+p.2.length+1)+2 := by omega
    rw [ht] at h
    have hi : List.map (Equiv.refl Bool).invFun
        ((BitEncoding.bits.prod BitEncoding.bits).toFinEncoding.encode p) =
        BitEncoding.frame p.1 ++ p.2 := by
      simp [BitEncoding.toFinEncoding, BitEncoding.prod, BitEncoding.bits]
    have ho : List.map (Equiv.refl Bool).invFun
        (BitEncoding.bits.toFinEncoding.encode (subBits p.1 p.2)) =
        subBits p.1 p.2 := by
      simp [BitEncoding.toFinEncoding, BitEncoding.bits]
    change TM2OutputsInTime (subtractionMachine false)
      (List.map (Equiv.refl Bool).invFun
        ((BitEncoding.bits.prod BitEncoding.bits).toFinEncoding.encode p))
      (some (List.map (Equiv.refl Bool).invFun
        (BitEncoding.bits.toFinEncoding.encode (subBits p.1 p.2))))
      ((Polynomial.C 2*Polynomial.X+Polynomial.C 2).eval
        ((BitEncoding.bits.prod BitEncoding.bits).toFinEncoding.encode p).length)
    change TM2OutputsInTime (subtractionMachine false)
      (BitEncoding.frame p.1 ++ p.2) (some (subBits p.1 p.2))
      (2 * (2 * p.1.length + p.2.length + 1) + 2) at h
    have htime :
        ((Polynomial.C 2 * Polynomial.X + Polynomial.C 2).eval
          ((BitEncoding.bits.prod BitEncoding.bits).toFinEncoding.encode p).length) =
        2 * (2 * p.1.length + p.2.length + 1) + 2 := by
      simp [BitEncoding.toFinEncoding, BitEncoding.prod,
        BitEncoding.bits, BitEncoding.frame_length,
        Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X]
      omega
    have transport :
        ∀ {input₁ input₂ output₁ output₂ : Bits} {time₁ time₂ : ℕ},
          input₁ = input₂ → output₁ = output₂ → time₁ = time₂ →
          TM2OutputsInTime (subtractionMachine false) input₂ (some output₂) time₂ →
          TM2OutputsInTime (subtractionMachine false) input₁ (some output₁) time₁ := by
      intro input₁ input₂ output₁ output₂ time₁ time₂ hinput houtput htime' hr
      cases hinput
      cases houtput
      cases htime'
      exact hr
    exact transport hi ho htime h

/-- Actual ordinary machine for every oracle query, including noncanonical words. -/
noncomputable def predecessorComputer :
    TM2ComputableInPolyTime BitEncoding.bits.toFinEncoding.encode BitEncoding.bits.toFinEncoding.encode predecessorBits := by
  let prepare : TM2ComputableInPolyTime BitEncoding.bits.encode
      (BitEncoding.bits.prod BitEncoding.bits).encode
      (fun xs : Bits => (xs, [true])) :=
    PlanarHom.MachinePairing.pairComputers
      (idComputableInPolyTime BitEncoding.bits.toFinEncoding.encode)
      (PlanarHom.ConstantMachines.computer BitEncoding.bits BitEncoding.bits [true])
  have compiled := composeComputers
    (ea := BitEncoding.bits.toFinEncoding)
    (eb := (BitEncoding.bits.prod BitEncoding.bits).toFinEncoding)
    (ec := BitEncoding.bits.toFinEncoding)
    prepare subtractionRawComputer
  change TM2ComputableInPolyTime BitEncoding.bits.toFinEncoding.encode
    BitEncoding.bits.toFinEncoding.encode (fun xs => subBits xs [true])
  exact compiled

inductive Stack | input | bound | output deriving DecidableEq
instance : Fintype Stack where
  elems := { .input, .bound, .output }
  complete x := by cases x <;> simp
inductive Label | parse | check | query | emit | clearInput | clearBound | halt
  deriving DecidableEq
instance : Fintype Label where
  elems := { .parse, .check, .query, .emit, .clearInput, .clearBound, .halt }
  complete x := by cases x <;> simp
structure Data where
  input : Bits:=[]
  bound : Bits:=[]
  output : Bits:=[]
def Data.get (d : Data) : Stack→Bits
  | .input=>d.input | .bound=>d.bound | .output=>d.output
def Data.set (d : Data) (k : Stack) (xs : Bits) : Data := match k with
  | .input=>{d with input:=xs} | .bound=>{d with bound:=xs} | .output=>{d with output:=xs}
@[simp] theorem update_get (d : Data) (k : Stack) (xs : Bits) :
    Function.update d.get k xs=(d.set k xs).get := by
  funext j; cases j <;> cases k <;> simp [Data.get,Data.set]

abbrev State:=Unit × Option Bool
abbrev Statement:=Stmt (fun _ : Stack=>Bool) Label State
def resetGoto (l : Label) : Statement:=.load (fun _=>((),none)) (.goto (fun _=>l))
def program : Label→Statement
  | .parse=>.pop .input (fun v a=>(v.1,a))
      (.branch (fun v=>v.2.getD false)
        (.pop .input (fun v a=>(v.1,a)) (.push .bound (fun _=>true) (resetGoto .parse)))
        (resetGoto .check))
  | .check=>.peek .input (fun v a=>(v.1,a))
      (.branch (fun v=>v.2.isSome)
        (.pop .bound (fun v a=>(v.1,a))
          (.branch (fun v=>v.2.isSome) (resetGoto .query) (resetGoto .clearInput)))
        (resetGoto .clearBound))
  | .query=>.halt
  | .emit=>.push .output (fun _=>true) (resetGoto .check)
  | .clearInput=>clearStmt .input .clearInput .clearBound
  | .clearBound=>clearStmt .bound .clearBound .halt
  | .halt=>.halt

def machine : OracleTM2 where
  core := {
    tm := {
      K := Stack
      Γ := fun _=>Bool
      k₀ := .input
      k₁ := .output
      Λ := Label
      main := .parse
      σ := State
      initialState := ((),none)
      Γk₀Fin := inferInstance
      m := program }
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool }
  finiteAlphabet:=fun _=>inferInstance
  queryStack:=.input
  answerStack:=.input
  queryAlphabet:=Equiv.refl Bool
  answerAlphabet:=Equiv.refl Bool
  request | .query=>some .emit | _=>none

def cfg (l : Label) (d : Data) : machine.Cfg:=⟨some l,((),none),d.get⟩
def Runs (c d : machine.Cfg) (bound : ℕ) : Prop:=
  ∃s t qs,machine.Run predecessorBits c d s t qs ∧ t≤bound

theorem Runs.refl (c : machine.Cfg) : Runs c c 0:=⟨0,0,[],.refl c,by rfl⟩
theorem Runs.trans {c d e : machine.Cfg} {n k : ℕ} (h : Runs c d n) (h' : Runs d e k) :
    Runs c e (n+k):=by
  obtain ⟨s,t,qs,hr,ht⟩:=h
  obtain ⟨s',t',qs',hr',ht'⟩:=h'
  exact ⟨_,_,_,hr.trans hr',Nat.add_le_add ht ht'⟩
theorem Runs.mono {c d : machine.Cfg} {n k : ℕ} (h : Runs c d n) (hk : n≤k) : Runs c d k:=by
  obtain ⟨s,t,qs,hr,ht⟩:=h
  exact ⟨s,t,qs,hr,ht.trans hk⟩
theorem ordinary {c d : machine.Cfg} (hn : machine.continuation c=none)
    (hs : machine.core.tm.step c=some d) : Runs c d 1:=⟨1,1,[],.ordinary hn hs (.refl d),by rfl⟩
theorem ordinary_label (l : Label) (hn : machine.request l=none) (v : State) (S : Stack→Bits) :
    Runs ⟨some l,v,S⟩ (stepAux (program l) v S) 1:=ordinary hn rfl

theorem clear (i : Stack) (loop next : Label) (hp : program loop=clearStmt i loop next)
    (hn : machine.request loop=none) (d : Data) :
    Runs (cfg loop d) (cfg next (d.set i [])) ((d.get i).length+1):=by
  have h:=clear_rel Runs (@Runs.trans) i loop next
    (fun v r S=>by
      have hs := ordinary_label loop hn (v,r) S
      rw [hp] at hs
      exact hs) () none d.get
  have heq : Function.update d.get i [] = (d.set i []).get := update_get d i []
  change Runs ⟨some loop,((),none),d.get⟩
    ⟨some next,((),none),(d.set i []).get⟩ ((d.get i).length+1)
  rw [← heq]
  exact h

theorem query_run (d : Data) :
    Runs (cfg .query d) (cfg .emit {d with input:=predecessorBits d.input})
      (1+d.input.length+(predecessorBits d.input).length):=by
  have hq : machine.continuation (cfg .query d)=some .emit:=rfl
  have hw : machine.queryWord (cfg .query d)=d.input:=by
    change d.input.map id = d.input
    simp
  have he : machine.answerCfg predecessorBits (cfg .query d) .emit=
      cfg .emit {d with input:=predecessorBits d.input}:=by
    have hmap (xs : Bits) : List.map (Equiv.refl Bool) xs = xs := by
      change xs.map id = xs
      simp
    apply OracleSubstitution.cfg_ext
    · rfl
    · rfl
    · funext k
      cases k <;> simp [OracleTM2.answerCfg,machine,OracleTM2.queryWord,
        cfg,Data.get, Function.update, Equiv.refl]
      all_goals change (List.map (Equiv.refl Bool)
        (predecessorBits (List.map (Equiv.refl Bool) d.input)) = predecessorBits d.input)
      all_goals simp only [hmap]
  refine ⟨1,_,[(d.input,predecessorBits d.input)],?_,Nat.le_refl _⟩
  have h:=OracleTM2.Run.query (m:=machine) (oracle:=predecessorBits) Label.emit hq
    (OracleTM2.Run.refl (machine.answerCfg predecessorBits (cfg .query d) .emit))
  simpa only [he,hw,Nat.zero_add] using h

end PlanarHom.BoundedUnaryMachines
