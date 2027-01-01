module

public import SymPlGH.Paper.Section14RecordProgramLeafWLPDarts
public import SymPlGH.Paper.Section14RecordLeafWLPHub
public import SymPlGH.Paper.Section14RecordProgramHoldTag

/-!
# The steps of the unshaded doubled leaf by machines (Lemma 14.11, proof of Lemma 14.23)

Machines for the steps of the move at an unshaded doubled leaf: the rotation by the letters of a list of items
(`wlpRotStep`), the closing along the string `U` (`wlpCloseStep`), the emission of the kit (`emitStep`), and the
forms and faces they read (`Record.faceWith`, `Record.bigonForm`). They compute the steps on every input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run flatMapWithProgram flatMapWithProgram_run eqP eqP_run memP memP_run takeP takeP_run dropP dropP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run singleProgram singleProgram_run appP appP_run addP addP_run
  subP subP_run notP notP_run isNatProgram isNatProgram_run)

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem wlpItemPair_eq_flag (r : Record) (it : RItem) : r.wlpItemPair it = r.slItemFlag it := by
  unfold Record.wlpItemPair Record.slItemFlag
  rcases it.side with _ | _ | _ <;> rfl

theorem wlpDualPairs_eq (l : List (ℕ × Bool)) : wlpDualPairs l = dualList l := rfl

section Machines

variable {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale)
variable {J : Type} {eJ : BitEncoding J}

/-- **The rotation of the node of a form by the letters of a list of items** (`wlpRotStep`). -/
def wlpRotStepP (r : Program J Record eJ recordData) (f : Program J BVForm eJ bvformBits)
    (l : Program J (List (ℕ × Bool)) eJ itemsBits) : Program J (Record × BVForm) eJ rfBits :=
  let L := lengthProgram (programP r)
  let p := (optionGetD NB 0).comp (strNodeP L (dualListP l))
  let r₁ := withProgramP r (appP (programP r) (strNodesAllP L (dualListP l)))
  ifProgram (isNatProgram (lengthProgram l) 0) (r.fanout f)
    ((pushP r₁ (M.rot.rotateNodesP r₁ f p (slLettersP (programP r) l))).fanout (M.rot.rotateFormP r₁ f p))

theorem wlpRotStepP_run (r : Program J Record eJ recordData) (f : Program J BVForm eJ bvformBits)
    (l : Program J (List (ℕ × Bool)) eJ itemsBits) (j : J) :
    (wlpRotStepP M r f l).run j = wlpRotStep ops (r.run j) (f.run j) (l.run j) := by
  rcases hl : l.run j with _ | ⟨y, ys⟩
  · simp [wlpRotStepP, hl, wlpRotStep]
  · simp only [wlpRotStepP, ifProgram_run, isNatProgram_run, lengthProgram_run, hl, List.length_cons, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, decide_false, Bool.false_eq_true, if_false, Program.fanout_run, pushP_run,
      RotMachines.rotateNodesP_run, RotMachines.rotateFormP_run, withProgramP_run, appP_run, programP_run,
      strNodesAllP_run, dualListP_run, slLettersP_run, Program.comp_run, Function.comp_apply, optionGetD_run,
      strNodeP_run, wlpRotStep, wlpDualNode, pushAll_eq, wlpDualPairs_eq, slLetters]

/-- **The closing of the node of a form along `U`** (`wlpCloseStep`). -/
def wlpCloseStepP (r : Program J Record eJ recordData) (f : Program J BVForm eJ bvformBits) (pos : Program J ℕ eJ NB)
    (U : Program J (Option (ℕ × ℕ × Bool)) eJ (optionBitEncoding chainEntryBits)) :
    Program J (Record × BVForm) eJ rfBits :=
  let u : Program J (ℕ × ℕ × Bool) eJ chainEntryBits := (optionGetD chainEntryBits (0, 0, false)).comp U
  let inv := chInvP u
  let r₀ := ifProgram inv r (withProgramP r (appP (programP r) (singleProgram (dualNodeP (chNodeP u)))))
  let p₀ := ifProgram inv (chNodeP u) (lengthProgram (programP r))
  ifProgram ((optionIsSome chainEntryBits).comp U)
    ((pushP r₀ (closeNodesP f pos p₀)).fanout
      (bvformP (addP (lengthProgram (exprsP r₀)) (natProgram 1)) (fRightP f) (fLeftP f) (lengthProgram (exprsP r₀))))
    (r.fanout f)

theorem wlpCloseStepP_run (r : Program J Record eJ recordData) (f : Program J BVForm eJ bvformBits)
    (pos : Program J ℕ eJ NB) (U : Program J (Option (ℕ × ℕ × Bool)) eJ (optionBitEncoding chainEntryBits)) (j : J) :
    (wlpCloseStepP r f pos U).run j = wlpCloseStep (r.run j) (f.run j) (pos.run j) (U.run j) := by
  rcases hU : U.run j with _ | ⟨k, p, inv⟩
  · simp [wlpCloseStepP, hU, wlpCloseStep]
  · cases inv <;> simp [wlpCloseStepP, hU, wlpCloseStep, closeNodes, Record.pushExprs_eq_with]

/-- **The emission on a form** (`emitStep`), from a machine of the fixed scalar of an exposed wire. -/
def emitStepP (cTP : Program ℕ ℕ NB NB) (side : Program J Bool eJ BB) (r : Program J Record eJ recordData)
    (f : Program J BVForm eJ bvformBits) : Program J (Record × BVForm) eJ rfBits :=
  let main := ifProgram side (fRightP f) (fLeftP f)
  let other := ifProgram side (fLeftP f) (fRightP f)
  let m := (optionGetD NB 0).comp main
  let b := lengthProgram (programP r)
  let n := lengthProgram (exprsP r)
  let cons := SymPlGH.Evaluation.Odd.Record.EvenProg.consP (I := J) (eI := eJ) (eA := enodeBits)
  let words := SymPlGH.Evaluation.Odd.Record.EvenProg.consP (letterNodeP (M.wire.comp m))
    (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (dualNodeP b)
      (ifProgram ((optionIsSome NB).comp other) (singleProgram (letterNodeP (M.wire.comp ((optionGetD NB 0).comp other))))
        (constant _ programBits [])))
  let a := (optionGetD NB 0).comp other
  let ci := cTP.comp m
  let pM := b
  let pD := addP b (natProgram 1)
  let pA := addP b (natProgram 2)
  let nodesSome := cons (fixedMapP (holdTagP M (notP side) a) (singleProgram pA) (singleProgram pA))
    (cons (ifProgram side (emitStepP.cupNodeP' pD) (emitStepP.cupNodeP' pM))
    (cons (ifProgram side (mtensorP (addP n (natProgram 1)) n) (mtensorP n (addP n (natProgram 1))))
    (cons (identP pD) (cons (ifProgram side (mtensorP (addP n (natProgram 3)) (fMapP f)) (mtensorP (fMapP f) (addP n (natProgram 3))))
      (cons (mcompP (addP n (natProgram 2)) (addP n (natProgram 4))) (cons (scalarP ci (addP n (natProgram 5)))
        (cons (fixedP (M.baseTag.comp a) (constant _ LNB []) (singleProgram pA))
          (singleProgram (applyNodeP (addP n (natProgram 6)) (addP n (natProgram 7)))))))))))
  let nodesNone := cons (ifProgram side (cupNodeP' pD) (cupNodeP' pM)) (cons (identP pD)
    (cons (ifProgram side (mtensorP (addP n (natProgram 1)) (fMapP f)) (mtensorP (fMapP f) (addP n (natProgram 1))))
      (cons (mcompP n (addP n (natProgram 2))) (cons (scalarP ci (addP n (natProgram 3)))
        (cons (fixedP (natProgram ops.unitTag) (constant _ LNB []) (constant _ LNB []))
          (singleProgram (applyNodeP (addP n (natProgram 4)) (addP n (natProgram 5)))))))))
  let formSome := bvformP (addP n (natProgram 8)) (ifProgram side (constant _ optNB none) other) (ifProgram side other
    (constant _ optNB none)) (addP n (natProgram 6))
  let formNone := bvformP (addP n (natProgram 6)) (constant _ optNB none) (constant _ optNB none) (addP n (natProgram 4))
  ifProgram ((optionIsSome NB).comp main)
    ((pushP (withProgramP r (appP (programP r) words))
        (ifProgram ((optionIsSome NB).comp other) nodesSome nodesNone)).fanout
      (ifProgram ((optionIsSome NB).comp other) formSome formNone))
    (r.fanout f)
where
  /-- The node `cup p`. -/
  cupNodeP' (p : Program J ℕ eJ NB) : Program J ENode eJ enodeBits :=
    enodeP ((natProgram 1).fanout ((singleProgram p).fanout ((constant _ LNB []).fanout ((constant _ LNB []).fanout
      (constant _ (optionBitEncoding rtreeBits) none))))) (fun j => .cup (p.run j)) fun _ => by simp [ENode.fields]

theorem emitStepP_run (cTP : Program ℕ ℕ NB NB) (cT : ℕ → ℕ) (hc : ∀ m, cTP.run m = cT m)
    (side : Program J Bool eJ BB) (r : Program J Record eJ recordData) (f : Program J BVForm eJ bvformBits) (j : J) :
    (emitStepP M cTP side r f).run j = emitStep ops cT (side.run j) (r.run j) (f.run j) := by
  unfold emitStep BVForm.sideWire
  cases hs : side.run j <;>
  · rcases hR : (f.run j).right with _ | R <;> rcases hL : (f.run j).left with _ | L <;>
      simp [emitStepP, emitStepP.cupNodeP', hs, hR, hL, hc, emitWords, emitNodes, emitForm,
        Record.pushExprs_eq_with, M.wire_run, M.baseTag_run, fixedMapP_run, holdTagP_run, notP_run]

end Machines

end SymPlGH.Paper.Section14Record
