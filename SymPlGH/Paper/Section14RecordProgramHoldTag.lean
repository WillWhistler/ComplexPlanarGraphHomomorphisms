module

public import SymPlGH.Paper.Section14RecordProgramLeafSteps
public import SymPlGH.Paper.Section14RecordKitFormOpsHold

/-!
# The label of the gathering map of a single wire by a machine (proof of Lemma 14.23)

The label `holdTag s a` of the gathering map of the base vector of a single wire `a` of the side `s` is the label of
the gather map at the four optional wires `holdR s a`, `holdL s a`, none, none; the machine of the gather labels
computes it (`holdTagP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
variable {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale)
variable {J : Type} {eJ : BitEncoding J}

/-- **The label of the gathering map of a single wire** `a` of the side `s`. -/
def holdTagP (s : Program J Bool eJ BB) (a : Program J ℕ eJ NB) : Program J ℕ eJ NB :=
  let no := constant eJ optNB none
  let yes := (optionSome NB).comp a
  M.gatherTag.comp ((ifProgram s yes no).fanout ((ifProgram s no yes).fanout (no.fanout no)))

@[simp] theorem holdTagP_run (s : Program J Bool eJ BB) (a : Program J ℕ eJ NB) (x : J) :
    (holdTagP M s a).run x = ops.holdTag (s.run x) (a.run x) := by
  cases h : s.run x <;>
    simp only [holdTagP, KitFormOps.holdTag, holdR, holdL, Program.comp_run, Program.fanout_run,
      ifProgram_run, h, constant_run, optionSome_run, Bool.false_eq_true, ite_false, ite_true] <;> exact M.gatherTag_run _ _ _ _

end SymPlGH.Paper.Section14Record
