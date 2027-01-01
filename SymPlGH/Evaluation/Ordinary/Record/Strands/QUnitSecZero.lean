module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QTwistZero
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitRoles
public import SymPlGH.Evaluation.Ordinary.Record.Strands.RootFrames

/-!
# The twist of the root and of the counit

Lemma 17.27 (type Q: the twist is the sector of the hub).

The words of the root and of the counit carry no typed `X`, so where the sectors vanish off the typed `X` (`hsec0`) the
twist of every pair of their matrix parts is zero (`root_hubSec_zero`, `counit_hubSec_zero`: the hypotheses `hsec` of
`qM₀TableK_root` and `qM₀TableK_counit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section UnitSecZero

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {K : KronCoords T.letters J₀} (C : QCoordsK K)
  (sec : ∀ x, Fin (C.dim₀ x) → Fin 2) (hsec0 : ∀ x t, ¬ QIsX ρ x → sec x t = 0)
  (hub : ∀ a : RefAtom (withReaders T.signature), Fin ((withReaders T.signature).output a.1).length ⊕
    Fin ((withReaders T.signature).input a.1).length)

include hsec0 in
/-- **The twist of every pair of matrix parts of the root is zero.** -/
theorem root_hubSec_zero (refs : TagRefs) (a c : J₀)
    (j : WordIdx C.dim₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .root))))
    (i : WordIdx C.dim₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .root)))) :
    hubSec C sec hub (Fin.castAdd T.letters (ρ.coupon .root), refs) a c j i = 0 := by
  refine hubSec_eq_zero (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
    (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1) C sec hub
    (Fin.castAdd T.letters (ρ.coupon .root), refs) a c (fun x hx t => hsec0 x t ?_) j i
  rw [root_output ρ, root_input ρ] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rw [hx]
  exact not_qIsX_even ρ

include hsec0 in
/-- **The twist of every pair of matrix parts of the counit is zero.** -/
theorem counit_hubSec_zero (refs : TagRefs) (a c : J₀)
    (j : WordIdx C.dim₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .counit))))
    (i : WordIdx C.dim₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .counit)))) :
    hubSec C sec hub (Fin.castAdd T.letters (ρ.coupon .counit), refs) a c j i = 0 := by
  refine hubSec_eq_zero (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
    (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1) C sec hub
    (Fin.castAdd T.letters (ρ.coupon .counit), refs) a c (fun x hx t => hsec0 x t ?_) j i
  rw [counit_output ρ, counit_input ρ] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false, false_or] at hx
  rw [hx]
  exact not_qIsX_even ρ

end UnitSecZero

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
