module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QTwistZero
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CopyStrands
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FieldFrames

/-!
# The twist of the copy and of the even fields

Lemma 17.27 (type Q: the twist is the sector of the hub).

The words of a copy and of an even field carry no typed `X`, so where the sectors vanish off the typed `X` (`hsec0`)
the twist of every pair of their matrix parts is zero (`copy_hubSec_zero`, `evenField_hubSec_zero`: the hypotheses
`hsec` of `qM₀TableK_copy` and `qM₀TableK_evenField`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs

section SecZero

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {K : KronCoords T.letters J₀} (C : QCoordsK K)
  (sec : ∀ x, Fin (C.dim₀ x) → Fin 2) (hsec0 : ∀ x t, ¬ QIsX ρ x → sec x t = 0)
  (hub : ∀ a : RefAtom (withReaders T.signature), Fin ((withReaders T.signature).output a.1).length ⊕
    Fin ((withReaders T.signature).input a.1).length)

include hsec0 in
/-- **The twist of every pair of matrix parts of a copy is zero.** -/
theorem copy_hubSec_zero (refs : TagRefs) (a c : J₀)
    (j : WordIdx C.dim₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .copy))))
    (i : WordIdx C.dim₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .copy)))) :
    hubSec C sec hub (Fin.castAdd T.letters (ρ.coupon .copy), refs) a c j i = 0 := by
  refine hubSec_eq_zero (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
    (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1) C sec hub
    (Fin.castAdd T.letters (ρ.coupon .copy), refs) a c (fun x hx t => hsec0 x t ?_) j i
  rw [copy_output ρ _ rfl, copy_input ρ _ rfl] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx
  rw [hx]
  exact not_qIsX_even ρ

include hsec0 in
/-- **The twist of every pair of matrix parts of an even field is zero.** -/
theorem evenField_hubSec_zero (r : Fin N) (refs : TagRefs) (a c : J₀)
    (j : WordIdx C.dim₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.evenField r)))))
    (i : WordIdx C.dim₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.evenField r))))) :
    hubSec C sec hub (Fin.castAdd T.letters (ρ.coupon (.evenField r)), refs) a c j i = 0 := by
  refine hubSec_eq_zero (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
    (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1) C sec hub
    (Fin.castAdd T.letters (ρ.coupon (.evenField r)), refs) a c (fun x hx t => hsec0 x t ?_) j i
  rw [evenField_output ρ r, evenField_input ρ r] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact not_qIsX_even ρ
  · exact not_qIsX_line ρ r false
  · exact not_qIsX_even ρ

end SecZero

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
