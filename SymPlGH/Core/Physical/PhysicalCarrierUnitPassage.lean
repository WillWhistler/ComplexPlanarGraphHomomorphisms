module

public import SymPlGH.Core.Matrix.MatrixCarrierNaturality
public import SymPlGH.Core.Physical.PhysicalRegularCentralPoints
public import Mathlib.Algebra.BigOperators.Ring.List

/-!
# The carrier unit through an ordered code cable

The empty carrier passes every code port by the identity.
The one-port naturality equation for the carrier unit then
extends to the whole ordered cable.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Kronecker

variable {C : Type*} [Fintype C] [DecidableEq C]

omit [Fintype C] in
private theorem emptyCarrier_block (a b : C) :
    passageBlock (unitCarrierPassage (H := C))ᴴ a b = if a = b then 1 else 0 := by
  ext u v
  cases u
  cases v
  by_cases eq : a = b
  · subst b
    simp [passageBlock, unitCarrierPassage]
  · simp [passageBlock, unitCarrierPassage, eq, Ne.symm eq]

omit [Fintype C] in
/-- The successive passage of the empty carrier is still
the identity on the entire ordered code cable. -/
theorem orderedCablePassage_emptyCarrier (n : ℕ) :
    orderedCablePassage (unitCarrierPassage (H := C))ᴴ n =
      (unitCarrierPassage (H := Fin n → C))ᴴ := by
  ext ⟨u, a⟩ ⟨b, v⟩
  change (List.ofFn (fun i : Fin n => passageBlock (unitCarrierPassage (H := C))ᴴ (a i) (b i))).prod u v =
    passageBlock (unitCarrierPassage (H := Fin n → C))ᴴ a b u v
  simp_rw [emptyCarrier_block]
  have value :
      (List.ofFn fun i : Fin n => if a i = b i then (1 : Matrix Unit Unit ℂ) else 0).prod =
        if a = b then 1 else 0 := by
    by_cases eq : a = b
    · subst b
      simp [List.ofFn_const]
    · rw [ite_eq_right eq]
      have off : ∃ i, a i ≠ b i := by
        by_contra! each
        exact eq (funext each)
      obtain ⟨i, hi⟩ := off
      exact List.prod_eq_zero ((List.mem_ofFn' _ _).mpr ⟨i, by simp [hi]⟩)
  rw [value]

variable {X : Type*} [Fintype X] [DecidableEq X]

end SymPlGH.CopyPartition
