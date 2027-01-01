module

public import SymPlGH.Even.Direct.Lifted.LiftedRootTerm
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryDomain

/-!
# The leaves of a node at the lifts

Section 14, read at the lifts of Lemma 14.34.

The occurrences of an expression read at a right lift sit at the lifts of their variables (`CExpr.occLifts`: a tensor
product reads its first arm at the left lift of the output of the second). When every occurrence variable has as leaf
its code decoded, with the twist of the words of its occurrence at its lift, the leaves of the node are those of
`LeavesL` (`leavesL_of_occ`, `leavesL_of_parts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)


section Leaves

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  (φ : H →* MulAut R.Perms) {d : ℕ} (code : R.Perms ↪ Fin d) (inProgram outP : CExpr S → H)
  (leaf : ℕ → R.Perms ⋊[φ] H)

/-- **The leaves of a node at a right lift** when every occurrence variable has as leaf its code decoded with the
twist of the words of its occurrence at its lift. -/
theorem leavesL_of_occ : ∀ (c : CExpr S) (base : ℕ) (y : List (Fin d)) (ρ : H),
    (∀ (i : ℕ) (k : Fin S.coupons) (ρ' : H), (CExpr.occLifts outP ρ c)[i]? = some (some (k, ρ')) →
      leaf (base + i) = SemidirectProduct.inl (((y[i]?).bind (Expr.decodePerm code)).getD 1) *
        SemidirectProduct.inr (permTwist (inProgram (.occ k)) (outP (.occ k)) ρ')) →
    LeavesL φ code inProgram outP leaf c base y ρ
  | .occ k, base, y, ρ, h => by
      have := h 0 k ρ rfl
      rw [Nat.add_zero] at this
      rw [LeavesL, this]
      cases y <;> rfl
  | .comp f g, base, y, ρ, h => by
      have hlf : (CExpr.occLifts outP ρ f).length = nVars f := CExpr.length_occLifts outP ρ f
      refine ⟨leavesL_of_occ f base _ ρ fun i k ρ' hi => ?_, leavesL_of_occ g _ _ ρ fun i k ρ' hi => ?_⟩
      · have hlt : i < nVars f := by rw [← hlf]; exact (List.getElem?_eq_some_iff.mp hi).1
        rw [h i k ρ' (by rw [CExpr.occLifts, List.getElem?_append_left (by omega)]; exact hi),
          List.getElem?_take_of_lt hlt]
      · have e := h (nVars f + i) k ρ' (by
          rw [CExpr.occLifts, List.getElem?_append_right (by omega), hlf, Nat.add_sub_cancel_left]; exact hi)
        rw [show base + (nVars f + i) = base + (CExpr.varKinds f).length + i by simp [nVars]; omega] at e
        rw [e, List.getElem?_drop]
  | .tensor f g, base, y, ρ, h => by
      have hlf : (CExpr.occLifts outP ((outP g)⁻¹ * ρ) f).length = nVars f :=
        CExpr.length_occLifts outP _ f
      refine ⟨leavesL_of_occ f base _ _ fun i k ρ' hi => ?_, leavesL_of_occ g _ _ ρ fun i k ρ' hi => ?_⟩
      · have hlt : i < nVars f := by rw [← hlf]; exact (List.getElem?_eq_some_iff.mp hi).1
        rw [h i k ρ' (by rw [CExpr.occLifts, List.getElem?_append_left (by omega)]; exact hi),
          List.getElem?_take_of_lt hlt]
      · have e := h (nVars f + i) k ρ' (by
          rw [CExpr.occLifts, List.getElem?_append_right (by omega), hlf, Nat.add_sub_cancel_left]; exact hi)
        rw [show base + (nVars f + i) = base + (CExpr.varKinds f).length + i by simp [nVars]; omega] at e
        rw [e, List.getElem?_drop]
  | .read _, _, _, _, _ => trivial
  | .select _, _, _, _, _ => trivial
  | .table _ _ _, _, _, _, _ => trivial
  | .identity _, _, _, _, _ => trivial
  | .cup _, _, _, _, _ => trivial
  | .cap _, _, _, _, _ => trivial

/-- **The leaves of a node at a right lift from their two parts**: at every occurrence variable the left part of the
leaf is its code decoded and the right part the twist of the words of its occurrence at its lift. -/
theorem leavesL_of_parts (c : CExpr S) (y : List (Fin d)) (ρ : H)
    (hleft : ∀ (i : ℕ) (k : Fin S.coupons) (ρ' : H), (CExpr.occLifts outP ρ c)[i]? = some (some (k, ρ')) →
      (leaf i).left = ((y[i]?).bind (Expr.decodePerm code)).getD 1)
    (hright : ∀ (i : ℕ) (k : Fin S.coupons) (ρ' : H), (CExpr.occLifts outP ρ c)[i]? = some (some (k, ρ')) →
      (leaf i).right = permTwist (inProgram (.occ k)) (outP (.occ k)) ρ') :
    LeavesL φ code inProgram outP leaf c 0 y ρ :=
  leavesL_of_occ φ code inProgram outP leaf c 0 y ρ fun i k ρ' hi => by
    rw [Nat.zero_add]
    ext
    · simp [hleft i k ρ' hi]
    · simp [hright i k ρ' hi]

end Leaves

end SymPlGH.Record.Direct
