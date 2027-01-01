module

public import SymPlGH.Evaluation.Odd.Record.Copy.CopyReorder

/-!
# The slot permutations moved by a copy reorder

The twist of a label permutation `u` acts on the slot permutations by conjugation with the copy permutation of the
slots (`copySlotConj`): the `k`-th slot of the copy `D_v` goes to the `k`-th slot of the copy `D_{u v}`. Entry by
entry (`copySlotConj_apply`): the moved permutation reads, on the copy `u c` at its slot `k`, the permutation `g` on the
copy `c` at its slot `k`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH.Evaluation.Frames

variable {R : Type} [Fintype R] [DecidableEq R] {N : ℕ} (sort : Fin N → LocalCode R)
  (hcount : ∀ (u : Equiv.Perm R) (c : LocalCode R), slotCount sort (LocalCode.relabel u c) = slotCount sort c)

theorem copySlotPerm_symm_mk (u : Equiv.Perm R) (c : LocalCode R) (k : Fin (slotCount sort c)) :
    copySlotPerm sort hcount u ((slotSigma sort).symm ⟨c, k⟩) =
      (slotSigma sort).symm ⟨LocalCode.relabel u c, finCongr (hcount u c).symm k⟩ := by
  simp only [copySlotPerm, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

/-- **The moved slot permutation, entry by entry**: on the copy `u c` at its slot `k`, `copySlotConj u g` acts as `g`
on the copy `c` at its slot `k`. -/
theorem copySlotConj_apply (u : Equiv.Perm R) (g : SlotPerm (slotCount sort)) (c : LocalCode R)
    (k : Fin (slotCount sort c)) :
    copySlotConj sort hcount u g (LocalCode.relabel u c) (finCongr (hcount u c).symm k) =
      finCongr (hcount u c).symm (g c k) := by
  have h := congrArg (fun π : Equiv.Perm (Fin N) => π ((slotSigma sort).symm
    ⟨LocalCode.relabel u c, finCongr (hcount u c).symm k⟩)) (slotPerm_copySlotConj sort hcount u g)
  simp only [Equiv.Perm.mul_apply, slotPerm_symm_mk] at h
  have hinv : (copySlotPerm sort hcount u)⁻¹ ((slotSigma sort).symm
      ⟨LocalCode.relabel u c, finCongr (hcount u c).symm k⟩) = (slotSigma sort).symm ⟨c, k⟩ := by
    rw [Equiv.Perm.inv_eq_iff_eq, copySlotPerm_symm_mk]
  rw [hinv, slotPerm_symm_mk, copySlotPerm_symm_mk] at h
  have := (slotSigma sort).symm.injective h
  simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at this
  exact this

end SymPlGH.Record.Direct
