module

public import SymPlGH.Source.Permutation.PermutationFirstReturnEmbedding
public import SymPlGH.Source.OrbitCountRotation

/-! First returns to a strictly increasing subsequence of a finite cycle. -/

@[expose] public section

namespace SymPlGH.Source.Permutation

private theorem finRotate_value {p : ℕ} (i : Fin p) :
    (finRotate p i).val = (i.val + 1) % p := by
  let := i.neZero
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

/-- The `steps`-th power of the rotation of `Fin p` adds `steps` modulo `p`. -/
theorem finRotate_pow_value {p : ℕ} (i : Fin p) (steps : ℕ) :
    ((finRotate p ^ steps) i).val = (i.val + steps) % p := by
  induction steps with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ steps ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, finRotate_value, ih, Nat.mod_add_mod, Nat.add_assoc]

/-- Backward first return traverses the corresponding forward segment in reverse. -/
theorem FirstReturnOnEmbedding.symm
    {α β : Type*} {ambient : Equiv.Perm α} {ret : Equiv.Perm β} {embed : β → α}
    (h : FirstReturnOnEmbedding ambient ret embed) :
    FirstReturnOnEmbedding ambient.symm ret.symm embed := by
  intro x
  obtain ⟨len, hpos, hend, havoid⟩ := h (ret.symm x)
  rw [Equiv.apply_symm_apply] at hend
  have hp (steps : ℕ) : ambient.symm ^ steps = (ambient ^ steps).symm := by
    change ambient⁻¹ ^ steps = (ambient ^ steps)⁻¹
    rw [inv_pow]
  refine ⟨len, hpos, ?_, ?_⟩
  · rw [hp, ← hend, Equiv.symm_apply_apply]
  · intro step hstep hlt y he
    rw [hp] at he
    have hym : (ambient ^ step) (embed y) = embed x := by
      rw [← he, Equiv.apply_symm_apply]
    have hhit : (ambient ^ (len - step)) (embed (ret.symm x)) = embed y := by
      apply (ambient ^ step).injective
      rw [hym, ← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hlt.le, hend]
    exact havoid (len - step) (by omega) (by omega) y hhit

/-- If every ambient cycle meets the marking, the first-return and
ambient permutations have the same number of cycles. -/
noncomputable def FirstReturnOnEmbedding.orbitQuotientEquivOfCoverage
    {α β : Type*} [Finite α] [Finite β]
    {ambient : Equiv.Perm α} {ret : Equiv.Perm β} {embed : β → α}
    (h : FirstReturnOnEmbedding ambient ret embed) (hinj : Function.Injective embed)
    (hcover : ∀ a, ∃ b, ambient.SameCycle a (embed b)) :
    OrbitQuotient ret ≃ OrbitQuotient ambient := by
  classical
  let e := h.orbitQuotientEquivSelected ambient ret embed hinj (fun _ => True)
    (fun _ _ _ => Iff.rfl) (fun _ => trivial) (fun a _ => hcover a)
  have htrue (orbit : OrbitQuotient ambient) :
      OrbitProperty ambient (fun _ => True) (fun _ _ _ => Iff.rfl) orbit := by
    induction orbit using Quotient.inductionOn
    trivial
  exact e.trans (Equiv.subtypeUnivEquiv htrue)

end SymPlGH.Source.Permutation
