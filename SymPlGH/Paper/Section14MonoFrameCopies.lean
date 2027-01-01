module

public import SymPlGH.Paper.Section14MonoFrameBasis

/-!
# Frames whose fused crossing is monomial: the copy moves

For the local family of an entrance family with `FusedMono`, the move of the copies of a relabelling `u` sends the
base vector of a cable to the base vector of the cable relabelled by `u` and moved by the copy permutation (1f), and
the copy reorder of the regular range sends the image of a regular tuple to the image of the moved tuple, which is
regular (2f).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.MonoFrame

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Record.Direct Equiv
open scoped Matrix Kronecker

variable {R : Type} [Fintype R] [DecidableEq R] (F₀ : CodeFamily EntranceCode) {n : ℕ}
  (sort : Fin (n + 2) → LocalCode R)
  (hcount : ∀ (u : Equiv.Perm R) (c : LocalCode R), slotCount sort (LocalCode.relabel u c) = slotCount sort c)

theorem cableRelabel_mulVec_single {C : Type} [Fintype C] [DecidableEq C] (e : C ≃ C) {N : ℕ} (v : Fin N → C) :
    cableRelabel e N *ᵥ Pi.single v 1 = Pi.single (fun i => e (v i)) 1 := by
  rw [mulVec_single_one]
  funext w
  simp only [cableRelabel, Matrix.of_apply, Pi.single_apply]

/-- **The move of the copies moves the cables.** -/
theorem copyMove_mulVec_single (h : FusedMono (localFamily (R := R) F₀)) (u : Equiv.Perm R)
    (v : Fin (n + 2) → (localFamily (R := R) F₀).Pt) :
    copyMove F₀ sort hcount u *ᵥ Pi.single v 1 =
      Pi.single (fun i => relabelPt F₀ u (v ((copySlotPerm sort hcount u).symm i))) 1 := by
  rw [copyMove, ← mulVec_mulVec, fρ_eq_permMat _ h, permMat_mulVec_single, cableRelabel_mulVec_single]

/-- (1f) -/
theorem monoCopyMove : MonoCopyMove F₀ sort hcount := by
  intro h u v
  exact ⟨1, by simp, by rw [one_smul, copyMove_mulVec_single F₀ sort hcount h]⟩

theorem sectorEmb_copyTup (u : Equiv.Perm R) (τ : (localFamily (R := R) F₀).Tup sort) :
    (localFamily (R := R) F₀).sectorEmb sort (copyTup F₀ sort hcount u τ) =
      fun i => relabelPt F₀ u ((localFamily (R := R) F₀).sectorEmb sort τ ((copySlotPerm sort hcount u).symm i)) := by
  funext i
  exact Sigma.ext (sort_copySlotPerm_symm sort hcount u i).symm (cast_heq _ _)

theorem isRegularTup_copyTup (u : Equiv.Perm R) (τ : (localFamily (R := R) F₀).Tup sort)
    (hr : IsRegularTup (localFamily (R := R) F₀) sort τ) :
    IsRegularTup (localFamily (R := R) F₀) sort (copyTup F₀ sort hcount u τ) := by
  change Function.Injective ((localFamily (R := R) F₀).sectorEmb sort (copyTup F₀ sort hcount u τ))
  rw [sectorEmb_copyTup]
  exact (relabelPt F₀ u).injective.comp (hr.comp (copySlotPerm sort hcount u).symm.injective)

/-- (2f) -/
theorem monoCopyReorder {k : ℕ} (Rs : (localFamily (R := R) F₀).SlotResolution sort k) :
    MonoCopyReorder F₀ sort hcount Rs := by
  intro h u τ hr
  refine ⟨isRegularTup_copyTup F₀ sort hcount u τ hr, 1, by simp, ?_⟩
  rw [one_smul, copyReorderComp, ← mulVec_mulVec, ← mulVec_mulVec, iota_basisVec _ sort Rs h τ hr, copyReorder,
    ← mulVec_mulVec, ← mulVec_mulVec, sectorMat_mulVec_single, copyMove_mulVec_single F₀ sort hcount h,
    ← sectorEmb_copyTup, sectorMat_adj_mulVec_single, basisVec]

end SymPlGH.Paper.MonoFrame
