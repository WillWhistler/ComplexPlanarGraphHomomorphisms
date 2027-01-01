module

public import SymPlGH.Problem.Native.NativePhaseCycleBranch

/-!
# Phase alternative with the uniformity hypotheses discharged

For a nonhard reduced block, both physical class-width functions
are constant by the zero-free block uniformity theorem.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.HomogeneousSourceOrientation
open scoped Classical Matrix

variable {F : ExactFieldPresentation} {l r q period : ℕ}
    (D : TwinPhaseCompletionData F l r q q)

/-- Number the intrinsic left colour domain in the original order. -/
def leftDomainEquiv (l r : ℕ) : Fin l ≃ crossDomains l r 0 := by
  apply Equiv.ofBijective (fun i : Fin l =>
    ⟨finSumFinEquiv (.inl i), (nativeColourTag_eq_iff _ _).mp
      (nativeColourTag_finSumFinEquiv (.inl i : Fin l ⊕ Fin r))⟩)
  constructor
  · intro i j eq
    exact Sum.inl.inj (finSumFinEquiv.injective (congrArg Subtype.val eq))
  · intro x
    obtain ⟨a,ha⟩ := finSumFinEquiv.surjective x.val
    have tag := (nativeColourTag_eq_iff _ _).mpr x.property
    rw [← ha,nativeColourTag_finSumFinEquiv] at tag
    cases a with
    | inl a => exact ⟨a,Subtype.ext ha⟩
    | inr a => exact ((by decide : (1 : Fin 2) ≠ 0) tag).elim

/-- Number the intrinsic right colour domain in the original order. -/
def rightDomainEquiv (l r : ℕ) : Fin r ≃ crossDomains l r 1 := by
  apply Equiv.ofBijective (fun j : Fin r =>
    ⟨finSumFinEquiv (.inr j), (nativeColourTag_eq_iff _ _).mp
      (nativeColourTag_finSumFinEquiv (.inr j : Fin l ⊕ Fin r))⟩)
  constructor
  · intro i j eq
    exact Sum.inr.inj (finSumFinEquiv.injective (congrArg Subtype.val eq))
  · intro x
    obtain ⟨a,ha⟩ := finSumFinEquiv.surjective x.val
    have tag := (nativeColourTag_eq_iff _ _).mpr x.property
    rw [← ha,nativeColourTag_finSumFinEquiv] at tag
    cases a with
    | inl a => exact ((by decide : (0 : Fin 2) ≠ 1) tag).elim
    | inr a => exact ⟨a,Subtype.ext ha⟩

/-- The left domain equivalence sends `i` to `castAdd i`. -/
@[simp] theorem leftDomainEquiv_val (i : Fin l) :
    (leftDomainEquiv l r i).val = Fin.castAdd r i := rfl

/-- The right domain equivalence sends `j` to `natAdd l j`. -/
@[simp] theorem rightDomainEquiv_val (j : Fin r) :
    (rightDomainEquiv l r j).val = Fin.natAdd l j := rfl

end SymPlGH.TwoSorted.TwinPhaseCompletionData
