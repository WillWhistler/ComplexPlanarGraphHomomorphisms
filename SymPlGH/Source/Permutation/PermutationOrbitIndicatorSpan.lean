module

public import SymPlGH.Source.Permutation.PermutationInvariantModTwo

/-!
# Orbit indicators span invariant mod-two functions

Each invariant function is a finite sum of one indicator per orbit,
weighted by its value there.  This replaces support-size induction in
the vertex-boundary rank argument.
-/

@[expose] public section

namespace SymPlGH.Source.Permutation

open scoped Classical BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Characteristic function of one permutation orbit. -/
noncomputable def orbitIndicator (permutation : Equiv.Perm α)
    (root : α) : α → ZMod 2 :=
  fun point => if permutation.SameCycle root point then 1 else 0

/-- The indicator depends only on the orbit, not the chosen root. -/
theorem orbitIndicator_eq_of_sameCycle
    (permutation : Equiv.Perm α)
    {first second : α}
    (hsame : permutation.SameCycle first second) :
    orbitIndicator permutation first =
      orbitIndicator permutation second := by
  funext point
  simp only [orbitIndicator]
  congr 1
  apply propext
  exact ⟨fun h => hsame.symm.trans h,
    fun h => hsame.trans h⟩

/-- The orbit indicators generate all invariant functions. -/
theorem invariant_le_of_orbitIndicator_mem
    (permutation : Equiv.Perm α)
    {submodule : Submodule (ZMod 2) (α → ZMod 2)}
    (hindicator : ∀ root, orbitIndicator permutation root ∈ submodule) :
    invariantModTwoSubmodule permutation ≤ submodule := by
  intro value hvalue
  let quotientValue : OrbitQuotient permutation → ZMod 2 :=
    invariantModTwoToQuotient permutation ⟨value, hvalue⟩
  let sumValue : α → ZMod 2 :=
    ∑ orbit : OrbitQuotient permutation,
      quotientValue orbit •
        orbitIndicator permutation (Quotient.out orbit)
  have hsum : sumValue ∈ submodule := by
    unfold sumValue
    apply Submodule.sum_mem
    intro orbit _
    exact Submodule.smul_mem _ _
      (hindicator (Quotient.out orbit))
  have hvalueSum : value = sumValue := by
    funext point
    have hsame (orbit : OrbitQuotient permutation) :
        permutation.SameCycle (Quotient.out orbit) point ↔
          orbit = ⟦point⟧ := by
      constructor
      · intro h
        calc
          orbit = ⟦Quotient.out orbit⟧ :=
            (Quotient.out_eq orbit).symm
          _ = ⟦point⟧ := Quotient.sound h
      · intro h
        have hquot :
            (⟦Quotient.out orbit⟧ : OrbitQuotient permutation) =
              (⟦point⟧ : OrbitQuotient permutation) :=
          (Quotient.out_eq orbit).trans h
        exact Quotient.exact hquot
    dsimp only [sumValue]
    simp only [Finset.sum_apply, Pi.smul_apply]
    simp_rw [orbitIndicator, (show ∀ orbit,
      (if permutation.SameCycle (Quotient.out orbit) point
        then (1 : ZMod 2) else 0) =
        if orbit = ⟦point⟧ then 1 else 0 from by
          intro orbit
          exact if_congr (hsame orbit) rfl rfl)]
    simp
    rfl
  rw [hvalueSum]
  exact hsum

end SymPlGH.Source.Permutation
