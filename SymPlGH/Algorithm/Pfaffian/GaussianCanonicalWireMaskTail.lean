module

public import SymPlGH.Algorithm.Pfaffian.GaussianWireMaskCoefficientUniqueness

/-!
# Reindexing masks that contain the first canonical cup

Removing the first cup gives an exact bijection from masks containing
it to masks of the remaining cups. Under that bijection the surviving
cup monomial is precisely the tail monomial. This isolates the finite
indexing part of the coefficientwise Pfaffian recurrence.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian.Gaussian

open Finset
open scoped Classical

/-- The wire mask containing the first canonical cup together with the shifted tail mask. -/
def firstCupMask
    {m : ℕ} (tailMask : Finset (Fin m)) :
    Finset (Fin (m + 1)) :=
  insert 0 (tailMask.image Fin.succ)

/-- The tail of a wire mask: the shifted indices of its members other than the first. -/
def tailOfFirstCupMask
    {m : ℕ} (mask : Finset (Fin (m + 1))) :
    Finset (Fin m) :=
  Finset.univ.filter (fun pair => pair.succ ∈ mask)

/-- The first-cup mask contains pair `0`. -/
@[simp] theorem zero_mem_firstCupMask
    {m : ℕ} (tailMask : Finset (Fin m)) :
    (0 : Fin (m + 1)) ∈ firstCupMask tailMask := by
  simp [firstCupMask]

/-- A shifted pair lies in the first cup mask exactly when the pair lies in the tail mask. -/
@[simp] theorem succ_mem_firstCupMask_iff
    {m : ℕ} (tailMask : Finset (Fin m))
    (pair : Fin m) :
    pair.succ ∈ firstCupMask tailMask ↔
      pair ∈ tailMask := by
  simp [firstCupMask]

/-- Taking the tail of the first-cup mask recovers the tail mask. -/
@[simp] theorem tailOfFirstCupMask_firstCupMask
    {m : ℕ} (tailMask : Finset (Fin m)) :
    tailOfFirstCupMask (firstCupMask tailMask) =
      tailMask := by
  ext pair
  simp [tailOfFirstCupMask]

/-- A mask containing `0` is the first-cup mask of its tail. -/
theorem firstCupMask_tailOfFirstCupMask
    {m : ℕ} (mask : Finset (Fin (m + 1)))
    (hzero : (0 : Fin (m + 1)) ∈ mask) :
    firstCupMask (tailOfFirstCupMask mask) = mask := by
  ext pair
  cases pair using Fin.cases with
  | zero => simp [hzero]
  | succ pair =>
      simp [tailOfFirstCupMask]

/-- The first-cup mask is injective. -/
theorem firstCupMask_injective
    {m : ℕ} :
    Function.Injective
      (firstCupMask : Finset (Fin m) →
        Finset (Fin (m + 1))) := by
  intro first second heq
  have h := congrArg tailOfFirstCupMask heq
  simpa using h

/-- Reindex any sum over selected-first-cup masks by a tail mask. -/
theorem sum_firstCupMask
    {K : Type} [AddCommMonoid K]
    {m : ℕ}
    (f : Finset (Fin (m + 1)) → K) :
    (∑ mask ∈
      (Finset.univ.filter
        (fun mask : Finset (Fin (m + 1)) =>
          (0 : Fin (m + 1)) ∈ mask)), f mask) =
      ∑ tailMask : Finset (Fin m),
        f (firstCupMask tailMask) := by
  symm
  refine Finset.sum_bij
    (fun tailMask _ => firstCupMask tailMask)
    (by
      intro tailMask _
      simp)
    (by
      intro first _ second _ heq
      exact firstCupMask_injective heq)
    (by
      intro mask hmask
      refine ⟨tailOfFirstCupMask mask,
        Finset.mem_univ _, ?_⟩
      exact firstCupMask_tailOfFirstCupMask mask
        (Finset.mem_filter.mp hmask).2)
    (by
      intro tailMask _
      rfl)

/-- Removing `0` from the first-cup mask gives the shifted tail mask. -/
theorem firstCupMask_erase_zero
    {m : ℕ} (tailMask : Finset (Fin m)) :
    (firstCupMask tailMask).erase 0 =
      tailMask.image Fin.succ := by
  apply Finset.erase_insert
  intro h
  obtain ⟨pair, _, heq⟩ := Finset.mem_image.mp h
  exact Fin.succ_ne_zero pair heq

/-- Removing the selected first cup gives exactly the tail-weight
monomial, with no permutation sign or extra scalar. -/
theorem firstCupMask_erased_product
    {K : Type} [Field K]
    {m : ℕ} (tailWeight : Fin m → K)
    (tailMask : Finset (Fin m)) :
    (∏ pair ∈ (firstCupMask tailMask).erase 0,
      firstUnitWireWeight tailWeight pair) =
      ∏ pair ∈ tailMask, tailWeight pair := by
  rw [firstCupMask_erase_zero]
  rw [Finset.prod_image
    (fun _ _ _ _ h => Fin.succ_injective m h)]
  rfl

end SymPlGH.Algorithm.Pfaffian.Gaussian
