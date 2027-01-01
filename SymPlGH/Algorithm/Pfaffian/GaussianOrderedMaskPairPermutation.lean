module

public import SymPlGH.Algorithm.Pfaffian.GaussianInitialCupPrincipalMinor

/-!
# An ordered pair permutation for an arbitrary wire mask

This permutation lists the selected pair slots first and the
complementary pair slots last, each block in increasing order. It is
the exact slot order needed to apply the initial-cup principal-minor
theorem to an arbitrary mask while retaining the increasing order of
the unselected physical modes.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian.Gaussian

open Finset
open scoped Classical

/-- The canonical slot map with selected slots first, then the
unselected slots, both in their original increasing order. -/
noncomputable def orderedMaskPairMap
    {remaining selected : ℕ}
    (mask : Finset (Fin (remaining + selected)))
    (hselected : mask.card = selected)
    (hremaining : (Finset.univ \ mask).card = remaining) :
    Fin (remaining + selected) → Fin (remaining + selected) :=
  fun slot =>
    if h : slot.val < selected then
      mask.orderEmbOfFin hselected ⟨slot.val, h⟩
    else
      (Finset.univ \ mask).orderEmbOfFin hremaining
        ⟨slot.val - selected, by omega⟩

/-- On the first slots the ordered mask pair map enumerates the mask in order. -/
theorem orderedMaskPairMap_selected
    {remaining selected : ℕ}
    (mask : Finset (Fin (remaining + selected)))
    (hselected : mask.card = selected)
    (hremaining : (Finset.univ \ mask).card = remaining)
    (slot : Fin (remaining + selected))
    (hslot : slot.val < selected) :
    orderedMaskPairMap mask hselected hremaining slot =
      mask.orderEmbOfFin hselected ⟨slot.val, hslot⟩ := by
  simp [orderedMaskPairMap, hslot]

/-- On the remaining slots the ordered mask pair map enumerates the complement of the mask in
    order. -/
theorem orderedMaskPairMap_remaining
    {remaining selected : ℕ}
    (mask : Finset (Fin (remaining + selected)))
    (hselected : mask.card = selected)
    (hremaining : (Finset.univ \ mask).card = remaining)
    (slot : Fin (remaining + selected))
    (hslot : selected ≤ slot.val) :
    orderedMaskPairMap mask hselected hremaining slot =
      (Finset.univ \ mask).orderEmbOfFin hremaining
        ⟨slot.val - selected, by omega⟩ := by
  simp [orderedMaskPairMap, Nat.not_lt.mpr hslot]

/-- The ordered mask pair map is injective. -/
theorem orderedMaskPairMap_injective
    {remaining selected : ℕ}
    (mask : Finset (Fin (remaining + selected)))
    (hselected : mask.card = selected)
    (hremaining : (Finset.univ \ mask).card = remaining) :
    Function.Injective
      (orderedMaskPairMap mask hselected hremaining) := by
  intro first second heq
  by_cases hf : first.val < selected
  · by_cases hs : second.val < selected
    · rw [orderedMaskPairMap_selected mask hselected
        hremaining first hf,
        orderedMaskPairMap_selected mask hselected
          hremaining second hs] at heq
      have hfin : (⟨first.val, hf⟩ : Fin selected) =
          ⟨second.val, hs⟩ :=
        (mask.orderEmbOfFin hselected).injective heq
      apply Fin.ext
      simpa using congrArg Fin.val hfin
    · have hfirst : orderedMaskPairMap mask hselected
          hremaining first ∈ mask := by
        rw [orderedMaskPairMap_selected mask hselected
          hremaining first hf]
        exact Finset.orderEmbOfFin_mem mask hselected _
      have hsecond : orderedMaskPairMap mask hselected
          hremaining second ∉ mask := by
        rw [orderedMaskPairMap_remaining mask hselected
          hremaining second (Nat.le_of_not_lt hs)]
        have hmem := Finset.orderEmbOfFin_mem
          (Finset.univ \ mask) hremaining
          (⟨second.val - selected, by omega⟩ : Fin remaining)
        exact (Finset.mem_sdiff.mp hmem).2
      exact (hsecond (heq ▸ hfirst)).elim
  · by_cases hs : second.val < selected
    · have hfirst : orderedMaskPairMap mask hselected
          hremaining first ∉ mask := by
        rw [orderedMaskPairMap_remaining mask hselected
          hremaining first (Nat.le_of_not_lt hf)]
        have hmem := Finset.orderEmbOfFin_mem
          (Finset.univ \ mask) hremaining
          (⟨first.val - selected, by omega⟩ : Fin remaining)
        exact (Finset.mem_sdiff.mp hmem).2
      have hsecond : orderedMaskPairMap mask hselected
          hremaining second ∈ mask := by
        rw [orderedMaskPairMap_selected mask hselected
          hremaining second hs]
        exact Finset.orderEmbOfFin_mem mask hselected _
      exact (hfirst (heq ▸ hsecond)).elim
    · rw [orderedMaskPairMap_remaining mask hselected
        hremaining first (Nat.le_of_not_lt hf),
        orderedMaskPairMap_remaining mask hselected
          hremaining second (Nat.le_of_not_lt hs)] at heq
      have hfin :
          (⟨first.val - selected, by omega⟩ : Fin remaining) =
            ⟨second.val - selected, by omega⟩ :=
        ((Finset.univ \ mask).orderEmbOfFin hremaining).injective heq
      apply Fin.ext
      have hval := congrArg Fin.val hfin
      dsimp at hval
      omega

/-- The ordered mask pair map is surjective. -/
theorem orderedMaskPairMap_surjective
    {remaining selected : ℕ}
    (mask : Finset (Fin (remaining + selected)))
    (hselected : mask.card = selected)
    (hremaining : (Finset.univ \ mask).card = remaining) :
    Function.Surjective
      (orderedMaskPairMap mask hselected hremaining) := by
  intro target
  by_cases hmem : target ∈ mask
  · let index : Fin selected :=
      (mask.orderIsoOfFin hselected).symm ⟨target, hmem⟩
    let slot : Fin (remaining + selected) :=
      ⟨index.val, by omega⟩
    refine ⟨slot, ?_⟩
    rw [orderedMaskPairMap_selected mask hselected
      hremaining slot index.isLt]
    change mask.orderEmbOfFin hselected index = target
    exact congrArg Subtype.val
      ((mask.orderIsoOfFin hselected).apply_symm_apply
        ⟨target, hmem⟩)
  · have hcomp : target ∈ Finset.univ \ mask := by
      simp [hmem]
    let index : Fin remaining :=
      ((Finset.univ \ mask).orderIsoOfFin hremaining).symm
        ⟨target, hcomp⟩
    let slot : Fin (remaining + selected) :=
      ⟨selected + index.val, by omega⟩
    refine ⟨slot, ?_⟩
    have hslot : selected ≤ slot.val := by
      dsimp [slot]
      omega
    rw [orderedMaskPairMap_remaining mask hselected
      hremaining slot hslot]
    have hindex :
        (⟨slot.val - selected, by omega⟩ : Fin remaining) =
          index := by
      apply Fin.ext
      dsimp [slot]
      omega
    rw [hindex]
    exact congrArg Subtype.val
      (((Finset.univ \ mask).orderIsoOfFin hremaining).apply_symm_apply
        ⟨target, hcomp⟩)

/-- The selected-first/complement-last slot ordering as a genuine
permutation. -/
noncomputable def orderedMaskPairPerm
    {remaining selected : ℕ}
    (mask : Finset (Fin (remaining + selected)))
    (hselected : mask.card = selected)
    (hremaining : (Finset.univ \ mask).card = remaining) :
    Equiv.Perm (Fin (remaining + selected)) :=
  Equiv.ofBijective
    (orderedMaskPairMap mask hselected hremaining)
    ⟨orderedMaskPairMap_injective mask hselected hremaining,
      orderedMaskPairMap_surjective mask hselected hremaining⟩

/-- The tail slots of this permutation are exactly the unselected
pair slots in their increasing order. -/
theorem orderedMaskPairPerm_tail
    {remaining selected : ℕ}
    (mask : Finset (Fin (remaining + selected)))
    (hselected : mask.card = selected)
    (hremaining : (Finset.univ \ mask).card = remaining)
    (slot : Fin remaining) :
    orderedMaskPairPerm mask hselected hremaining
        ⟨selected + slot.val, by omega⟩ =
      (Finset.univ \ mask).orderEmbOfFin
        hremaining slot := by
  change orderedMaskPairMap mask hselected hremaining
      ⟨selected + slot.val, by omega⟩ = _
  have hslot : selected ≤
      (⟨selected + slot.val, by omega⟩ :
        Fin (remaining + selected)).val := by
    dsimp
    omega
  rw [orderedMaskPairMap_remaining mask hselected
    hremaining _ hslot]
  congr 1
  apply Fin.ext
  simp

/-- The initial block of the ordered permutation is exactly the
specified wire mask. -/
theorem orderedMaskPairPerm_initialCupMask
    {remaining selected : ℕ}
    (mask : Finset (Fin (remaining + selected)))
    (hselected : mask.card = selected)
    (hremaining : (Finset.univ \ mask).card = remaining) :
    (orderedMaskPairPerm mask hselected hremaining).finsetCongr
        (initialCupMask remaining selected) = mask := by
  ext target
  rw [Equiv.finsetCongr_apply, Finset.map_eq_image]
  constructor
  · intro h
    obtain ⟨slot, hslot, heq⟩ := Finset.mem_image.mp h
    have hlt : slot.val < selected :=
      (Finset.mem_filter.mp hslot).2
    change orderedMaskPairMap mask hselected hremaining
      slot = target at heq
    rw [orderedMaskPairMap_selected mask hselected
      hremaining slot hlt] at heq
    exact heq ▸ Finset.orderEmbOfFin_mem mask hselected _
  · intro htarget
    obtain ⟨slot, heq⟩ := orderedMaskPairMap_surjective
      mask hselected hremaining target
    have hlt : slot.val < selected := by
      by_contra hnot
      have hcomp : orderedMaskPairMap mask hselected
          hremaining slot ∉ mask := by
        rw [orderedMaskPairMap_remaining mask hselected
          hremaining slot (Nat.le_of_not_lt hnot)]
        have hmem := Finset.orderEmbOfFin_mem
          (Finset.univ \ mask) hremaining
          (⟨slot.val - selected, by omega⟩ : Fin remaining)
        exact (Finset.mem_sdiff.mp hmem).2
      exact hcomp (heq ▸ htarget)
    exact Finset.mem_image.mpr
      ⟨slot, by simp [initialCupMask, hlt], heq⟩

end SymPlGH.Algorithm.Pfaffian.Gaussian
