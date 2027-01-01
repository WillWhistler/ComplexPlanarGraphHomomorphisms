module

public import SymPlGH.Algorithm.Pfaffian.MatchingCycleSign

/-!
# A cyclic matching change with unaffected pairs

The one-cycle sign calculation extends to a cycle occupying the first
`k` pair slots of a larger ordered matching. The remaining `r` pair
slots are fixed by the cycle rotation. This local permutation has sign
`-1` for positive `k`, independently of the number of unaffected pairs.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open Finset
open scoped Classical

noncomputable section

/-- Split the first `2*k` vertices from the `2*r` unaffected vertices. -/
def frontCycleSplit (k r : ℕ) :
    Fin (2 * k) ⊕ Fin (2 * r) ≃ Fin (2 * (k + r)) :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- Rotate the first `2*k` vertices and fix the remaining `2*r`. -/
def frontCycleRotation (k r : ℕ) :
    Equiv.Perm (Fin (2 * (k + r))) :=
  (frontCycleSplit k r).permCongr
    (Equiv.Perm.sumCongr (finRotate (2 * k)) 1)

/-- On the front block, the local rotation is the one-step cyclic
rotation of that block. -/
theorem frontCycleRotation_front (k r : ℕ) (position : Fin (2 * k)) :
    frontCycleRotation k r (frontCycleSplit k r (.inl position)) =
      frontCycleSplit k r (.inl (finRotate (2 * k) position)) := by
  simp [frontCycleRotation]

/-- Every vertex in the unaffected block is fixed. -/
theorem frontCycleRotation_tail (k r : ℕ) (position : Fin (2 * r)) :
    frontCycleRotation k r (frontCycleSplit k r (.inr position)) =
      frontCycleSplit k r (.inr position) := by
  simp [frontCycleRotation]

/-- The first vertex of a front pair is in the rotated block. -/
theorem frontCycleSplit_front_first (k r : ℕ) (i : Fin k) :
    frontCycleSplit k r (.inl (blockFirst i)) =
      blockFirst (Fin.castAdd r i) := by
  apply Fin.ext
  simp [frontCycleSplit, blockFirst, Fin.castAdd]

/-- The second vertex of a front pair is in the rotated block. -/
theorem frontCycleSplit_front_second (k r : ℕ) (i : Fin k) :
    frontCycleSplit k r (.inl (blockSecond i)) =
      blockSecond (Fin.castAdd r i) := by
  apply Fin.ext
  simp [frontCycleSplit, blockSecond, Fin.castAdd]

/-- A local rotation sends the first vertex of a changed pair to its
second vertex. -/
theorem frontCycleRotation_front_first (k r : ℕ) (i : Fin k) :
    frontCycleRotation k r (blockFirst (Fin.castAdd r i)) =
      blockSecond (Fin.castAdd r i) := by
  rw [← frontCycleSplit_front_first, frontCycleRotation_front,
    finRotate_blockFirst, frontCycleSplit_front_second]

/-- A local rotation sends the second vertex of a changed pair to the
first vertex of the next pair, wrapping at the end. -/
theorem frontCycleRotation_front_second (k r : ℕ) (i : Fin k) :
    frontCycleRotation k r (blockSecond (Fin.castAdd r i)) =
      blockFirst (Fin.castAdd r (finRotate k i)) := by
  rw [← frontCycleSplit_front_second, frontCycleRotation_front,
    finRotate_blockSecond, frontCycleSplit_front_first]

/-- The first vertex of an unaffected pair lies in the tail block. -/
theorem frontCycleSplit_tail_first (k r : ℕ) (i : Fin r) :
    frontCycleSplit k r (.inr (blockFirst i)) =
      blockFirst (Fin.natAdd k i) := by
  apply Fin.ext
  simp [frontCycleSplit, blockFirst, Fin.natAdd]
  omega

/-- The second vertex of an unaffected pair lies in the tail block. -/
theorem frontCycleSplit_tail_second (k r : ℕ) (i : Fin r) :
    frontCycleSplit k r (.inr (blockSecond i)) =
      blockSecond (Fin.natAdd k i) := by
  apply Fin.ext
  simp [frontCycleSplit, blockSecond, Fin.natAdd]
  omega

/-- The cycle rotation fixes both vertices of every unaffected pair. -/
theorem frontCycleRotation_tail_first (k r : ℕ) (i : Fin r) :
    frontCycleRotation k r (blockFirst (Fin.natAdd k i)) =
      blockFirst (Fin.natAdd k i) := by
  rw [← frontCycleSplit_tail_first, frontCycleRotation_tail]

/-- The front cycle rotation fixes the second slots of the tail pairs. -/
theorem frontCycleRotation_tail_second (k r : ℕ) (i : Fin r) :
    frontCycleRotation k r (blockSecond (Fin.natAdd k i)) =
      blockSecond (Fin.natAdd k i) := by
  rw [← frontCycleSplit_tail_second, frontCycleRotation_tail]

/-- One positive alternating cycle changes the vertex permutation sign
by `-1`, even when other matched pairs remain fixed. -/
theorem sign_frontCycleRotation (k r : ℕ) (hk : 0 < k) :
    Equiv.Perm.sign (frontCycleRotation k r) = -1 := by
  rw [frontCycleRotation, Equiv.Perm.sign_permCongr,
    Equiv.Perm.sign_sumCongr, sign_finRotate_even k hk]
  simp

/-- The ordered matching signs across a local cycle differ by the odd
cycle rotation and by the products of their oriented edge directions. -/
theorem matchingSign_frontCycleRotation
    {K : Type} {k r e : ℕ}
    (edges : Fin e → Edge K (2 * (k + r)))
    (σ : Equiv.Perm (Fin (2 * (k + r))))
    (firstChoice secondChoice : Fin (k + r) → Fin e)
    (hk : 0 < k) :
    matchingSign edges σ firstChoice *
      matchingSign edges (σ * frontCycleRotation k r) secondChoice =
      -(∏ i : Fin (k + r),
          directionSign (edges (firstChoice i))
            (σ (blockFirst i)) (σ (blockSecond i))) *
        (∏ i : Fin (k + r),
          directionSign (edges (secondChoice i))
            ((σ * frontCycleRotation k r) (blockFirst i))
            ((σ * frontCycleRotation k r) (blockSecond i))) := by
  have hsignUnits :
      Equiv.Perm.sign σ * Equiv.Perm.sign σ = 1 := by
    calc
      Equiv.Perm.sign σ * Equiv.Perm.sign σ =
          Equiv.Perm.sign σ * Equiv.Perm.sign σ⁻¹ := by
            rw [Equiv.Perm.sign_inv]
      _ = Equiv.Perm.sign (σ * σ⁻¹) := (map_mul _ _ _).symm
      _ = 1 := by simp
  have hsign :
      ((Equiv.Perm.sign σ : ℤˣ) : ℤ) *
        ((Equiv.Perm.sign σ : ℤˣ) : ℤ) = 1 :=
    congrArg (fun unit : ℤˣ => (unit : ℤ)) hsignUnits
  unfold matchingSign
  rw [map_mul, sign_frontCycleRotation k r hk]
  simp only [Units.val_mul, Units.val_neg, Units.val_one]
  let a : ℤ := ∏ i : Fin (k + r),
    directionSign (edges (firstChoice i))
      (σ (blockFirst i)) (σ (blockSecond i))
  let b : ℤ := ∏ i : Fin (k + r),
    directionSign (edges (secondChoice i))
      ((σ * frontCycleRotation k r) (blockFirst i))
      ((σ * frontCycleRotation k r) (blockSecond i))
  let s : ℤ := ((Equiv.Perm.sign σ : ℤˣ) : ℤ)
  change (s * a) * ((s * -1) * b) = -a * b
  calc
    (s * a) * ((s * -1) * b) = (s * s) * (-a * b) := by ring
    _ = -a * b := by rw [hsign]; ring

/-- The local cyclic sign law for the two intrinsic perfect-set signs.
The unaffected pair slots may be shared by the two selections; their
direction-sign factors can subsequently be cancelled. -/
theorem matchingSetSign_frontCycleRotation
    {K : Type} {k r e : ℕ}
    (edges : Fin e → Edge K (2 * (k + r)))
    (σ : Equiv.Perm (Fin (2 * (k + r))))
    (firstChoice secondChoice : Fin (k + r) → Fin e)
    (hfirst : IsMatchingChoice edges σ firstChoice)
    (hsecond : IsMatchingChoice edges
      (σ * frontCycleRotation k r) secondChoice)
    (hk : 0 < k) :
    matchingSetSign edges (selectedEdges firstChoice)
        (matchingChoice_perfectSelection edges σ firstChoice hfirst) *
      matchingSetSign edges (selectedEdges secondChoice)
        (matchingChoice_perfectSelection edges
          (σ * frontCycleRotation k r) secondChoice hsecond) =
      -(∏ i : Fin (k + r),
          directionSign (edges (firstChoice i))
            (σ (blockFirst i)) (σ (blockSecond i))) *
        (∏ i : Fin (k + r),
          directionSign (edges (secondChoice i))
            ((σ * frontCycleRotation k r) (blockFirst i))
            ((σ * frontCycleRotation k r) (blockSecond i))) := by
  let firstRep : OrderedRepresentation edges (selectedEdges firstChoice) :=
    ⟨(σ, firstChoice), hfirst, rfl⟩
  let secondRep : OrderedRepresentation edges (selectedEdges secondChoice) :=
    ⟨(σ * frontCycleRotation k r, secondChoice), hsecond, rfl⟩
  have hfirstSign : matchingSign edges σ firstChoice =
      matchingSetSign edges (selectedEdges firstChoice)
        (matchingChoice_perfectSelection edges σ firstChoice hfirst) :=
    matchingSign_eq_matchingSetSign edges (selectedEdges firstChoice)
      (matchingChoice_perfectSelection edges σ firstChoice hfirst) firstRep
  have hsecondSign :
      matchingSign edges (σ * frontCycleRotation k r) secondChoice =
        matchingSetSign edges (selectedEdges secondChoice)
          (matchingChoice_perfectSelection edges
            (σ * frontCycleRotation k r) secondChoice hsecond) :=
    matchingSign_eq_matchingSetSign edges (selectedEdges secondChoice)
      (matchingChoice_perfectSelection edges
        (σ * frontCycleRotation k r) secondChoice hsecond) secondRep
  rw [← hfirstSign, ← hsecondSign]
  exact matchingSign_frontCycleRotation edges σ firstChoice secondChoice hk

/-- The edge-direction factor contributed by the first `k` pair slots. -/
def frontPairDirectionProduct
    {K : Type} (k r e : ℕ)
    (edges : Fin e → Edge K (2 * (k + r)))
    (σ : Equiv.Perm (Fin (2 * (k + r))))
    (choice : Fin (k + r) → Fin e) : ℤ :=
  ∏ i : Fin k,
    directionSign (edges (choice (Fin.castAdd r i)))
      (σ (blockFirst (Fin.castAdd r i)))
      (σ (blockSecond (Fin.castAdd r i)))

/-- If the two ordered matchings agree on all unaffected pair slots,
their direction signs there cancel. The relative intrinsic sign is
minus the product of the edge directions on the changed cycle alone. -/
theorem matchingSetSign_frontCycle_cancel_tail
    {K : Type} {k r e : ℕ}
    (edges : Fin e → Edge K (2 * (k + r)))
    (σ : Equiv.Perm (Fin (2 * (k + r))))
    (firstChoice secondChoice : Fin (k + r) → Fin e)
    (hfirst : IsMatchingChoice edges σ firstChoice)
    (hsecond : IsMatchingChoice edges
      (σ * frontCycleRotation k r) secondChoice)
    (hk : 0 < k)
    (htail : ∀ i : Fin r,
      secondChoice (Fin.natAdd k i) = firstChoice (Fin.natAdd k i)) :
    matchingSetSign edges (selectedEdges firstChoice)
        (matchingChoice_perfectSelection edges σ firstChoice hfirst) *
      matchingSetSign edges (selectedEdges secondChoice)
        (matchingChoice_perfectSelection edges
          (σ * frontCycleRotation k r) secondChoice hsecond) =
      -frontPairDirectionProduct k r e edges σ firstChoice *
        frontPairDirectionProduct k r e edges
          (σ * frontCycleRotation k r) secondChoice := by
  let firstDir : Fin (k + r) → ℤ := fun i =>
    directionSign (edges (firstChoice i))
      (σ (blockFirst i)) (σ (blockSecond i))
  let secondDir : Fin (k + r) → ℤ := fun i =>
    directionSign (edges (secondChoice i))
      ((σ * frontCycleRotation k r) (blockFirst i))
      ((σ * frontCycleRotation k r) (blockSecond i))
  have htailDir (i : Fin r) :
      secondDir (Fin.natAdd k i) = firstDir (Fin.natAdd k i) := by
    simp only [secondDir, firstDir, Equiv.Perm.mul_apply,
      frontCycleRotation_tail_first, frontCycleRotation_tail_second,
      htail i]
  have htailProduct :
      (∏ i : Fin r, firstDir (Fin.natAdd k i)) *
        (∏ i : Fin r, secondDir (Fin.natAdd k i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    rw [htailDir]
    exact directionSign_sq_one (edges (firstChoice (Fin.natAdd k i)))
      (σ (blockFirst (Fin.natAdd k i)))
      (σ (blockSecond (Fin.natAdd k i)))
  have hsign := matchingSetSign_frontCycleRotation
    edges σ firstChoice secondChoice hfirst hsecond hk
  change _ = -(∏ i : Fin (k + r), firstDir i) *
    (∏ i : Fin (k + r), secondDir i) at hsign
  rw [Fin.prod_univ_add, Fin.prod_univ_add] at hsign
  change _ =
    -((frontPairDirectionProduct k r e edges σ firstChoice) *
      (∏ i : Fin r, firstDir (Fin.natAdd k i))) *
    ((frontPairDirectionProduct k r e edges
        (σ * frontCycleRotation k r) secondChoice) *
      (∏ i : Fin r, secondDir (Fin.natAdd k i))) at hsign
  calc
    _ =
        -((frontPairDirectionProduct k r e edges σ firstChoice) *
          (∏ i : Fin r, firstDir (Fin.natAdd k i))) *
          ((frontPairDirectionProduct k r e edges
            (σ * frontCycleRotation k r) secondChoice) *
            (∏ i : Fin r, secondDir (Fin.natAdd k i))) := hsign
    _ = -frontPairDirectionProduct k r e edges σ firstChoice *
          frontPairDirectionProduct k r e edges
            (σ * frontCycleRotation k r) secondChoice := by
      calc
        _ = -(
          frontPairDirectionProduct k r e edges σ firstChoice *
          frontPairDirectionProduct k r e edges
            (σ * frontCycleRotation k r) secondChoice) *
          ((∏ i : Fin r, firstDir (Fin.natAdd k i)) *
            (∏ i : Fin r, secondDir (Fin.natAdd k i))) := by ring
        _ = _ := by rw [htailProduct]; ring

end
end SymPlGH.Algorithm.Pfaffian
