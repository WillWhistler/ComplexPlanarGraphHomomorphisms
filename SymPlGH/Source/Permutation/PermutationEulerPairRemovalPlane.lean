module

public import SymPlGH.Source.Permutation.PermutationEulerBound

/-!
# Removing one edge from a plane permutation system

The Euler equality of a finite rotation and an involutive edge pairing
survives removal of one paired edge. Fixed points of the pairing represent
edges that have already been removed; they remain in the rotation carrier.
This makes the statement useful for spanning ribbon subgraphs, including
loops and bridges.
-/

@[expose] public section

namespace SymPlGH.Source.Permutation

open Equiv Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A plane two-permutation system stays plane when one paired edge is
removed. This is the equality case of the neutral Euler bound. -/
theorem eulerOrbitEquality_removeInvolutionPair
    (rotation pairing : Equiv.Perm α)
    (hinvolution : pairing * pairing = 1)
    (point : α) (hmoved : pairing point ≠ point)
    (hplane :
      (orbitCount rotation : ℤ) +
          (orbitCount (rotation * pairing) : ℤ) -
          (pairing.supportFinset.card / 2 : ℕ) =
        2 * ((eulerComponentSystem rotation pairing).componentCount : ℤ)) :
    let reduced := removeInvolutionPair pairing point
    (orbitCount rotation : ℤ) +
        (orbitCount (rotation * reduced) : ℤ) -
        (reduced.supportFinset.card / 2 : ℕ) =
      2 * ((eulerComponentSystem rotation reduced).componentCount : ℤ) := by
  dsimp only
  let partner := pairing point
  let reduced := removeInvolutionPair pairing point
  let oldSystem := eulerComponentSystem rotation pairing
  let reducedSystem := eulerComponentSystem rotation reduced
  have hdistinct : point ≠ partner := hmoved.symm
  have hreducedInvolution : reduced * reduced = 1 :=
    removeInvolutionPair_mul_self hinvolution hmoved
  have hbound := euler_orbit_bound rotation reduced hreducedInvolution
  have hfacePermutation :
      rotation * pairing =
        (rotation * reduced) * Equiv.swap point partner := by
    simp only [reduced, partner, removeInvolutionPair]
    rw [mul_assoc, mul_assoc, Equiv.swap_mul_self, mul_one]
  have hsupportHalf :=
    removeInvolutionPair_support_half_add_one hinvolution hmoved
  have hsupportHalfInt :
      ((reduced.supportFinset.card / 2 : ℕ) : ℤ) + 1 =
        (pairing.supportFinset.card / 2 : ℕ) := by
    exact_mod_cast hsupportHalf
  have hrestoreSystem : reducedSystem.swapRight point partner = oldSystem := by
    apply PermutationSystem.ext
    · rfl
    · simp only [reducedSystem, oldSystem,
        PermutationSystem.swapRight_right,
        eulerComponentSystem_right, partner, reduced]
      exact swap_mul_removeInvolutionPair hinvolution point
  have holdConnected : oldSystem.Connected point partner := by
    have h := oldSystem.connected_right_apply point
    simpa only [oldSystem, eulerComponentSystem_right, partner] using h
  by_cases hreducedConnected : reducedSystem.Connected point partner
  · have hnewConnected :
        (reducedSystem.swapRight point partner).Connected point partner := by
      simpa only [hrestoreSystem] using holdConnected
    have hcomponentCount :
        oldSystem.componentCount = reducedSystem.componentCount := by
      have h := reducedSystem.componentCount_swapRight_eq_of_connected
        hreducedConnected hnewConnected
      simpa only [hrestoreSystem] using h
    by_cases hsameFace : (rotation * reduced).SameCycle point partner
    · have hfaceCount :
          orbitCount (rotation * pairing) =
            orbitCount (rotation * reduced) + 1 := by
        rw [hfacePermutation]
        exact orbitCount_mul_swap_of_sameCycle hdistinct hsameFace
      have hfaceCountInt :
          (orbitCount (rotation * pairing) : ℤ) =
            (orbitCount (rotation * reduced) : ℤ) + 1 := by
        exact_mod_cast hfaceCount
      change
        (orbitCount rotation : ℤ) +
            (orbitCount (rotation * reduced) : ℤ) -
            (reduced.supportFinset.card / 2 : ℕ) =
          2 * (reducedSystem.componentCount : ℤ)
      change
        (orbitCount rotation : ℤ) +
            (orbitCount (rotation * pairing) : ℤ) -
            (pairing.supportFinset.card / 2 : ℕ) =
          2 * (oldSystem.componentCount : ℤ) at hplane
      omega
    · have hfaceCount :
          orbitCount (rotation * pairing) + 1 =
            orbitCount (rotation * reduced) := by
        rw [hfacePermutation]
        exact orbitCount_mul_swap_of_not_sameCycle hsameFace
      have hfaceCountInt :
          (orbitCount (rotation * pairing) : ℤ) + 1 =
            (orbitCount (rotation * reduced) : ℤ) := by
        exact_mod_cast hfaceCount
      change
        (orbitCount rotation : ℤ) +
            (orbitCount (rotation * reduced) : ℤ) -
            (reduced.supportFinset.card / 2 : ℕ) =
          2 * (reducedSystem.componentCount : ℤ)
      change
        (orbitCount rotation : ℤ) +
            (orbitCount (rotation * pairing) : ℤ) -
            (pairing.supportFinset.card / 2 : ℕ) =
          2 * (oldSystem.componentCount : ℤ) at hplane
      change
        (orbitCount rotation : ℤ) +
            (orbitCount (rotation * reduced) : ℤ) -
            (reduced.supportFinset.card / 2 : ℕ) ≤
          2 * (reducedSystem.componentCount : ℤ) at hbound
      omega
  · have hnotSameFace :
        ¬ (rotation * reduced).SameCycle point partner := by
      intro hsame
      apply hreducedConnected
      exact reducedSystem.connected_of_mul_sameCycle
        (by simpa only [reducedSystem,
            eulerComponentSystem_left, eulerComponentSystem_right] using hsame)
    have hfaceCount :
        orbitCount (rotation * pairing) + 1 =
          orbitCount (rotation * reduced) := by
      rw [hfacePermutation]
      exact orbitCount_mul_swap_of_not_sameCycle hnotSameFace
    have hfaceCountInt :
        (orbitCount (rotation * pairing) : ℤ) + 1 =
          (orbitCount (rotation * reduced) : ℤ) := by
      exact_mod_cast hfaceCount
    have hcomponentCount :
        oldSystem.componentCount + 1 = reducedSystem.componentCount := by
      have h := reducedSystem.componentCount_swapRight_add_one_of_not_connected
        hreducedConnected
      simpa only [hrestoreSystem] using h
    have hcomponentCountInt :
        (oldSystem.componentCount : ℤ) + 1 =
          (reducedSystem.componentCount : ℤ) := by
      exact_mod_cast hcomponentCount
    change
      (orbitCount rotation : ℤ) +
          (orbitCount (rotation * reduced) : ℤ) -
          (reduced.supportFinset.card / 2 : ℕ) =
        2 * (reducedSystem.componentCount : ℤ)
    change
      (orbitCount rotation : ℤ) +
          (orbitCount (rotation * pairing) : ℤ) -
          (pairing.supportFinset.card / 2 : ℕ) =
        2 * (oldSystem.componentCount : ℤ) at hplane
    omega

/-- Any partial edge pairing of a plane two-permutation system is again
plane. A partial pairing may either preserve an original edge pair or fix
both of its darts. The proof removes the missing pairs one at a time. -/
theorem eulerOrbitEquality_of_partialPairing
    (rotation full part : Equiv.Perm α)
    (hfullInvolution : full * full = 1)
    (hpartial : ∀ point, part point = point ∨ part point = full point)
    (hfullPlane :
      (orbitCount rotation : ℤ) +
          (orbitCount (rotation * full) : ℤ) -
          (full.supportFinset.card / 2 : ℕ) =
        2 * ((eulerComponentSystem rotation full).componentCount : ℤ)) :
    (orbitCount rotation : ℤ) +
        (orbitCount (rotation * part) : ℤ) -
        (part.supportFinset.card / 2 : ℕ) =
      2 * ((eulerComponentSystem rotation part).componentCount : ℤ) := by
  suffices hrec :
      ∀ supportCard (full part : Equiv.Perm α),
        full.supportFinset.card = supportCard →
        full * full = 1 →
        (∀ point, part point = point ∨ part point = full point) →
        (orbitCount rotation : ℤ) +
            (orbitCount (rotation * full) : ℤ) -
            (full.supportFinset.card / 2 : ℕ) =
          2 * ((eulerComponentSystem rotation full).componentCount : ℤ) →
        (orbitCount rotation : ℤ) +
            (orbitCount (rotation * part) : ℤ) -
            (part.supportFinset.card / 2 : ℕ) =
          2 * ((eulerComponentSystem rotation part).componentCount : ℤ)
    from hrec full.supportFinset.card full part rfl
      hfullInvolution hpartial hfullPlane
  intro supportCard
  induction supportCard using Nat.strongRecOn with
  | ind supportCard ih =>
      intro full part hcard hinvolution hrestrict hplane
      by_cases heq : full = part
      · subst part
        exact hplane
      · have hex : ∃ point, full point ≠ part point := by
          by_contra hnot
          push Not at hnot
          exact heq (Equiv.ext hnot)
        obtain ⟨point, hdiff⟩ := hex
        have hpartialFix : part point = point := by
          rcases hrestrict point with hfix | hsame
          · exact hfix
          · exact False.elim (hdiff hsame.symm)
        have hmoved : full point ≠ point := by
          intro hfix
          exact hdiff (hfix.trans hpartialFix.symm)
        have hpartnerFix : part (full point) = full point := by
          rcases hrestrict (full point) with hfix | hsame
          · exact hfix
          · have hpair : part (full point) = point := by
              rw [hsame, involution_apply_apply hinvolution]
            have hsamePoint : full point = point :=
              part.injective (hpair.trans hpartialFix.symm)
            exact False.elim (hmoved hsamePoint)
        let reduced := removeInvolutionPair full point
        have hreduceInvolution : reduced * reduced = 1 :=
          removeInvolutionPair_mul_self hinvolution hmoved
        have hreduceCard : reduced.supportFinset.card < supportCard := by
          rw [← hcard]
          exact removeInvolutionPair_support_card_lt hinvolution hmoved
        have hreduceRestriction :
            ∀ other, part other = other ∨ part other = reduced other := by
          intro other
          by_cases hfirst : other = point
          · subst other
            exact Or.inl hpartialFix
          · by_cases hsecond : other = full point
            · subst other
              exact Or.inl hpartnerFix
            · rcases hrestrict other with hfix | hsame
              · exact Or.inl hfix
              · exact Or.inr (hsame.trans
                  (removeInvolutionPair_apply_other hfirst hsecond).symm)
        have hreducePlane :=
          eulerOrbitEquality_removeInvolutionPair
            rotation full hinvolution point hmoved hplane
        exact ih reduced.supportFinset.card hreduceCard
          reduced part rfl hreduceInvolution hreduceRestriction
          hreducePlane

/-- Keep precisely the paired edges whose two darts lie in `selected`.
The selected set must contain either both darts of an edge or neither. -/
def partialInvolution
    (full : Equiv.Perm α)
    (hinvolution : full * full = 1)
    (selected : Finset α)
    (hstable : ∀ point, full point ∈ selected ↔ point ∈ selected) :
    Equiv.Perm α where
  toFun := fun point => if point ∈ selected then full point else point
  invFun := fun point => if point ∈ selected then full point else point
  left_inv := by
    intro point
    by_cases hpoint : point ∈ selected
    · have hmate := (hstable point).2 hpoint
      simp [hpoint, hmate, involution_apply_apply hinvolution]
    · simp [hpoint]
  right_inv := by
    intro point
    by_cases hpoint : point ∈ selected
    · have hmate := (hstable point).2 hpoint
      simp [hpoint, hmate, involution_apply_apply hinvolution]
    · simp [hpoint]

omit [Fintype α] in
/-- The partial involution applies the full involution on the selected set and fixes the rest. -/
@[simp]
theorem partialInvolution_apply
    (full : Equiv.Perm α)
    (hinvolution : full * full = 1)
    (selected : Finset α)
    (hstable : ∀ point, full point ∈ selected ↔ point ∈ selected)
    (point : α) :
    partialInvolution full hinvolution selected hstable point =
      if point ∈ selected then full point else point :=
  rfl

end SymPlGH.Source.Permutation
