module

public import SymPlGH.Algorithm.Pfaffian.GaussianCanonicalFockMaskExpansion
public import SymPlGH.Algorithm.Pfaffian.MatchingSelectionProperties

/-!
# Even cardinality of a canonical Fock principal mask

Every unselected wire mode contributes its two physical endpoints.
The complement of a canonical wire-cup mask therefore has exactly
twice as many positions as unselected wire modes, with an explicit
equivalence between these finite index sets.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian.Gaussian

open SymPlGH.Algorithm.Pfaffian
open scoped Classical

/-- The canonical pair index of the mode of `(pair, slot)` is `pair`. -/
theorem canonicalPairIndex_blockIndexEquiv
    {m : ℕ} (pair : Fin m × Fin 2) :
    canonicalPairIndex (blockIndexEquiv m pair) = pair.1 := by
  rcases pair with ⟨pair, endpoint⟩
  fin_cases endpoint <;> simp

/-- One physical endpoint of every unselected wire mode, retaining
the endpoint's within-pair bit. -/
noncomputable def canonicalFockOutsideMaskEquiv
    {m : ℕ} (mask : Finset (Fin m)) :
    {mode : Fin (2 * m) //
      mode ∈ canonicalFockModesOutsideMask mask} ≃
      {pair : Fin m // pair ∉ mask} × Fin 2 where
  toFun mode :=
    let pair := (blockIndexEquiv m).symm mode.val
    (⟨pair.1, by
      have hmem : canonicalPairIndex mode.val ∉ mask := by
        simpa [canonicalFockModesOutsideMask] using mode.property
      have hidx : canonicalPairIndex mode.val = pair.1 := by
        calc
          canonicalPairIndex mode.val =
              canonicalPairIndex (blockIndexEquiv m pair) := by
                rw [Equiv.apply_symm_apply]
          _ = pair.1 := canonicalPairIndex_blockIndexEquiv pair
      simpa only [← hidx] using hmem⟩,
      pair.2)
  invFun pair :=
    ⟨blockIndexEquiv m (pair.1.val, pair.2), by
      simp [canonicalFockModesOutsideMask,
        canonicalPairIndex_blockIndexEquiv,
        pair.1.property]⟩
  left_inv mode := by
    apply Subtype.ext
    simp
  right_inv pair := by
    apply Prod.ext
    · apply Subtype.ext
      simp
    · simp

/-- The principal index count is twice the number of unselected
wire modes. This is the explicit even-cardinality witness used by
odd-block Pfaffian vanishing. -/
theorem canonicalFockModesOutsideMask_card_twice
    {m : ℕ} (mask : Finset (Fin m)) :
    (canonicalFockModesOutsideMask mask).card =
      2 * Fintype.card {pair : Fin m // pair ∉ mask} := by
  calc
    (canonicalFockModesOutsideMask mask).card =
        Fintype.card {mode : Fin (2 * m) //
          mode ∈ canonicalFockModesOutsideMask mask} := by simp
    _ = Fintype.card ({pair : Fin m // pair ∉ mask} × Fin 2) :=
      Fintype.card_congr (canonicalFockOutsideMaskEquiv mask)
    _ = _ := by simp [Fintype.card_prod, Nat.mul_comm]

end SymPlGH.Algorithm.Pfaffian.Gaussian
