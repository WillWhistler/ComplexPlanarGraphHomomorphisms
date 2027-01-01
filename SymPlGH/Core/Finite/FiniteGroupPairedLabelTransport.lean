module

public import SymPlGH.Core.Finite.FiniteGroupRootedGaugeEquiv

/-!
# Transport of inverse-labelled pairs

A renumbering that commutes with edge reversal transports the exact
paired-label assignment space. The construction does not require the
reversal maps to be involutions; that fact belongs to its graph client.
-/

@[expose] public section

namespace SymPlGH.Core

variable {D E G : Type} [Group G]

/-- Relabel inverse-paired darts along a reversal-preserving
equivalence of dart carriers. -/
def pairedLabelsTransport
    (renumber : D ≃ E)
    (reverseD : D → D) (reverseE : E → E)
    (hreverse : ∀ dart,
      renumber (reverseD dart) = reverseE (renumber dart)) :
    RankedRootedTree.PairedLabels reverseD G ≃
      RankedRootedTree.PairedLabels reverseE G where
  toFun labels :=
    ⟨fun dart => labels.1 (renumber.symm dart), by
      intro dart
      have htransport :
          renumber.symm (reverseE dart) =
            reverseD (renumber.symm dart) := by
        apply renumber.injective
        simpa using (hreverse (renumber.symm dart)).symm
      change labels.1 (renumber.symm (reverseE dart)) =
        (labels.1 (renumber.symm dart))⁻¹
      rw [htransport]
      exact labels.2 (renumber.symm dart)⟩
  invFun labels :=
    ⟨fun dart => labels.1 (renumber dart), by
      intro dart
      change labels.1 (renumber (reverseD dart)) =
        (labels.1 (renumber dart))⁻¹
      rw [hreverse dart]
      exact labels.2 (renumber dart)⟩
  left_inv := by
    intro labels
    apply Subtype.ext
    funext dart
    simp
  right_inv := by
    intro labels
    apply Subtype.ext
    funext dart
    simp

/-- The transported labels read the labels at the renumbered dart. -/
@[simp] theorem pairedLabelsTransport_apply
    (renumber : D ≃ E)
    (reverseD : D → D) (reverseE : E → E)
    (hreverse : ∀ dart,
      renumber (reverseD dart) = reverseE (renumber dart))
    (labels : RankedRootedTree.PairedLabels reverseD G)
    (dart : E) :
    (pairedLabelsTransport renumber reverseD reverseE
      hreverse labels).1 dart =
        labels.1 (renumber.symm dart) := rfl

/-- The inverse transport reads the labels at the renumbered dart. -/
@[simp] theorem pairedLabelsTransport_symm_apply
    (renumber : D ≃ E)
    (reverseD : D → D) (reverseE : E → E)
    (hreverse : ∀ dart,
      renumber (reverseD dart) = reverseE (renumber dart))
    (labels : RankedRootedTree.PairedLabels reverseE G)
    (dart : D) :
    ((pairedLabelsTransport renumber reverseD reverseE
      hreverse).symm labels).1 dart =
        labels.1 (renumber dart) := rfl

end SymPlGH.Core
