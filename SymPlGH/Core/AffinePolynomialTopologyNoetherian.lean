module

public import SymPlGH.Core.AffinePolynomialTopology
public import SymPlGH.Core.NoetherianFiniteConnectedComponents

/-!
# Noetherianity of the finite-coordinate polynomial topology

For finitely many coordinates, closed affine subsets obey the
descending chain condition because their vanishing ideals are
ascending in the Noetherian polynomial ring. This upgrades the
sequence-stabilization theorem to a Noetherian-space
instance, allowing finite connected-component arguments.
-/

@[expose] public section

namespace SymPlGH

variable {ι K : Type*} [Field K] [Finite ι]

/-- The polynomial topology on affine space is Noetherian. -/
theorem affinePolynomialTopology_noetherian :
    @TopologicalSpace.NoetherianSpace (ι → K)
      (affinePolynomialTopology ι K) := by
  letI : TopologicalSpace (ι → K) := affinePolynomialTopology ι K
  apply (TopologicalSpace.noetherianSpace_tfae (ι → K)).out 1 2 |>.mpr
  let f : TopologicalSpace.Closeds (ι → K) →
      Ideal (MvPolynomial ι K) :=
    fun C => vanishingIdeal (C : Set (ι → K))
  have hWellFounded : WellFounded
      (fun C D : TopologicalSpace.Closeds (ι → K) => f C > f D) :=
    InvImage.wf f (wellFounded_gt :
      WellFounded ((· > ·) : Ideal (MvPolynomial ι K) →
        Ideal (MvPolynomial ι K) → Prop))
  refine hWellFounded.mono ?_
  intro C D hCD
  have hle : f D ≤ f C := by
    intro p hp x hx
    exact hp x (hCD.le hx)
  have hne : f D ≠ f C := by
    intro heq
    have hclosedC : polynomialClosure (C : Set (ι → K)) = C :=
      (isClosed_affinePolynomialTopology_iff _).mp C.2
    have hclosedD : polynomialClosure (D : Set (ι → K)) = D :=
      (isClosed_affinePolynomialTopology_iff _).mp D.2
    have hSets : (C : Set (ι → K)) = D := by
      calc
        (C : Set (ι → K)) = polynomialClosure C := hclosedC.symm
        _ = polynomialClosure D :=
          polynomialClosure_eq_of_vanishingIdeal_eq heq.symm
        _ = D := hclosedD
    exact (ne_of_lt hCD) (SetLike.coe_injective hSets)
  exact lt_of_le_of_ne hle hne

end SymPlGH
