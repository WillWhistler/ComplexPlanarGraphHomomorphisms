module

public import SymPlGH.Problem.Masked.MaskedAnnulusSeed
public import SymPlGH.Problem.Placed.PlacedUnaryOpenRead

/-!
# Annulus stationarity from actual finite type

The alternating star is an eigenvector by finite actual
four-port type. Finite actual two-port type supplies the radial
moment. A placed neutral unary can supply the mask.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.MaskedAnnulusLayer

open SymPlGH Matrix
open scoped Classical BigOperators Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- Both power families are actual over the given marked palette.
Their two fixed raw-type hypotheses determine the exact annulus
eigenvalue in the given row and column coordinates. -/
theorem annulus_stationarity (embed : P.field.K →+* ℂ)
    (torsion : ∀ x y, embed (P.block x y) ^ R.leftOrder = 1)
    (hadamard : (Matrix.of fun a b => embed (P.block a b)).IsHadamard)
    (mask : Fin P.rightFields.length) (common : R.rightOrder = R.leftOrder)
    (neutralMask : R.right_grade mask = 0)
    (S : Finset (Fin q)) (live : S.Nonempty)
    (maskRead : ∀ j, embed (P.rightFields.get mask j) = if j ∈ S then 1 else 0)
    (finiteTwo : (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => false)).Finite)
    (finiteFour : (ResidueBoundaryGadget.rays R (fun _ : Fin 4 => false)).Finite) :
    let H := Matrix.of fun a b => embed (P.block a b)
    maskedAnnulusGram H S *ᵥ alternatingFourStar H =
      ((q : ℂ)^5 * (S.card : ℂ)^3) • alternatingFourStar H := by
  have radial := finite_radialPowerRays embed torsion mask common neutralMask S maskRead finiteTwo
  have orbit := finite_annulusOrbit mask common neutralMask embed torsion S maskRead
    (seed common) (seed_alternatingCurrent common) finiteFour
  simp_rw [embed_seed embed torsion common] at orbit
  let H := Matrix.of fun a b => embed (P.block a b)
  have moment := maskedRadial_fourthMoment_of_finiteRays H hadamard S live radial
  obtain ⟨j,active⟩ := live
  simpa only [Fintype.card_fin] using maskedAnnulus_mulStar_of_fourthMoment
    H hadamard S ⟨j,active⟩ moment orbit

end SymPlGH.TwoSorted.MaskedAnnulusLayer

namespace SymPlGH.TwoSorted.PlacedUnaryPalette

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- The one-label palette for an already placed grade-zero right field. -/
def singletonNeutralRight (table : Fin r → P.field.K)
    (placed : PlacedUnaryField R true 0 (table ∘ rightUnaryIndex)) : PlacedUnaryPalette R where
  leftFields := []
  rightFields := [table]
  left_grade := fun j => Fin.elim0 j
  right_grade := fun _ => ⟨0,R.rightPositive⟩
  leftPlacement := fun j => Fin.elim0 j
  rightPlacement := fun j => by
    change Fin 1 at j
    have only : j = 0 := Subsingleton.elim _ _
    subst j
    change PlacedUnaryField R true ((0 : ℕ) : ZMod (R.shoreOrder true)) (table ∘ rightUnaryIndex)
    rw [Nat.cast_zero]
    exact placed

/-- The unique right label in the one-field palette. -/
def singletonNeutralRightLabel (table : Fin r → P.field.K)
    (placed : PlacedUnaryField R true 0 (table ∘ rightUnaryIndex)) :
    Fin (singletonNeutralRight table placed).presentation.rightFields.length :=
  ⟨0,by change 0 < 1; decide⟩

end SymPlGH.TwoSorted.PlacedUnaryPalette

namespace SymPlGH.TwoSorted.MaskedAnnulusLayer

open SymPlGH Matrix
open scoped Classical BigOperators Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

open SymPlGH.TwoSorted.PlacedUnaryPalette (singletonNeutralRight singletonNeutralRightLabel)

end SymPlGH.TwoSorted.MaskedAnnulusLayer
