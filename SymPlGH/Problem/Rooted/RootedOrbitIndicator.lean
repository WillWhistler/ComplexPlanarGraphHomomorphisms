module

public import SymPlGH.Problem.Rooted.RootedOrbit

/-!
# Indicators of planar rooted orbit classes

Each pair of different planar orbit classes has a coordinate of the
fixed rooted profile that separates it. A normalized difference is
one on the target class and zero at one outside colour. Multiplying
these finitely many factors gives the exact class indicator.

This is the algebraic interpolation identity.
Realizing products as planar root joins is a separate graph operation.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open scoped Classical

/-- A representative of an orbit class lies in that class. -/
theorem orbitClassOf_out {q : ℕ} (P : Presentation q)
    (c : OrbitClass P) :
    orbitClassOf P (Quotient.out c) = c :=
  Quotient.out_eq c

/-- The coordinate indexed by a target-class representative and an
outside colour is normalized to one at the representative and zero
at that outside colour. -/
noncomputable def orbitClassFactor {q : ℕ}
    (P : Presentation q) (c : OrbitClass P)
    (outside colour : Fin q) : P.field.K :=
  let representative := Quotient.out c
  let pair := (representative, outside)
  (orbitCoordinate P pair colour - orbitCoordinate P pair outside) /
    (orbitCoordinate P pair representative -
      orbitCoordinate P pair outside)

private theorem representative_not_equivalent_outside {q : ℕ}
    (P : Presentation q) (c : OrbitClass P)
    (outside : Fin q) (houtside : orbitClassOf P outside ≠ c) :
    ¬ OrbitEquivalent P (Quotient.out c) outside := by
  intro hequiv
  apply houtside
  have h := (orbitClassOf_eq_iff P (Quotient.out c) outside).mpr
    hequiv
  exact h.symm.trans (orbitClassOf_out P c)

private theorem orbitClassFactor_denominator_ne_zero {q : ℕ}
    (P : Presentation q) (c : OrbitClass P)
    (outside : Fin q) (houtside : orbitClassOf P outside ≠ c) :
    orbitCoordinate P (Quotient.out c, outside) (Quotient.out c) -
      orbitCoordinate P (Quotient.out c, outside) outside ≠ 0 := by
  apply sub_ne_zero.mpr
  exact orbitCoordinate_separates P (Quotient.out c) outside
    (representative_not_equivalent_outside P c outside houtside)

/-- Every factor is one throughout the target orbit class. -/
theorem orbitClassFactor_eq_one {q : ℕ}
    (P : Presentation q) (c : OrbitClass P)
    (outside colour : Fin q)
    (houtside : orbitClassOf P outside ≠ c)
    (hcolour : orbitClassOf P colour = c) :
    orbitClassFactor P c outside colour = 1 := by
  unfold orbitClassFactor
  have hequiv : OrbitEquivalent P colour (Quotient.out c) :=
    (orbitClassOf_eq_iff P colour (Quotient.out c)).mp
      (hcolour.trans (orbitClassOf_out P c).symm)
  change (orbitCoordinate P (Quotient.out c, outside) colour -
      orbitCoordinate P (Quotient.out c, outside) outside) /
      (orbitCoordinate P (Quotient.out c, outside) (Quotient.out c) -
        orbitCoordinate P (Quotient.out c, outside) outside) = 1
  rw [orbitCoordinate_eq_of_equivalent P
    (Quotient.out c, outside) hequiv]
  exact div_self (orbitClassFactor_denominator_ne_zero P c
    outside houtside)

/-- The factor indexed by a colour vanishes at that colour. -/
theorem orbitClassFactor_self {q : ℕ}
    (P : Presentation q) (c : OrbitClass P)
    (outside : Fin q) :
    orbitClassFactor P c outside outside = 0 := by
  simp [orbitClassFactor]

/-- A finite product of planar rooted-value differences. -/
noncomputable def orbitClassIndicator {q : ℕ}
    (P : Presentation q) (c : OrbitClass P)
    (colour : Fin q) : P.field.K := by
  classical
  exact ∏ outside ∈ (Finset.univ : Finset (Fin q)).filter
      (fun outside => orbitClassOf P outside ≠ c),
      orbitClassFactor P c outside colour

/-- The product is exactly the indicator of the chosen planar orbit
class, including empty colour domains. -/
theorem orbitClassIndicator_eq_indicator {q : ℕ}
    (P : Presentation q) (c : OrbitClass P)
    (colour : Fin q) :
    orbitClassIndicator P c colour =
      if orbitClassOf P colour = c then 1 else 0 := by
  classical
  by_cases hcolour : orbitClassOf P colour = c
  · simp only [ite_eq_left hcolour]
    unfold orbitClassIndicator
    apply Finset.prod_eq_one
    intro outside houtside
    exact orbitClassFactor_eq_one P c outside colour
      (Finset.mem_filter.mp houtside).2 hcolour
  · simp only [ite_eq_right hcolour]
    unfold orbitClassIndicator
    apply Finset.prod_eq_zero
      (Finset.mem_filter.mpr ⟨Finset.mem_univ colour, hcolour⟩)
    exact orbitClassFactor_self P c colour

end SymPlGH.GHStatement
