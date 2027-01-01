module

public import SymPlGH.Problem.Rooted.RootedCostedRecovery
public import SymPlGH.Reduction.StructuredFiniteQuery
public import Mathlib.Tactic

/-!
# Selecting arbitrary colour sets by planar orbit-class pins

For a connected rooted host, its rooted value is constant on each
planar orbit class. The contribution of any fixed set of colours is
therefore a fixed linear combination of complete orbit-class
contributions. The coefficients are the proportions of each class
inside the selected set; they are nonzero-denominator elements of the
exact characteristic-zero presentation field.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open scoped Classical

noncomputable section

/-- The colours whose orbit class is `c`. -/
def orbitFiber {q : ℕ} (P : Presentation q)
    (c : OrbitClass P) : Finset (Fin q) :=
  Finset.univ.filter (fun colour => orbitClassOf P colour = c)

/-- Every orbit fibre is nonempty. -/
theorem orbitFiber_nonempty {q : ℕ} (P : Presentation q)
    (c : OrbitClass P) : (orbitFiber P c).Nonempty := by
  exact ⟨Quotient.out c, by
    simp [orbitFiber, orbitClassOf_out]⟩

/-- The size of an orbit fibre is nonzero in the field. -/
theorem orbitFiber_card_cast_ne_zero {q : ℕ}
    (P : Presentation q) (c : OrbitClass P) :
    ((orbitFiber P c).card : P.field.K) ≠ 0 := by
  letI : CharZero P.field.K :=
    Algebra.charZero_of_charZero ℚ P.field.K
  have hpos := (orbitFiber_nonempty P c).card_pos
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)

/-- The rooted value is constant on an orbit class when the host is
connected, as required by the definition of planar orbit equivalence. -/
theorem rootedValueAt_eq_classRepresentative {q : ℕ}
    (P : Presentation q) (input : PlaneGraphInput)
    (root : Fin input.val.vertices)
    (hconnected : (input.val.toGraph
      (Classical.choose input.property)).Preconnected)
    (c : OrbitClass P) (colour : Fin q)
    (hcolour : orbitClassOf P colour = c) :
    rootedValueAt P input root colour =
      rootedValueAt P input root (Quotient.out c) := by
  have hequiv : OrbitEquivalent P colour (Quotient.out c) :=
    (orbitClassOf_eq_iff P colour (Quotient.out c)).mp
      (hcolour.trans (orbitClassOf_out P c).symm)
  exact hequiv ⟨input, root, hconnected⟩

/-- A complete orbit pin is its class size times one representative's
rooted value. -/
theorem orbitClassRootedValue_eq_card_mul {q : ℕ}
    (P : Presentation q) (input : PlaneGraphInput)
    (root : Fin input.val.vertices)
    (hconnected : (input.val.toGraph
      (Classical.choose input.property)).Preconnected)
    (c : OrbitClass P) :
    orbitClassRootedValue P input root c =
      ((orbitFiber P c).card : P.field.K) *
        rootedValueAt P input root (Quotient.out c) := by
  unfold orbitClassRootedValue
  rw [← Finset.sum_filter]
  change ∑ colour ∈ orbitFiber P c,
      rootedValueAt P input root colour = _
  have hconst : ∀ colour ∈ orbitFiber P c,
      rootedValueAt P input root colour =
        rootedValueAt P input root (Quotient.out c) := by
    intro colour hmem
    exact rootedValueAt_eq_classRepresentative P input root
      hconnected c colour (Finset.mem_filter.mp hmem).2
  rw [Finset.sum_congr rfl hconst]
  simp [nsmul_eq_mul]

/-- The exact proportion of one orbit class lying in a selected set
of colours. -/
def orbitClassSelectionWeight {q : ℕ}
    (P : Presentation q) (selected : Finset (Fin q))
    (c : OrbitClass P) : P.field.K :=
  ((selected ∩ orbitFiber P c).card : P.field.K) /
    ((orbitFiber P c).card : P.field.K)

/-- Orbit-class pinning recovers the root-colour restriction to any
fixed subset on a connected planar host. -/
theorem rootedValueAt_sum_selected_eq_weighted_orbits {q : ℕ}
    (P : Presentation q) (input : PlaneGraphInput)
    (root : Fin input.val.vertices)
    (hconnected : (input.val.toGraph
      (Classical.choose input.property)).Preconnected)
    (selected : Finset (Fin q)) :
    (∑ colour ∈ selected, rootedValueAt P input root colour) =
      ∑ c : OrbitClass P,
        orbitClassSelectionWeight P selected c *
          orbitClassRootedValue P input root c := by
  classical
  have hpartition :
      (∑ colour ∈ selected, rootedValueAt P input root colour) =
        ∑ c : OrbitClass P,
          ∑ colour ∈ selected,
            if orbitClassOf P colour = c then
              rootedValueAt P input root colour else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro colour _
    simp
  rw [hpartition]
  apply Finset.sum_congr rfl
  intro c _
  rw [← Finset.sum_filter]
  have hfilter : selected.filter
      (fun colour => orbitClassOf P colour = c) =
        selected ∩ orbitFiber P c := by
    ext colour
    simp [orbitFiber]
  rw [hfilter]
  have hconst : ∀ colour ∈ selected ∩ orbitFiber P c,
      rootedValueAt P input root colour =
        rootedValueAt P input root (Quotient.out c) := by
    intro colour hmem
    exact rootedValueAt_eq_classRepresentative P input root
      hconnected c colour
      (Finset.mem_filter.mp (Finset.mem_inter.mp hmem).2).2
  rw [Finset.sum_congr rfl hconst]
  rw [orbitClassRootedValue_eq_card_mul P input root hconnected c]
  simp only [orbitClassSelectionWeight]
  rw [← mul_assoc,
    div_mul_cancel₀ _ (orbitFiber_card_cast_ne_zero P c)]
  simp [nsmul_eq_mul]

end
end SymPlGH.GHStatement
