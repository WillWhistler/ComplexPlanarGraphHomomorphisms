module

public import SymPlGH.Paper.FacesRingOfFourBowties
public import SymPlGH.Paper.StarTriangle

/-!
# Lemma 16.6 (the matrix `Y₂`), clauses (c) and (d)

* (c) `bowtieRing_degree_terminal`, `bowtieRing_terminal_neutral`: the two terminals of the ring of
  four bowties have degree `2h` for the period `h`, so they are neutral; with
  `classTwoMark_bowtieRing`, the value on twin classes of the ring is `m⁷ t¹⁰ Y₂`.
* (d) `dual_cd`: if the value of the ring is torsion, the slices of `H` commute; in particular they
  commute if `D` has finite type. The slices are the printed `S_a` (`StarTriangle.slice`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Faces

open PlanarHom SymPlGH PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly
open SymPlGH.Hardness.Ordinary SymPlGH.FiniteType SymPlGH.Evaluation.Parity
open scoped BigOperators Classical Matrix

/-- Both terminals of the ring of four bowties have degree `2h`. -/
theorem bowtieRing_degree_terminal {h : ℕ} (hh : 1 ≤ h) (t : Fin 2) :
    (bowtieRing h).degree (.inl t) = 2 * h := by
  unfold PlanarHom.MultiGraph.degree
  rw [card_src, card_dst]
  fin_cases t <;> simp [Fin.sum_univ_succ, ringSides, ringMult] <;> omega

/-- Both terminals of the ring of four bowties are neutral: their degrees are divisible by the
period. -/
theorem bowtieRing_terminal_neutral {h : ℕ} (hh : 1 ≤ h) (t : Fin 2) :
    h ∣ (bowtieRing h).degree (.inl t) := by
  rw [bowtieRing_degree_terminal hh t]
  exact Dvd.intro_left 2 rfl

variable {q : ℕ} {P : Presentation q} (L : OrdLift P) (hdiag : ∀ a, L.core a a = 1)

/-- **Lemma 16.6(c), (d).** (c) For the slices of `H`, the value on twin classes of the ring of four
bowties at the indices `(a', a)` of its terminals is `m⁷ t¹⁰ Y₂(a, a')`, and both terminals of the
ring are neutral. (d) If the value of the ring is torsion, the slices of `H` commute; in particular
they commute if `D` has finite type. -/
theorem dual_cd :
    (∀ pin : Fin 2 → Fin L.order, classTwoMark L (bowtieRing L.period) pin =
      (L.order : ℂ) ^ 7 * (L.rowSize : ℂ) ^ 10 * (triangleDataOfLift L hdiag).B2 (pin 1) (pin 0)) ∧
    (∀ t : Fin 2, L.period ∣ (bowtieRing L.period).degree (.inl t)) ∧
    (HasTorsionRatios (bowtieRingValue L) →
      ∀ a b, Commute (StarTriangle.slice L.core a) (StarTriangle.slice L.core b)) ∧
    (OrdinaryFRT P.interaction.table →
      ∀ a b, Commute (StarTriangle.slice L.core a) (StarTriangle.slice L.core b)) := by
  have e : ∀ c, (triangleDataOfLift L hdiag).U c = (StarTriangle.slice L.core c).map star :=
    fun c => StarTriangle.triangleSlice_eq_map_star L.core (triangleDataOfLift L hdiag).symmetric c
  refine ⟨classTwoMark_bowtieRing L hdiag,
    fun t => bowtieRing_terminal_neutral L.toPeriodicLift.period_pos t, fun htor a b => ?_,
    fun frt a b => ?_⟩
  · have h := slices_commute_of_bowtieRing_torsion L hdiag htor a b
    rw [e, e] at h
    exact (StarTriangle.commute_map_star_iff _ _).mp h
  · have h := slices_commute_of_ordinaryFRT L hdiag frt a b
    rw [e, e] at h
    exact (StarTriangle.commute_map_star_iff _ _).mp h

end SymPlGH.Paper.Faces
