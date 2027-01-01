module

public import SymPlGH.Paper.Census.Census

/-!
# Connected multigraphs with at most thirteen edges that are not plane

Section 50.4. Every multigraph isomorphic to a representative of the census has a value of `C₈`
in `Ω`, an even `t₄` for all harmonic vectors and a `t₃` divisible by four on its radical. Every
connected multigraph with at most thirteen edges that is not plane is isomorphic to a
representative; so it has at least nine edges, and it has the value and the two parities.

* `isPlane_of_isEmpty`: a multigraph without edges is plane.
* `rep_parities`: the two parities and the value on a multigraph isomorphic to a representative.
* `connected_atMostThirteen`: a connected multigraph with at most thirteen edges that is not plane
  has at least nine edges, a value of `C₈` in `Ω` and the two parities.
-/

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.OrderEight SymPlGH.Paper.Example

/-- A multigraph without edges is plane: its vertices are distinct points of a line. -/
theorem isPlane_of_isEmpty {V E : Type} [Fintype V] [IsEmpty E] (G : MultiGraph V E) :
    G.IsPlane := by
  classical
  refine ⟨{ point := fun v => (((Fintype.equivFin V v : ℕ) : ℝ), 0)
            point_injective := ?_
            curve := fun e => isEmptyElim e
            curve_zero := fun e => isEmptyElim e
            curve_one := fun e => isEmptyElim e
            interior_injective := fun e => isEmptyElim e
            interior_avoids := fun e => isEmptyElim e }⟩
  intro u w h
  have h1 := congrArg Prod.fst h
  simp only [Nat.cast_inj] at h1
  exact (Fintype.equivFin V).injective (Fin.ext h1)

/-- **The value and the two parities on a multigraph isomorphic to a representative** of the census. -/
theorem rep_parities {n : ℕ} {R : GraphCode} (hR : R ∈ levelOf n) (hRv : R.Valid)
    {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E)
    (hiso : MultiGraph.Iso G (R.toGraph hRv)) :
    IsGaussValue (partitionFunction G orderEight) ∧ FourCutsEvenAt G ∧ ThreeCutsDivisibleAt G := by
  have h₁ : 9 ≤ n := by
    by_contra h
    rw [levelOf_small n (by omega)] at hR
    simp at hR
  have h₂ : n ≤ 13 := by
    by_contra h
    rw [levelOf_large n (by omega)] at hR
    simp at hR
  obtain ⟨hR', h4, h3⟩ := par_all n h₁ h₂ R hR
  have hiso' : MultiGraph.Iso G (R.toGraph hR') := hiso
  have hp := isoParities G (R.toGraph hR') hiso'
  have h4G : FourCutsEvenAt G := hp.1.2 h4
  have h3G : ThreeCutsDivisibleAt G := hp.2.2 h3
  exact ⟨valueOfParities G h4G h3G, h4G, h3G⟩

/-- **Connected multigraphs with at most thirteen edges that are not plane** (Section 50.4): such a
multigraph has at least nine edges, a value of `C₈` in `Ω`, an even `t₄` for all harmonic vectors
and a `t₃` divisible by four on its radical. -/
theorem connected_atMostThirteen {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : MultiGraph V E) (hc : MultiGraph.Connected G) (hnp : ¬ G.IsPlane)
    (h₂ : Fintype.card E ≤ 13) :
    9 ≤ Fintype.card E ∧ IsGaussValue (partitionFunction G orderEight) ∧ FourCutsEvenAt G ∧
      ThreeCutsDivisibleAt G := by
  have h₁ : 1 ≤ Fintype.card E := by
    by_contra h
    have : IsEmpty E := Fintype.card_eq_zero_iff.mp (by omega)
    exact hnp (isPlane_of_isEmpty G)
  obtain ⟨R, hR, hRv, hiso⟩ := exists_rep G hc hnp h₁ h₂
  have h9 : 9 ≤ Fintype.card E := by
    by_contra h
    rw [levelOf_small _ (by omega)] at hR
    simp at hR
  exact ⟨h9, rep_parities hR hRv G hiso⟩

end SymPlGH.Paper.Census
