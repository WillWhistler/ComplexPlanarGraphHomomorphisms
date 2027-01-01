module

public import SymPlGH.Problem.Mixed.MixedPowerDiamondFrame

/-!
# The degree increments of the four powered arms

The left outer vertex receives both copies of its own source
power. Each chord end receives one arm from each source.
The private vertices of the chord retain their degrees.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal
open scoped Classical BigOperators

variable {I E : Type} [Fintype E] (copies : Fin 4 → ℕ) (G : TwoTerminal I E)

private theorem degree_incidence {V D : Type} [Fintype D] (G : MultiGraph V D) (v : V) :
    G.degree v = ∑ e : D, ((if G.src e = v then 1 else 0) + (if G.dst e = v then 1 else 0)) := by
  simp only [PlanarHom.MultiGraph.degree, Finset.card_filter, Finset.sum_add_distrib]

/-- Each outside vertex receives the two powers at its own source. -/
theorem mixedPowerDiamond_degree_terminal (b : Bool) :
    (mixedPowerDiamond copies G).degree (.inl b) =
      if b then copies 2 + copies 3 else copies 0 + copies 1 := by
  rw [degree_incidence, Fintype.sum_sum_type, Fintype.sum_sigma]
  have off (v : Bool ⊕ I) : oppositeDiamondChordVertex v ≠ .inl b := by
    cases v <;> simp [oppositeDiamondChordVertex]
  cases b <;> simp [mixedPowerDiamond, off, Fin.sum_univ_succ]

/-- Each old chord end gets exactly one arm from each outside source. -/
theorem mixedPowerDiamond_degree_centre (b : Bool) :
    (mixedPowerDiamond copies G).degree (.inr (.inl b)) =
      (if b then copies 1 + copies 3 else copies 0 + copies 2) + G.degree (.inl b) := by
  rw [degree_incidence, Fintype.sum_sum_type, Fintype.sum_sigma, degree_incidence G]
  have on (v : Bool ⊕ I) : oppositeDiamondChordVertex v = .inr (.inl b) ↔ v = .inl b := by
    cases v <;> simp [oppositeDiamondChordVertex]
  cases b <;> simp [mixedPowerDiamond, on, Fin.sum_univ_succ] <;>
    exact Finset.sum_congr rfl (fun e _ => by split_ifs <;> rfl)

/-- Each private chord vertex keeps its original degree. -/
theorem mixedPowerDiamond_degree_private (i : I) :
    (mixedPowerDiamond copies G).degree (.inr (.inr i)) = G.degree (.inr i) := by
  rw [degree_incidence, Fintype.sum_sum_type, Fintype.sum_sigma, degree_incidence G]
  have on (v : Bool ⊕ I) : oppositeDiamondChordVertex v = .inr (.inr i) ↔ v = .inr i := by
    cases v <;> simp [oppositeDiamondChordVertex]
  simp [mixedPowerDiamond,on]
  exact Finset.sum_congr rfl (fun e _ => by split_ifs <;> rfl)

end SymPlGH.TwoSorted
