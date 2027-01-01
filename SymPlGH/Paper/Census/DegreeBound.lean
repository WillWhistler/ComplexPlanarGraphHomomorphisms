module

public import SymPlGH.Paper.Census.CoreInterfaces
public import SymPlGH.Paper.Census.OperationsBasic

/-!
# A core has few vertices

Section 50.4. Every edge occurrence has two ends, so the degrees of a valid code add up to twice
the number of its edge occurrences; when every degree is at least three, `3 V ≤ 2 E`
(`degreeBound`).
-/

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

/-- Counting the members of a list by the value of a function below `n`. -/
theorem sum_length_filter (n : ℕ) (f : ℕ × ℕ → ℕ) (l : List (ℕ × ℕ)) (hl : ∀ p ∈ l, f p < n) :
    ∑ v ∈ Finset.range n, (l.filter fun p => f p = v).length = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : f a < n := hl a (List.mem_cons_self ..)
    have ih' := ih (fun p hp => hl p (List.mem_cons_of_mem _ hp))
    simp only [List.filter_cons, List.length_cons]
    have : ∀ v, (if decide (f a = v) = true then (a :: l.filter fun p => f p = v)
        else l.filter fun p => f p = v).length =
        (l.filter fun p => f p = v).length + if f a = v then 1 else 0 := by
      intro v
      by_cases h : f a = v <;> simp [h]
    simp only [this, Finset.sum_add_distrib, ih', Finset.sum_ite_eq, Finset.mem_range, ha,
      ↓reduceIte]

/-- **Few vertices** (Section 50.4): `3 V ≤ 2 E` when every degree is at least three. -/
theorem degreeBound : DegreeBoundStatement := by
  intro g hg hcore
  have hmem := (valid_iff_mem g).mp hg
  have h1 := sum_length_filter g.vertices (fun p => p.1) g.edges (fun p hp => (hmem p hp).1)
  have h2 := sum_length_filter g.vertices (fun p => p.2) g.edges (fun p hp => (hmem p hp).2)
  have hsum : ∑ _v ∈ Finset.range g.vertices, 3 ≤
      ∑ v ∈ Finset.range g.vertices, ((g.edges.filter fun p => p.1 = v).length +
        (g.edges.filter fun p => p.2 = v).length) :=
    Finset.sum_le_sum fun v hv => hcore.2.2 v (Finset.mem_range.mp hv)
  rw [Finset.sum_add_distrib, h1, h2, Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
  omega

end SymPlGH.Paper.Census
