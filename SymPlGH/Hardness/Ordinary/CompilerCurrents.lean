module

public import SymPlGH.Hardness.Ordinary.CompilerSplit

/-!
# Currents at the vertices of a graph (Lemma 38.1)

See Lemma 38.1.

The ends at a vertex `w` are the weight (`none`), the edges leaving `w`
and the edges entering `w` (a loop counts twice). `prod_edges_regroup`
rewrites a product over edges of a factor at each end as a product over
vertices of the factors at their ends, and `hidden_vertex_sum` evaluates the
hidden sums: `Σ_A Π_w Π_{ends} U_{ω_w}(A_w, c) = Π_w h [g_w = ω_w]`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH PlanarHom
open scoped BigOperators Classical

variable {W E : Type} [Fintype W] [Fintype E] (G : PlanarHom.MultiGraph W E)

/-- The ends at a vertex: the weight and the two kinds of incidences. -/
def endsAt (w : W) : Finset (Option (E ⊕ E)) :=
  insert none ((Finset.univ.filter fun e => G.src e = w).image (fun e => some (Sum.inl e)) ∪
    (Finset.univ.filter fun e => G.dst e = w).image (fun e => some (Sum.inr e)))

/-- The current of an end: the weight current `k w`, the outer label of the
other end of an edge. -/
def endCurrent {O : Type} (ω k : W → O) (w : W) : Option (E ⊕ E) → O
  | none => k w
  | some (Sum.inl e) => ω (G.dst e)
  | some (Sum.inr e) => ω (G.src e)

/-- **Regrouping by ends**: a product over edges of one factor at each end
and one factor per vertex is a product over vertices of the factors at its
ends. -/
theorem prod_edges_regroup {O : Type} (ω k : W → O) (f : W → O → ℂ) :
    (∏ w, f w (k w)) * ∏ e, f (G.src e) (ω (G.dst e)) * f (G.dst e) (ω (G.src e)) =
      ∏ w, ∏ t ∈ endsAt G w, f w (endCurrent G ω k w t) := by
  rw [Finset.prod_mul_distrib]
  have h1 : ∏ e, f (G.src e) (ω (G.dst e)) =
      ∏ w, ∏ e ∈ Finset.univ.filter (fun e => G.src e = w), f w (ω (G.dst e)) := by
    rw [← Finset.prod_fiberwise Finset.univ G.src]
    refine Finset.prod_congr rfl fun w _ => Finset.prod_congr rfl fun e he => ?_
    rw [(Finset.mem_filter.mp he).2]
  have h2 : ∏ e, f (G.dst e) (ω (G.src e)) =
      ∏ w, ∏ e ∈ Finset.univ.filter (fun e => G.dst e = w), f w (ω (G.src e)) := by
    rw [← Finset.prod_fiberwise Finset.univ G.dst]
    refine Finset.prod_congr rfl fun w _ => Finset.prod_congr rfl fun e he => ?_
    rw [(Finset.mem_filter.mp he).2]
  rw [h1, h2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [endsAt, Finset.prod_insert (by simp), Finset.prod_union]
  · rw [Finset.prod_image (by intro a _ b _ h; simpa using h),
      Finset.prod_image (by intro a _ b _ h; simpa using h)]
    simp only [endCurrent]
  · rw [Finset.disjoint_left]
    intro t ht1 ht2
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp ht1
    obtain ⟨b, -, hb⟩ := Finset.mem_image.mp ht2
    simp at hb

end SymPlGH.Hardness.Ordinary
