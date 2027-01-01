module

public import SymPlGH.FiniteType.TwoMarkGadgets

/-!
# Parallel powers of exact-degree two-mark tables

Section 6 (parallel powers at the two marks) and Section 43.

Gluing `k + 1` copies of a connected two-mark ordered boundary graph at its
two marks gives a connected two-mark ordered boundary graph whose marks have
`k + 1` times the degrees and whose table is the `(k + 1)`-st entrywise power
(`ordinaryExactTables_pow`). Hence flatness of the exact tables at degree
`(k + 1) h` implies flatness at degree `h` (`OrdinaryExactFlat.of_mul`): a
test at any positive multiple of the period of a sheet suffices for the
boundary criterion of Section 7.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.FiniteType

open PlanarHom SymPlGH SymPlGH.Algorithm.Pfaffian
open scoped Classical

namespace Gad

/-- The degree of a terminal of the gadget of a two-mark ordered graph is the
degree of the corresponding mark. -/
theorem ofOrdered_deg {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin 2 ⊕ V) E)
    (D : OrderedBoundaryDrawing G) (b : Bool) :
    (ofOrdered G D).deg b = G.degree (.inl (finTwoEquiv.symm b)) := by
  show (G.reindex (Equiv.sumCongr finTwoEquiv (Equiv.refl V)) (Equiv.refl E)).degree (.inl b) = _
  rw [degree_eq_sum, degree_eq_sum]
  simp only [MultiGraph.reindex, Equiv.refl_symm, Equiv.refl_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  have key : ∀ u : Fin 2 ⊕ V,
      ((Equiv.sumCongr finTwoEquiv (Equiv.refl V)) u = .inl b) ↔ u = .inl (finTwoEquiv.symm b) := by
    intro u
    rw [← Equiv.eq_symm_apply]
    rfl
  simp only [key]
  convert rfl

/-- A connected two-mark ordered graph gives a connected gadget. -/
theorem ofOrdered_conn {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin 2 ⊕ V) E)
    (D : OrderedBoundaryDrawing G) (h : GraphConnected G) : (ofOrdered G D).Conn := by
  intro u
  have := eqvGen_map G (ofOrdered G D).G (Equiv.sumCongr finTwoEquiv (Equiv.refl V)) id
    (fun _ => rfl) (fun _ => rfl) (h (.inl 0) ((Equiv.sumCongr finTwoEquiv (Equiv.refl V)).symm u))
  have e : (Equiv.sumCongr finTwoEquiv (Equiv.refl V))
      ((Equiv.sumCongr finTwoEquiv (Equiv.refl V)).symm u) = u := Equiv.apply_symm_apply _ u
  rw [e] at this
  exact this

end Gad

variable {C K : Type} [Fintype C] [Field K]

/-- **Parallel powers of exact tables**: the `(k + 1)`-st entrywise power of a
connected two-mark table with both marks of degree `h` is a connected
two-mark table with both marks of degree `(k + 1) h`. -/
theorem ordinaryExactTables_pow {M : Matrix C C K} {h : ℕ} {t : Matrix C C K}
    (ht : t ∈ ordinaryExactTables M h) (k : ℕ) :
    (Matrix.of fun x y => t x y ^ (k + 1)) ∈ ordinaryExactTables M ((k + 1) * h) := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, hconn, hdeg, rfl⟩ := ht
  let A := (Gad.ofOrdered G D).rep k
  refine ⟨A.I, A.E, inferInstance, inferInstance, A.toGraph, A.toGraph_drawing,
    A.toGraph_connected (Gad.conn_rep (Gad.ofOrdered_conn G D hconn) k), fun i => ?_, ?_⟩
  · rw [Gad.toGraph_degree, Gad.deg_rep, Gad.ofOrdered_deg, Equiv.symm_apply_apply, hdeg]
  · ext x y
    simp only [Matrix.of_apply]
    rw [Gad.toGraph_value, Gad.sig_rep, Gad.ofOrdered_sig]
    simp

/-- **Flatness at a multiple of the degree gives flatness at the degree.** -/
theorem OrdinaryExactFlat.of_mul {M : Matrix C C K} {h : ℕ} (k : ℕ)
    (hflat : OrdinaryExactFlat M ((k + 1) * h)) : OrdinaryExactFlat M h := by
  intro t ht a b ha hb
  have hp := hflat _ (ordinaryExactTables_pow ht k) a b
    (by simpa using pow_ne_zero (k + 1) ha) (by simpa using pow_ne_zero (k + 1) hb)
  simp only [Matrix.of_apply, ← div_pow] at hp
  exact hp.of_pow (Nat.succ_ne_zero k)

end SymPlGH.FiniteType
