module

public import SymPlGH.FiniteType.ExactPowers
public import SymPlGH.FiniteType.SortedConnect

/-!
# Parallel powers of sorted exact-degree two-mark tables

Section 6 (parallel powers at the two marks), sorted mode. A sorted exact table
of a connected graph with a sort alternating along every edge is the plain value of the double
table (`typed_eq_untyped_of_rooted`), hence an ordinary exact table of the double table read on
row colours; the ordinary parallel powers (`ordinaryExactTables_pow`) are again connected, so they
carry an alternating sort (`exists_sort_of_rooted`). With an edge between equal sorts the table is
zero.

* `sortedExactTables_pow`: a nonzero sorted exact table at degree `h` has its `(k + 1)`-st
  entrywise power among the sorted exact tables at degree `(k + 1) h`.
* `SortedExactFlat.of_mul`: flatness at degree `(k + 1) h` gives flatness at degree `h`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.FiniteType

open PlanarHom SymPlGH SymPlGH.Algorithm.Pfaffian
open scoped Classical

variable {L R K : Type} [Fintype L] [Fintype R] [Field K]

/-- **Parallel powers of sorted exact tables.** -/
theorem sortedExactTables_pow {B : Matrix L R K} {h : ℕ} {t : Matrix L L K}
    (ht : t ∈ sortedExactTables B h) (live : t ≠ 0) (k : ℕ) :
    (Matrix.of fun x y => t x y ^ (k + 1)) ∈ sortedExactTables B ((k + 1) * h) := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, hconn, hdeg, sort, rfl⟩ := ht
  have rooted : ∀ u, ∃ i, Relation.EqvGen (EndpointStep G.src G.dst) (.inl i) u :=
    fun u => ⟨0, hconn _ u⟩
  have fits : ∀ (x y : L) (i : Fin 2), shoreOf (![Sum.inl x, Sum.inl y] i : L ⊕ R) =
      Sum.elim (fun _ => (0 : Fin 2)) sort (.inl i) := by
    intro x y i
    fin_cases i <;> rfl
  by_cases proper : ∀ e, Sum.elim (fun _ => (0 : Fin 2)) sort (G.src e) ≠
      Sum.elim (fun _ => (0 : Fin 2)) sort (G.dst e)
  · have plain (x y : L) := typed_eq_untyped_of_rooted B G rooted _ proper
      ![Sum.inl x, Sum.inl y] (fits x y)
    have ord : (Matrix.of fun u v => boundaryGraphValue G (fun _ => doubleTable B)
        (fun _ => 1) ![u, v]) ∈ ordinaryExactTables (doubleTable B) h :=
      ⟨V, E, inferInstance, inferInstance, G, ⟨D⟩, hconn, hdeg, rfl⟩
    obtain ⟨V', E', _, _, G', ⟨D'⟩, hconn', hdeg', read⟩ := ordinaryExactTables_pow ord k
    have rooted' : ∀ u, ∃ i, Relation.EqvGen (EndpointStep G'.src G'.dst) (.inl i) u :=
      fun u => ⟨0, hconn' _ u⟩
    obtain ⟨sort', same⟩ := exists_sort_of_rooted B G' rooted' (fun _ => 0)
    refine ⟨V', E', inferInstance, inferInstance, G', ⟨D'⟩, hconn', hdeg', sort', ?_⟩
    ext x y
    have entry := congrFun (congrFun read (Sum.inl x)) (Sum.inl y)
    simp only [Matrix.of_apply] at entry ⊢
    rw [same ![Sum.inl x, Sum.inl y] (fun i => by fin_cases i <;> rfl), ← entry, plain]
  · push Not at proper
    obtain ⟨e, he⟩ := proper
    exfalso
    apply live
    ext x y
    exact typed_eq_zero_of_improper B G _ e he _

/-- **Flatness at a multiple of the degree gives flatness at the degree** (sorted mode). -/
theorem SortedExactFlat.of_mul {B : Matrix L R K} {h : ℕ} (k : ℕ)
    (hflat : SortedExactFlat B ((k + 1) * h)) : SortedExactFlat B h := by
  intro t ht a b ha hb
  have live : t ≠ 0 := fun z => ha (by rw [z]; rfl)
  have hp := hflat _ (sortedExactTables_pow ht live k) a b
    (by simpa using pow_ne_zero (k + 1) ha) (by simpa using pow_ne_zero (k + 1) hb)
  simp only [Matrix.of_apply, ← div_pow] at hp
  exact hp.of_pow (Nat.succ_ne_zero k)

end SymPlGH.FiniteType
