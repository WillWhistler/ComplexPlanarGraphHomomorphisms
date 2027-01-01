module

public import SymPlGH.Paper.Example.Soundness
public import SymPlGH.Paper.PrintedForms.EulerCountPrinted
public import SymPlGH.Paper.RealHadamard.MarksEuler
public import SymPlGH.Paper.Example.Existence
public import SymPlGH.Paper.Example.TwinSum
public import SymPlGH.Paper.Example.Intrinsic
public import SymPlGH.Paper.RealHadamard.PairingFixedPoints
public import SymPlGH.Paper.PrintedForms.RulesEveryMatrix
public import SymPlGH.Paper.RealHadamard.PaleyCube
public import SymPlGH.Paper.RealHadamard.PaleyCubeHardness

/-!
# Printed statements of Section 8, each as one theorem

* `lemma_8_2_printed`: Lemma 8.2 (the three rules).
* `lemma_8_3_printed`: Lemma 8.3 (the Euler count).
* `corollary_8_5_printed`: Corollary 8.5 (twins of opposite sign).
* `lemma_8_7_printed`: Lemma 8.7 (the Paley matrix of order twelve).
-/

@[expose] public section

namespace SymPlGH.Paper.Example

open PlanarCounting.Statement

/-- **Lemma 8.2** (three rules). For a real Hadamard matrix `H` of order `q` and a
bipartite graph with its sides named: (1) deleting two parallel edges does not change the
value; (2) deleting an isolated vertex divides it by `q`; (3) deleting a vertex of degree
two with two distinct neighbours and identifying them divides it by `q`. -/
theorem lemma_8_2_printed {q : ℕ} {H : Matrix (Fin q) (Fin q) ℤ} (hH : IsRealHadamard H)
    {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : MultiGraph V E} {side : V → Bool} (hside : G.ProperSide side) :
    (∀ e f : E, e ≠ f → Joins G f (G.src e) (G.dst e) →
      sidedValue G H side = sidedValue (deleteTwo G e f) H side) ∧
    (∀ (z : V) (hz : ∀ e, G.src e ≠ z ∧ G.dst e ≠ z),
      sidedValue G H side = q * sidedValue (deleteVertex G z hz) H (fun x => side x.1)) ∧
    (∀ (z u v : V) (e₁ e₂ : E), Joins G e₁ z u → Joins G e₂ z v →
      ∀ (hinc : ∀ e, (G.src e = z ∨ G.dst e = z) → e = e₁ ∨ e = e₂)
        (hu : u ≠ z), v ≠ z → ∀ (huv : u ≠ v),
      sidedValue G H side = q * sidedValue (mergeAt G hinc hu huv) H (fun x => side x.1)) :=
  ⟨fun _ _ hef hsame => sidedValue_parallel hH hside hef hsame,
    fun _ hz => sidedValue_isolated side hz,
    fun _ _ _ _ _ h₁ h₂ hinc hu hv huv => sidedValue_degreeTwo hH hside h₁ h₂ hinc hu hv huv⟩

/-- **Lemma 8.3** (the count). Let `G` be a plane bipartite graph with at least one
vertex. (i) With no two parallel edges, some vertex has degree less than four. (ii) With no
two parallel edges, no isolated vertex, and an end of degree at least two on every edge,
`∑ deg v + 8 ≤ 4 |V|`. (iii) If every degree is even, `G` has a run of the three rules. -/
theorem lemma_8_3_printed {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [Nonempty V]
    {G : MultiGraph V E} (hplane : G.IsPlane) (hbip : Bipartite G) :
    ((∀ e f, e ≠ f → ¬ Joins G f (G.src e) (G.dst e)) → ∃ v, degree G v < 4) ∧
    ((∀ e f, e ≠ f → ¬ Joins G f (G.src e) (G.dst e)) → (∀ v, degree G v ≠ 0) →
      (∀ e, 2 ≤ degree G (G.src e) ∨ 2 ≤ degree G (G.dst e)) →
      ∑ v, degree G v + 8 ≤ 4 * Fintype.card V) ∧
    ((∀ v, Even (degree G v)) → ∃ r c, EulerReduction G r c) := by
  obtain ⟨side, hside⟩ := hbip
  exact ⟨fun hpar => exists_degree_lt_four_of_noParallel hplane hside hpar,
    fun hpar hiso hend => RealHadamard.sum_degree_add_eight_le hplane hside hpar hiso hend,
    fun heven => exists_eulerReduction hplane ⟨side, hside⟩ heven⟩

open scoped Classical in
/-- **Corollary 8.5** (twins of opposite sign). (i) For every matrix `H` with entries in a
commutative ring, square or not: the value of `bip(H^±)` on every graph is `2^{|V|}` times
the sum of the values with sides of `H` over the namings of the sides if every degree is
even, and `0` otherwise; and for every naming of the sides the value with sides of `H^±` is
`2^{|V|}` times that of `H` if every degree is even, and `0` otherwise. (ii) For a real
Hadamard matrix `H` of order `q` and every planar graph `G`, the value of `bip(H^±)` is
`2^{|V| + cc(G)} q^{|V| - rk(G)}` if `G` is bipartite and every degree is even (the rank
taken at any naming of the sides), and `0` otherwise. -/
theorem corollary_8_5_printed :
    (∀ {K : Type} [CommRing K] {L R : Type} [Fintype L] [Fintype R] (H : Matrix L R K),
      (∀ (V E : Type) [Fintype V] [Fintype E] (G : MultiGraph V E),
        SymPlGH.Paper.graphValue (blockTable (SymPlGH.Paper.twinnedPM H)) G =
          (if ∀ v, Even (vertexDegree G v) then 2 ^ Fintype.card V else 0) *
            ∑ side ∈ Finset.univ.filter (SymPlGH.Paper.IsSideNaming G),
              SymPlGH.Paper.sidedGraphValue H G side) ∧
      ∀ (V E : Type) [Fintype V] [Fintype E] (G : MultiGraph V E) (side : V → Fin 2),
        SymPlGH.Paper.sidedGraphValue (SymPlGH.Paper.twinnedPM H) G side =
          (if ∀ v, Even (vertexDegree G v) then 2 ^ Fintype.card V else 0) *
            SymPlGH.Paper.sidedGraphValue H G side) ∧
    (∀ {q : ℕ} {H : Matrix (Fin q) (Fin q) ℤ}, IsRealHadamard H →
      ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E),
        G.IsPlane →
        (∀ side : V → Bool, G.ProperSide side → (∀ v, Even (degree G v)) →
          partitionFunction G (twinnedDouble H) =
            2 ^ (Fintype.card V + RealHadamard.numComponents G) *
              (q : ℤ) ^ (Fintype.card V - (biadjacency G side).rank)) ∧
        (¬ (Bipartite G ∧ ∀ v, Even (degree G v)) →
          partitionFunction G (twinnedDouble H) = 0)) := by
  refine ⟨fun H => SymPlGH.Paper.twinsOppositeSign_value H, ?_⟩
  intro q H hH V E _ _ _ G hplane
  refine ⟨fun side hside heven => ?_, fun hnot => ?_⟩
  · rw [partitionFunction_twinnedDouble_eq_rank hH hplane hside heven, pow_add]
    have hcard : (Finset.univ.filter fun s : V → Bool => G.ProperSide s).card =
        2 ^ RealHadamard.numComponents G := by
      rw [← RealHadamard.card_properSide_eq_pow ⟨side, hside⟩, Nat.card_eq_fintype_card,
        Fintype.card_subtype]
    rw [hcard]
    push_cast
    ring
  · rw [partitionFunction_twinnedDouble]
    by_cases heven : ∀ v, Even (degree G v)
    · have hbip : ¬ Bipartite G := fun hb => hnot ⟨hb, heven⟩
      rw [Finset.sum_eq_zero, mul_zero]
      intro s _
      exact ite_eq_right_iff.mpr fun hs => absurd ⟨s, hs⟩ hbip
    · rw [ite_eq_right_iff.mpr fun h => absurd h heven, zero_mul]

end SymPlGH.Paper.Example

namespace SymPlGH.Paper.RealHadamard

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement

/-- **Lemma 8.7** (order 12 without twins). The matrix `H₁₂`, as a twinned
Hadamard matrix of the bipartite kind without twins, has infinite type, and its problem is
`#P`-hard over every exact field presentation. -/
theorem lemma_8_7_printed :
    (¬ SortedFRT paleyRat ∧ ¬ FRT (PhysicalMatrix.sorted 12 12 paleyRat)) ∧
      ∀ F : ExactFieldPresentation,
        IsTuringHard (EdgeProblem.sorted F (paleyEdge F)).member.2 :=
  ⟨⟨paley_not_sortedFRT, paley_not_frt⟩, paleyEdge_isTuringHard⟩

end SymPlGH.Paper.RealHadamard
