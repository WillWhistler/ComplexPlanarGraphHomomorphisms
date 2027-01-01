module

public import SymPlGH.Paper.Example.Soundness
public import SymPlGH.Paper.Example.Existence

@[expose] public section

attribute [local simp] Function.swap

/-!
# The value of the twinned double on connected plane graphs

For a real Hadamard matrix `H` of order `q` and a connected nonempty plane
multigraph `G` with `n` vertices,

  `Z_{M(H)}(G) = 2^(n+1) q^(r+c)` if `G` is bipartite with all degrees even,
  `Z_{M(H)}(G) = 0` otherwise,

where `r` and `c` count the degree-two eliminations and the isolated vertices
summed in a run of the Euler reduction. A run exists, and all runs give the same
`r + c`. The value depends on `H` only through its order.
-/

namespace SymPlGH.Paper.Example

open PlanarCounting.Statement

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℤ}

/-- Every run of the Euler reduction on a connected nonempty bipartite graph
with all degrees even gives `Z_{M(H)}(G) = 2^(n+1) q^(r+c)`. Planarity is not
needed for this direction. -/
theorem partitionFunction_twinnedDouble_of_run [Nonempty V] (hH : IsRealHadamard H)
    {G : MultiGraph V E} (hconn : G.Preconnected) (hbip : Bipartite G)
    (heven : ∀ v, Even (degree G v)) {r c : ℕ} (hrun : EulerReduction G r c) :
    partitionFunction G (twinnedDouble H) = 2 ^ (Fintype.card V + 1) * (q : ℤ) ^ (r + c) := by
  obtain ⟨s, hs⟩ := hbip
  rw [partitionFunction_twinnedDouble, ite_eq_left heven]
  have hcompl : G.ProperSide fun v => !s v := by
    intro e h
    exact hs e (by simpa using h)
  have hne : s ≠ fun v => !s v := by
    intro h
    obtain ⟨v⟩ := ‹Nonempty V›
    have := congrFun h v
    cases hv : s v <;> simp [hv] at this
  have hset : (Finset.univ.filter fun side : V → Bool => G.ProperSide side) =
      {s, fun v => !s v} := by
    ext side
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro h
      exact (hs.eq_or_compl_of_preconnected h hconn)
    · rintro (rfl | rfl)
      · exact hs
      · exact hcompl
  rw [← Finset.sum_filter, hset, Finset.sum_pair hne, hrun.sidedValue_eq hH s hs,
    hrun.sidedValue_eq hH _ hcompl, pow_succ]
  ring

/-- `Z_{M(H)}(G) = 0` when `G` is not bipartite or has a vertex of odd degree. -/
theorem partitionFunction_twinnedDouble_eq_zero (G : MultiGraph V E)
    (h : ¬ (Bipartite G ∧ ∀ v, Even (degree G v))) :
    partitionFunction G (twinnedDouble H) = 0 := by
  rw [partitionFunction_twinnedDouble]
  by_cases heven : ∀ v, Even (degree G v)
  · have hbip : ¬ Bipartite G := fun hb => h ⟨hb, heven⟩
    rw [ite_eq_left heven]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun side _ => ?_)
    exact ite_eq_right fun hs => hbip ⟨side, hs⟩
  · rw [ite_eq_right heven, zero_mul]

/-- The Sylvester matrix of order two. -/
def sylvesterTwo : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, -1]

theorem isRealHadamard_sylvesterTwo : IsRealHadamard sylvesterTwo where
  entry a b := by
    fin_cases a <;> fin_cases b <;> simp [sylvesterTwo]
  mul_transpose := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [sylvesterTwo, Matrix.mul_apply, Fin.sum_univ_two]

/-- All runs of the Euler reduction on a bipartite graph give the same `r + c`. -/
theorem EulerReduction.add_eq {G : MultiGraph V E} (hbip : Bipartite G)
    {r c r' c' : ℕ} (h : EulerReduction G r c) (h' : EulerReduction G r' c') :
    r + c = r' + c' := by
  obtain ⟨s, hs⟩ := hbip
  have h1 := h.sidedValue_eq isRealHadamard_sylvesterTwo s hs
  have h2 := h'.sidedValue_eq isRealHadamard_sylvesterTwo s hs
  rw [h1] at h2
  exact Nat.pow_right_injective le_rfl (by exact_mod_cast h2)

/-- **The introduction's example.** Let `H` be a real Hadamard matrix of order
`q` and `G` a connected nonempty plane multigraph with `n` vertices. If `G` is
bipartite with all degrees even, the Euler reduction runs to the empty graph,
and for every run, with `r` degree-two eliminations and `c` isolated vertices
summed, `Z_{M(H)}(G) = 2^(n+1) q^(r+c)`. Otherwise `Z_{M(H)}(G) = 0`. -/
theorem twinnedDouble_value [Nonempty V] (hH : IsRealHadamard H) {G : MultiGraph V E}
    (hplane : G.IsPlane) (hconn : G.Preconnected) :
    (Bipartite G ∧ (∀ v, Even (degree G v)) →
      (∃ r c, EulerReduction G r c) ∧
        ∀ r c, EulerReduction G r c →
          partitionFunction G (twinnedDouble H) =
            2 ^ (Fintype.card V + 1) * (q : ℤ) ^ (r + c)) ∧
    (¬ (Bipartite G ∧ ∀ v, Even (degree G v)) →
      partitionFunction G (twinnedDouble H) = 0) :=
  ⟨fun h => ⟨exists_eulerReduction hplane h.1 h.2, fun _ _ hrun =>
      partitionFunction_twinnedDouble_of_run hH hconn h.1 h.2 hrun⟩,
    partitionFunction_twinnedDouble_eq_zero G⟩

/-- The same value for the problem `Pl-GH(M(H))` of the main theorem: for any
exact presentation of order `4q` whose table is `M(H)` under an enumeration of
the colours, the value on a plane graph input whose graph is connected and
nonempty is `2^(n+1) q^(r+c)` or `0` as above. -/
theorem value_twinnedDouble (hH : IsRealHadamard H)
    (P : SymPlGH.GHStatement.Presentation (4 * q)) (colours : Fin (4 * q) ≃ Colour q)
    (htable : ∀ i j, P.interaction.table i j =
      ((twinnedDouble H (colours i) (colours j) : ℤ) : P.field.K))
    (input : PlaneGraphInput) (hvalid : input.val.Valid)
    (hconn : (input.val.toGraph hvalid).Preconnected) (hne : 0 < input.val.vertices) :
    (Bipartite (input.val.toGraph hvalid) ∧
        (∀ v, Even (degree (input.val.toGraph hvalid) v)) →
      (∃ r c, EulerReduction (input.val.toGraph hvalid) r c) ∧
        ∀ r c, EulerReduction (input.val.toGraph hvalid) r c →
          SymPlGH.GHStatement.value P input =
            2 ^ (input.val.vertices + 1) * (q : P.field.K) ^ (r + c)) ∧
    (¬ (Bipartite (input.val.toGraph hvalid) ∧
        ∀ v, Even (degree (input.val.toGraph hvalid) v)) →
      SymPlGH.GHStatement.value P input = 0) := by
  have : Nonempty (Fin input.val.vertices) := ⟨⟨0, hne⟩⟩
  have hplane : (input.val.toGraph hvalid).IsPlane := by
    obtain ⟨h, hp⟩ := input.property
    exact hp
  have hval : SymPlGH.GHStatement.value P input =
      ((partitionFunction (input.val.toGraph hvalid) (twinnedDouble H) : ℤ) : P.field.K) := by
    unfold SymPlGH.GHStatement.value partitionFunction
    push_cast
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) colours) _ _ fun σ => ?_
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [htable]
    rfl
  have hmain := twinnedDouble_value hH (H := H) hplane hconn
  refine ⟨fun h => ⟨(hmain.1 h).1, fun r c hrun => ?_⟩, fun h => ?_⟩
  · rw [hval, (hmain.1 h).2 r c hrun, Fintype.card_fin]
    push_cast
    ring
  · rw [hval, hmain.2 h]
    push_cast
    rfl

end SymPlGH.Paper.Example
