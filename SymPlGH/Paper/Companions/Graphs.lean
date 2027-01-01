module

public import SymPlGH.Paper.OrderEight.PlanarValuesGraphs
public import SymPlGH.Paper.Example.Intrinsic

/-!
# The witness multigraphs of Lemma 46.3

Two plane multigraphs in which every degree is `D` or `2D`: two vertices joined by `k` parallel
edges (`bundleGraph k`), and the cycle of length four whose edges have, in their cyclic order,
the multiplicities `j`, `D - j`, `j`, `D - j` (`cycleGraph j D`). We write the values of any
matrix on them as explicit sums, and compute by Corollary 8.5(ii) the values of the twinned
double `bip(H^±)` of a real Hadamard matrix `H` of order `m`: `8 m²` on `D` or `2 D` parallel
edges, and on the cycle `32 m³` for `j = 1` and `32 m⁴` for `j = 2`, whenever `D` is even and
at least four.
-/

@[expose] public section

namespace SymPlGH.Paper.Companions

open PlanarCounting.Statement SymPlGH.Paper SymPlGH.Paper.Example SymPlGH.Paper.OrderEight

/-! ### Values of a matrix on a graph with repeated edges -/

section Replicate

variable {V E C K : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype C] [CommRing K]

/-- The value of `M` on `G` with `count e` copies of each edge `e`. -/
theorem partitionFunction_replicateEdges (G : MultiGraph V E) (count : E → ℕ)
    (M : Matrix C C K) :
    partitionFunction (replicateEdges G count) M =
      ∑ σ : V → C, ∏ e, M (σ (G.src e)) (σ (G.dst e)) ^ count e := by
  unfold partitionFunction
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fintype.prod_sigma]
  simp [replicateEdges]

/-- Counting the copies of the edges with a property. -/
theorem card_filter_replicateEdges (count : E → ℕ) (P : E → Prop) [DecidablePred P] :
    (Finset.univ.filter fun p : (Σ e : E, Fin (count e)) => P p.1).card =
      ∑ e, if P e then count e else 0 := by
  rw [Finset.card_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- With at least one copy of every edge, the proper shore assignments are those of `G`. -/
theorem properSide_replicateEdges_iff (G : MultiGraph V E) {count : E → ℕ}
    (hcount : ∀ e, 0 < count e) (side : V → Bool) :
    (replicateEdges G count).ProperSide side ↔ G.ProperSide side := by
  constructor
  · intro h e
    exact h ⟨e, ⟨0, hcount e⟩⟩
  · intro h p
    exact h p.1

end Replicate

/-! ### The graphs -/

/-- The multiplicities `j`, `D - j`, `j`, `D - j` of the edges of the cycle of length four, in
their cyclic order. The cycle `squareGraph` runs `inl 0`, `inr 0`, `inl 1`, `inr 1`. -/
def cycleCount (j D : ℕ) : (Σ _ : Unit, Fin 2) × Bool → ℕ := fun p =>
  if p.2 = decide (p.1.2 = 1) then j else D - j

/-- The cycle of length four whose edges have, in their cyclic order, the multiplicities `j`,
`D - j`, `j`, `D - j`. -/
def cycleGraph (j D : ℕ) :
    MultiGraph (Fin 2 ⊕ Σ _ : Unit, Fin 2) (Σ e : (Σ _ : Unit, Fin 2) × Bool, Fin (cycleCount j D e)) :=
  replicateEdges squareGraph (cycleCount j D)

theorem cycleGraph_isPlane (j D : ℕ) : (cycleGraph j D).IsPlane :=
  replicateEdges_isPlane squareGraph_isPlane _

/-! ### Values of any matrix -/

section Values

variable {C K : Type} [Fintype C] [CommRing K]

/-- `k` parallel edges between two vertices: `∑ M(x, y)^k`. -/
theorem partitionFunction_bundleGraph' (M : Matrix C C K) (k : ℕ) :
    partitionFunction (bundleGraph k) M = ∑ x, ∑ y, M x y ^ k := by
  rw [bundleGraph, partitionFunction_replicateEdges, sum_finTwo_colourings]
  simp [edgeGraph]

/-- The cycle with the multiplicities `j`, `D - j`, `j`, `D - j`:
`∑ M(x₀, y₀)^j M(y₀, x₁)^(D-j) M(y₁, x₁)^j M(x₀, y₁)^(D-j)`, where `x₀, x₁` colour the vertices
`inl 0, inl 1` and `y₀, y₁` the vertices `inr 0, inr 1`. -/
theorem partitionFunction_cycleGraph (M : Matrix C C K) (j D : ℕ) :
    partitionFunction (cycleGraph j D) M =
      ∑ x₀, ∑ x₁, ∑ y₀, ∑ y₁,
        M x₀ y₀ ^ j * M y₀ x₁ ^ (D - j) * M y₁ x₁ ^ j * M x₀ y₁ ^ (D - j) := by
  rw [cycleGraph, partitionFunction_replicateEdges,
    ← (Equiv.sumArrowEquivProdArrow _ _ C).symm.sum_comp, Fintype.sum_prod_type,
    sum_finTwo_colourings]
  refine Finset.sum_congr rfl fun x₀ _ => Finset.sum_congr rfl fun x₁ _ => ?_
  rw [← (Equiv.arrowCongr (Equiv.uniqueSigma fun _ : Unit => Fin 2).symm (Equiv.refl C)).sum_comp,
    sum_finTwo_colourings]
  refine Finset.sum_congr rfl fun y₀ _ => Finset.sum_congr rfl fun y₁ _ => ?_
  simp [Fintype.prod_prod_type, Fintype.prod_sigma, Fin.prod_univ_two, squareGraph, MultiGraph.subdivide,
    bundleGraph, replicateEdges, edgeGraph, cycleCount, Equiv.uniqueSigma]
  ring

end Values

/-! ### The values of `bip(H^±)`, by Corollary 8.5(ii) -/

section TwinnedDouble

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

omit [Fintype V] in
/-- The degree of a vertex of a graph with repeated edges. -/
theorem degree_replicateEdges (G : MultiGraph V E) (count : E → ℕ) (v : V) :
    degree (replicateEdges G count) v =
      ∑ e, ((if G.src e = v then count e else 0) + if G.dst e = v then count e else 0) := by
  rw [Finset.sum_add_distrib, ← card_filter_replicateEdges, ← card_filter_replicateEdges]
  rfl

omit [Fintype V] in
/-- An entry of the biadjacency matrix of a graph with repeated edges. -/
theorem biadjacency_replicateEdges (G : MultiGraph V E) (count : E → ℕ) (side : V → Bool)
    (l : {v // side v = false}) (r : {v // side v = true}) :
    biadjacency (replicateEdges G count) side l r =
      ((∑ e, if Joins G e l.1 r.1 then count e else 0 : ℕ) : ZMod 2) := by
  rw [← card_filter_replicateEdges]
  rfl

/-- The all-ones matrix over `𝔽₂` with nonempty sets of rows and columns has rank one. -/
theorem rank_const_one {m n : Type} [Fintype m] [Fintype n] [Nonempty m] [Nonempty n] :
    (Matrix.of fun (_ : m) (_ : n) => (1 : ZMod 2)).rank = 1 := by
  rw [← Matrix.finrank_span_range_col]
  · obtain ⟨y⟩ := ‹Nonempty n›
    have hrange : Set.range (Matrix.of fun (_ : m) (_ : n) => (1 : ZMod 2)).col =
        {fun _ => 1} := by
      ext v
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨y', rfl⟩
        rfl
      · rintro rfl
        exact ⟨y, rfl⟩
    rw [hrange]
    refine finrank_span_singleton ?_
    obtain ⟨x⟩ := ‹Nonempty m›
    intro h
    have := congrFun h x
    simp at this

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℤ}

/-- `bip(H^±)` on `k` parallel edges, `k` even and positive: `8 q²`. -/
theorem partitionFunction_twinnedDouble_bundleGraph (hH : IsRealHadamard H) {k : ℕ}
    (hk : Even k) (hk0 : 0 < k) :
    partitionFunction (bundleGraph k) (twinnedDouble H) = 8 * (q : ℤ) ^ 2 := by
  have hside : (bundleGraph k).ProperSide fun v => decide (v = 1) := fun p => by
    simp [bundleGraph, replicateEdges, edgeGraph]
  have heven : ∀ v, Even (degree (bundleGraph k) v) := by
    intro v
    rw [bundleGraph, degree_replicateEdges]
    fin_cases v <;> simp [edgeGraph, hk]
  have hcard : (Finset.univ.filter fun s : Fin 2 → Bool => (bundleGraph k).ProperSide s).card =
      2 := by
    simp_rw [bundleGraph, properSide_replicateEdges_iff _ (fun _ => hk0)]
    decide
  have hrank : (biadjacency (bundleGraph k) fun v => decide (v = 1)).rank = 0 := by
    have : biadjacency (bundleGraph k) (fun v => decide (v = 1)) = 0 := by
      ext l r
      rw [bundleGraph, biadjacency_replicateEdges]
      simp only [Fintype.sum_unique, Matrix.zero_apply]
      split_ifs
      · exact (ZMod.natCast_eq_zero_iff_even).2 hk
      · simp
    rw [this, Matrix.rank_zero]
  rw [partitionFunction_twinnedDouble_eq_rank hH (bundleGraph_isPlane k) hside heven, hcard, hrank]
  simp

/-- The shores of the cycle: `inl 0, inl 1` on the shore `false`. -/
def cycleSide : (Fin 2 ⊕ Σ _ : Unit, Fin 2) → Bool := Sum.isRight

theorem cycleCount_pos {j D : ℕ} (hj : 0 < j) (hjD : j < D) (e : (Σ _ : Unit, Fin 2) × Bool) :
    0 < cycleCount j D e := by
  unfold cycleCount
  split_ifs <;> omega

theorem cycleGraph_properSide (j D : ℕ) : (cycleGraph j D).ProperSide cycleSide := by
  intro p
  obtain ⟨⟨⟨u, i⟩, b⟩, _⟩ := p
  cases b <;> simp [cycleGraph, replicateEdges, squareGraph, MultiGraph.subdivide, bundleGraph,
    edgeGraph, cycleSide]

theorem degree_cycleGraph {j D : ℕ} (hjD : j ≤ D) (v : Fin 2 ⊕ Σ _ : Unit, Fin 2) :
    degree (cycleGraph j D) v = D := by
  rw [cycleGraph, degree_replicateEdges]
  rcases v with a | ⟨u, i⟩
  · fin_cases a <;>
      simp [Fintype.sum_prod_type, Fintype.sum_sigma, Fin.sum_univ_two, squareGraph,
        MultiGraph.subdivide, bundleGraph, replicateEdges, edgeGraph, cycleCount] <;> omega
  · fin_cases i <;>
      simp [Fintype.sum_prod_type, Fintype.sum_sigma, Fin.sum_univ_two, squareGraph,
        MultiGraph.subdivide, bundleGraph, replicateEdges, edgeGraph, cycleCount] <;> omega

theorem card_properSide_cycleGraph {j D : ℕ} (hj : 0 < j) (hjD : j < D) :
    (Finset.univ.filter fun s : (Fin 2 ⊕ Σ _ : Unit, Fin 2) → Bool =>
      (cycleGraph j D).ProperSide s).card = 2 := by
  simp_rw [cycleGraph, properSide_replicateEdges_iff _ (cycleCount_pos hj hjD)]
  decide

/-- Every entry of the biadjacency matrix of the cycle is `j` modulo two, for even `D`. -/
theorem biadjacency_cycleGraph {j D : ℕ} (hD : Even D) (hjD : j ≤ D) :
    biadjacency (cycleGraph j D) cycleSide = Matrix.of fun _ _ => (j : ZMod 2) := by
  have hsub : ((D - j : ℕ) : ZMod 2) = j := by
    rw [Nat.cast_sub hjD, (ZMod.natCast_eq_zero_iff_even).2 hD, zero_sub, ZMod.neg_eq_self_mod_two]
  ext ⟨l, hl⟩ ⟨r, hr⟩
  rw [cycleGraph, biadjacency_replicateEdges]
  rcases l with a | ⟨u, i⟩
  · rcases r with b | ⟨w, k⟩
    · simp [cycleSide] at hr
    · fin_cases a <;> fin_cases k <;>
        simp [Fintype.sum_prod_type, squareGraph, MultiGraph.subdivide, bundleGraph,
          replicateEdges, edgeGraph, cycleCount, Joins, hsub]
  · simp [cycleSide] at hl

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℤ}

/-- `bip(H^±)` on the cycle with the multiplicities `j`, `D - j`, `j`, `D - j`, `D` even and
`0 < j < D`: `32 q^(4 - ρ)`, with `ρ` the rank of the biadjacency matrix over `𝔽₂`. -/
theorem partitionFunction_twinnedDouble_cycleGraph_rank (hH : IsRealHadamard H) {j D : ℕ}
    (hD : Even D) (hj : 0 < j) (hjD : j < D) :
    partitionFunction (cycleGraph j D) (twinnedDouble H) =
      32 * (q : ℤ) ^ (4 - (Matrix.of fun (_ : {v // cycleSide v = false})
        (_ : {v // cycleSide v = true}) => (j : ZMod 2)).rank) := by
  have heven : ∀ v, Even (degree (cycleGraph j D) v) := fun v => by
    rw [degree_cycleGraph hjD.le]; exact hD
  rw [partitionFunction_twinnedDouble_eq_rank hH (cycleGraph_isPlane j D)
    (cycleGraph_properSide j D) heven, card_properSide_cycleGraph hj hjD,
    biadjacency_cycleGraph hD hjD.le]
  simp

/-- `bip(H^±)` on the cycle with `j = 1`, whose biadjacency matrix over `𝔽₂` has rank one:
`32 q³`. -/
theorem partitionFunction_twinnedDouble_cycleGraph_one (hH : IsRealHadamard H) {D : ℕ}
    (hD : Even D) (hD2 : 2 ≤ D) :
    partitionFunction (cycleGraph 1 D) (twinnedDouble H) = 32 * (q : ℤ) ^ 3 := by
  rw [partitionFunction_twinnedDouble_cycleGraph_rank hH hD one_pos (by omega)]
  have : Nonempty {v // cycleSide v = false} := ⟨⟨Sum.inl 0, rfl⟩⟩
  have : Nonempty {v // cycleSide v = true} := ⟨⟨Sum.inr ⟨(), 0⟩, rfl⟩⟩
  rw [Nat.cast_one, rank_const_one]

/-- `bip(H^±)` on the cycle with `j = 2`, whose biadjacency matrix over `𝔽₂` is zero:
`32 q⁴`. -/
theorem partitionFunction_twinnedDouble_cycleGraph_two (hH : IsRealHadamard H) {D : ℕ}
    (hD : Even D) (hD3 : 3 ≤ D) :
    partitionFunction (cycleGraph 2 D) (twinnedDouble H) = 32 * (q : ℤ) ^ 4 := by
  rw [partitionFunction_twinnedDouble_cycleGraph_rank hH hD two_pos (by omega)]
  have : (Matrix.of fun (_ : {v // cycleSide v = false}) (_ : {v // cycleSide v = true}) =>
      ((2 : ℕ) : ZMod 2)) = 0 := by
    ext; simp; decide
  rw [this, Matrix.rank_zero]

end TwinnedDouble

end SymPlGH.Paper.Companions
