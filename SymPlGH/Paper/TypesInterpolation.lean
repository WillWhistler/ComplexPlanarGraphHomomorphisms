module

public import SymPlGH.Paper.TypesTwist

/-!
# Equal values on plane graphs give equal types, for all entries

Let `conj` be an anisotropic ring map of a field `K` (complex conjugation on
`ℂ`, the identity of an ordered field). On the finite set of the entries of two
matrices, together with `0`, conjugation agrees with a polynomial
`p(z) = ∑ₖ cₖ zᵏ` (Lagrange interpolation). An edge carrying the conjugate
entries is then the same combination, for both matrices, of bundles of `k`
parallel edges, and every graph of the expansion is again plane. So two
matrices with equal values on every plane multigraph also have equal values
when some edges carry the conjugate entries; by the Gram argument their gadget
values lie on equally many lines at every boundary, and they are both of finite
type or both not. The same holds for bipartite blocks with declared shores.
-/

@[expose] public section

namespace SymPlGH.Paper

open PlanarCounting.Statement Polynomial

/-- On a finite set of elements, a ring map of a field agrees with a
polynomial: `conj z = ∑ₖ cₖ zᵏ` for every `z` in the set, with at least two
coefficients. -/
theorem exists_conj_eq_sum_pow {K : Type} [Field K] (conj : K →+* K) (S : Finset K) :
    ∃ (d : ℕ) (c : Fin d → K), 2 ≤ d ∧ ∀ z ∈ S, conj z = ∑ k : Fin d, c k * z ^ (k : ℕ) := by
  classical
  refine ⟨(Lagrange.interpolate S id fun z => conj z).natDegree + 2,
    fun k => (Lagrange.interpolate S id fun z => conj z).coeff k, by omega, fun z hz => ?_⟩
  have h := Lagrange.eval_interpolate_at_node (fun z => conj z) (Set.injOn_id _) hz
  rw [← h, eval_eq_sum_range' (n := (Lagrange.interpolate S id fun z => conj z).natDegree + 2)
    (by omega)]
  exact (Fin.sum_univ_eq_sum_range
    (fun k => (Lagrange.interpolate S id fun z => conj z).coeff k * z ^ k) _).symm

/-- The coefficients of an expansion of the edge factors: an edge carrying the
conjugate entries has the coefficients `c`, an edge carrying the entries has
the single coefficient `1` at the first power. -/
def edgeCoefficients {K E : Type} [Field K] {d : ℕ} (c : Fin d → K) (ε : E → Bool) (e : E)
    (k : Fin d) : K :=
  if ε e then c k else if (k : ℕ) = 1 then 1 else 0

theorem edgeCoefficients_sum {K E : Type} [Field K] (conj : K →+* K) {d : ℕ} (hd : 2 ≤ d)
    (c : Fin d → K) (ε : E → Bool) (e : E) {z : K}
    (hz : conj z = ∑ k : Fin d, c k * z ^ (k : ℕ)) :
    (if ε e then conj z else z) = ∑ k : Fin d, edgeCoefficients c ε e k * z ^ (k : ℕ) := by
  unfold edgeCoefficients
  by_cases he : ε e
  · simp only [he, ite_true]
    exact hz
  · simp only [he, Bool.false_eq_true, ite_false]
    rw [Finset.sum_eq_single ⟨1, by omega⟩]
    · simp
    · intro k _ hk
      rw [ite_eq_right (fun h => hk (Fin.ext h)), zero_mul]
    · simp

section Expansion

variable {K C : Type} [Field K] [Fintype C] {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E]

/-- **The expansion of conjugate edges.** If every edge factor is a combination
`∑ₖ a e k * M x y ^ k`, the value with conjugate edges is the corresponding
combination of the values of the multigraphs with `κ e` parallel copies of each
edge `e`. -/
theorem conjEdgeValue_eq_sum_replicate (conj : K →+* K) (M : Matrix C C K) (G : MultiGraph V E)
    (ε : E → Bool) {d : ℕ} (a : E → Fin d → K)
    (ha : ∀ e x y, (if ε e then conj (M x y) else M x y) = ∑ k : Fin d, a e k * M x y ^ (k : ℕ)) :
    conjEdgeValue conj M G ε = ∑ κ : E → Fin d, (∏ e, a e (κ e)) *
      SymPlGH.Paper.Example.partitionFunction (replicateEdges G fun e => (κ e : ℕ)) M := by
  classical
  unfold conjEdgeValue SymPlGH.Paper.Example.partitionFunction
  simp only [ha, Fintype.prod_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fintype.prod_sigma, Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  simp only [replicateEdges, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **The block expansion of conjugate edges**, for a bipartite block with
declared shores. -/
theorem blockConjEdgeValue_eq_sum_replicate {L R : Type} [Fintype L] [Fintype R] (conj : K →+* K)
    (B : Matrix L R K) (G : MultiGraph V E) (sort : V → Fin 2) (ε : E → Bool) {d : ℕ}
    (a : E → Fin d → K)
    (ha : ∀ e i j, (if ε e then conj (blockTable B i j) else blockTable B i j) =
      ∑ k : Fin d, a e k * blockTable B i j ^ (k : ℕ)) :
    blockConjEdgeValue conj B G sort ε = ∑ κ : E → Fin d, (∏ e, a e (κ e)) *
      blockValue B (replicateEdges G fun e => (κ e : ℕ)) sort := by
  classical
  unfold blockConjEdgeValue blockValue
  simp only [ha, Fintype.prod_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Fintype.prod_sigma, Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  simp only [replicateEdges, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Expansion

section Values

variable {K : Type} [Field K]

/-- **Equal values on plane graphs give equal values with conjugate edges.**
Two matrices with equal values on every plane multigraph take equal values on
every plane multigraph in which some edges carry the conjugate entries. -/
theorem conjEdgeValue_eq_of_partitionFunction_eq (conj : K →+* K) {C C' : Type} [Fintype C]
    [Fintype C'] {M : Matrix C C K} {M' : Matrix C' C' K}
    (h : ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E),
      G.IsPlane → SymPlGH.Paper.Example.partitionFunction G M =
        SymPlGH.Paper.Example.partitionFunction G M')
    {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E) (hG : G.IsPlane)
    (ε : E → Bool) : conjEdgeValue conj M G ε = conjEdgeValue conj M' G ε := by
  classical
  obtain ⟨d, c, hd, hc⟩ := exists_conj_eq_sum_pow conj
    (Finset.univ.image (fun p : C × C => M p.1 p.2) ∪
      Finset.univ.image fun p : C' × C' => M' p.1 p.2)
  rw [conjEdgeValue_eq_sum_replicate conj M G ε (edgeCoefficients c ε) fun e x y =>
      edgeCoefficients_sum conj hd c ε e (hc _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩))),
    conjEdgeValue_eq_sum_replicate conj M' G ε (edgeCoefficients c ε) fun e x y =>
      edgeCoefficients_sum conj hd c ε e (hc _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩)))]
  exact Finset.sum_congr rfl fun κ _ => by rw [h _ _ _ (replicateEdges_isPlane hG _)]

/-- **Equal block values on plane graphs give equal block values with
conjugate edges**, for bipartite blocks with declared shores. -/
theorem blockConjEdgeValue_eq_of_blockValue_eq (conj : K →+* K) {L R L' R' : Type} [Fintype L]
    [Fintype R] [Fintype L'] [Fintype R'] {B : Matrix L R K} {B' : Matrix L' R' K}
    (h : ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E), G.IsPlane →
      ∀ sort : V → Fin 2, blockValue B G sort = blockValue B' G sort)
    {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E) (hG : G.IsPlane)
    (sort : V → Fin 2) (ε : E → Bool) :
    blockConjEdgeValue conj B G sort ε = blockConjEdgeValue conj B' G sort ε := by
  classical
  obtain ⟨d, c, hd, hc⟩ := exists_conj_eq_sum_pow conj
    (Finset.univ.image (fun p : (L ⊕ R) × (L ⊕ R) => blockTable B p.1 p.2) ∪
      Finset.univ.image fun p : (L' ⊕ R') × (L' ⊕ R') => blockTable B' p.1 p.2)
  rw [blockConjEdgeValue_eq_sum_replicate conj B G sort ε (edgeCoefficients c ε) fun e i j =>
      edgeCoefficients_sum conj hd c ε e (hc _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))),
    blockConjEdgeValue_eq_sum_replicate conj B' G sort ε (edgeCoefficients c ε) fun e i j =>
      edgeCoefficients_sum conj hd c ε e (hc _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)))]
  exact Finset.sum_congr rfl fun κ _ => by rw [h _ _ _ (replicateEdges_isPlane hG _) sort]

variable {conj : K →+* K}

/-- **Equal values on plane graphs give equally many lines.** For an
anisotropic conjugation (complex conjugation on `ℂ`, the identity of an ordered
field), if two matrices take equal values on every plane multigraph, then at
every boundary, with terminals possibly repeated, their gadget values lie on
equally many lines. -/
theorem nonempty_gadgetLines_equiv (hconj : IsAnisotropic conj) {C C' : Type} [Fintype C]
    [Fintype C'] {M : Matrix C C K} {M' : Matrix C' C' K}
    (h : ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E),
      G.IsPlane → SymPlGH.Paper.Example.partitionFunction G M =
        SymPlGH.Paper.Example.partitionFunction G M')
    {n m : ℕ} (occ : Fin n → Fin m) (hocc : Function.Surjective occ) :
    Nonempty (gadgetLines M n m occ ≃ gadgetLines M' n m occ) :=
  nonempty_gadgetLines_equiv_of_conjEdgeValue_eq hconj
    (fun _ _ _ _ _ G hG ε => conjEdgeValue_eq_of_partitionFunction_eq conj h G hG ε) occ hocc

/-- **Equal values on plane graphs give equal types.** For an anisotropic
conjugation, two matrices with equal values on every plane multigraph are both
of finite type or both not. -/
theorem finiteType_iff_of_partitionFunction_eq (hconj : IsAnisotropic conj) {C C' : Type}
    [Fintype C] [Fintype C'] {M : Matrix C C K} {M' : Matrix C' C' K}
    (h : ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E),
      G.IsPlane → SymPlGH.Paper.Example.partitionFunction G M =
        SymPlGH.Paper.Example.partitionFunction G M') :
    FiniteType M ↔ FiniteType M' :=
  finiteType_iff_of_conjEdgeValue_eq hconj
    fun _ _ _ _ _ G hG ε => conjEdgeValue_eq_of_partitionFunction_eq conj h G hG ε

/-- **Equal values on plane bipartite graphs give equally many lines**, for
bipartite blocks and an anisotropic conjugation: if two blocks take equal
values on every plane multigraph with declared shores, then at every boundary
word, with terminals possibly repeated, their gadget values lie on equally many
lines. -/
theorem nonempty_blockGadgetLines_equiv (hconj : IsAnisotropic conj) {L R L' R' : Type}
    [Fintype L] [Fintype R] [Fintype L'] [Fintype R'] {B : Matrix L R K} {B' : Matrix L' R' K}
    (h : ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E), G.IsPlane →
      ∀ sort : V → Fin 2, blockValue B G sort = blockValue B' G sort)
    {n m : ℕ} (occ : Fin n → Fin m) (hocc : Function.Surjective occ) (word : Fin m → Fin 2) :
    Nonempty (blockGadgetLines B n m occ word ≃ blockGadgetLines B' n m occ word) :=
  nonempty_blockGadgetLines_equiv_of_blockConjEdgeValue_eq hconj
    (fun _ _ _ _ _ G hG sort ε => blockConjEdgeValue_eq_of_blockValue_eq conj h G hG sort ε)
    occ hocc word

/-- **Equal values on plane bipartite graphs give equal types**, for bipartite
blocks and an anisotropic conjugation: two blocks with equal values on every
plane multigraph with declared shores are both of finite type or both not. -/
theorem finiteTypeBlock_iff_of_blockValue_eq (hconj : IsAnisotropic conj) {L R L' R' : Type}
    [Fintype L] [Fintype R] [Fintype L'] [Fintype R'] {B : Matrix L R K} {B' : Matrix L' R' K}
    (h : ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E), G.IsPlane →
      ∀ sort : V → Fin 2, blockValue B G sort = blockValue B' G sort) :
    FiniteTypeBlock B ↔ FiniteTypeBlock B' :=
  finiteTypeBlock_iff_of_blockConjEdgeValue_eq hconj
    fun _ _ _ _ _ G hG sort ε => blockConjEdgeValue_eq_of_blockValue_eq conj h G hG sort ε

end Values

/-- **Equal values on plane graphs give equal types, for complex matrices.**
Two complex matrices with equal values on every plane multigraph have, at
every boundary, gadget values on equally many lines; so both are of finite type
or both not. -/
theorem finiteType_iff_of_partitionFunction_eq_complex {C C' : Type} [Fintype C] [Fintype C']
    {M : Matrix C C ℂ} {M' : Matrix C' C' ℂ}
    (h : ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E),
      G.IsPlane → SymPlGH.Paper.Example.partitionFunction G M =
        SymPlGH.Paper.Example.partitionFunction G M') :
    FiniteType M ↔ FiniteType M' :=
  finiteType_iff_of_partitionFunction_eq isAnisotropic_complexConj h

/-- **Equal values on plane bipartite graphs give equal types, for complex
blocks**, with declared shores. -/
theorem finiteTypeBlock_iff_of_blockValue_eq_complex {L R L' R' : Type} [Fintype L] [Fintype R]
    [Fintype L'] [Fintype R'] {B : Matrix L R ℂ} {B' : Matrix L' R' ℂ}
    (h : ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E), G.IsPlane →
      ∀ sort : V → Fin 2, blockValue B G sort = blockValue B' G sort) :
    FiniteTypeBlock B ↔ FiniteTypeBlock B' :=
  finiteTypeBlock_iff_of_blockValue_eq isAnisotropic_complexConj h

end SymPlGH.Paper
