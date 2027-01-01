module

public import SymPlGH.Paper.TypesGluing

@[expose] public section

noncomputable section

/-!
# Equal values on all plane graphs give equal types

Let `conj` be an anisotropic ring map of the field `K`: the Hermitian form
`⟨s, t⟩ = ∑ x, conj (s x) * t x` vanishes on a vector only at zero. Complex
conjugation on `ℂ` is one, and the identity of an ordered field is another.
If two matrices take equal values on every plane multigraph whose edge
occurrences carry either the matrix or its conjugate, then at every boundary,
with terminals possibly repeated, their gadget values lie on equally many
lines. The pairing of two gadget values is the value of the closed plane graph
obtained by gluing one gadget, with conjugate edges, to the mirror image of the
other along the terminals; so the two matrices give the same Gram matrix for
every family of gadgets, and whether two vectors span the same line is read
from their Gram matrix (a combination `z a - b` vanishes exactly when its
pairing with itself does). The same holds for bipartite blocks, with the
shores declared at every vertex.

When conjugation acts on the entries as a power `z ↦ z ^ (N - 1)`, as it does on
roots of unity of order dividing `N`, an edge with the conjugate entries is
`N - 1` parallel edges, and plain equal values on plane graphs suffice. Over
an ordered field conjugation is the identity, and again plain equal values
suffice.
-/

namespace SymPlGH.Paper

open PlanarCounting.Statement

/-! ### Lines are read from the Gram matrix -/

section Gram

variable {K : Type} [Field K]

/-- A ring map `conj` of `K` is **anisotropic** when the Hermitian form
`∑ x, conj (v x) * v x` of a finitely supported vector vanishes only at zero. -/
def IsAnisotropic (conj : K →+* K) : Prop :=
  ∀ (X : Type) [Fintype X] (v : X → K), ∑ x, conj (v x) * v x = 0 → v = 0

/-- `z • u = v` exactly when the Hermitian form of `z • u - v`, expanded,
vanishes. -/
theorem smul_eq_iff_hermitian {conj : K →+* K} (hconj : IsAnisotropic conj) {Z : Type}
    [Fintype Z] (u v : Z → K) (z : K) :
    z • u = v ↔ conj z * z * (∑ x, conj (u x) * u x) - conj z * (∑ x, conj (u x) * v x) -
      z * (∑ x, conj (v x) * u x) + ∑ x, conj (v x) * v x = 0 := by
  have key : ∑ x, conj ((z • u - v) x) * (z • u - v) x =
      conj z * z * (∑ x, conj (u x) * u x) - conj z * (∑ x, conj (u x) * v x) -
        z * (∑ x, conj (v x) * u x) + ∑ x, conj (v x) * v x := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [← sub_eq_zero, ← key]
  constructor
  · intro h; rw [h]; simp
  · exact hconj Z _

/-- For an anisotropic `conj`, whether two vectors span the same line is
determined by their four Hermitian pairings. -/
theorem span_singleton_eq_iff_of_hermitian {conj : K →+* K} (hconj : IsAnisotropic conj)
    {X Y : Type} [Fintype X] [Fintype Y] {a b : X → K} {a' b' : Y → K}
    (haa : ∑ x, conj (a x) * a x = ∑ y, conj (a' y) * a' y)
    (hab : ∑ x, conj (a x) * b x = ∑ y, conj (a' y) * b' y)
    (hba : ∑ x, conj (b x) * a x = ∑ y, conj (b' y) * a' y)
    (hbb : ∑ x, conj (b x) * b x = ∑ y, conj (b' y) * b' y) :
    Submodule.span K {a} = Submodule.span K {b} ↔
      Submodule.span K {a'} = Submodule.span K {b'} := by
  rw [Submodule.span_singleton_eq_span_singleton, Submodule.span_singleton_eq_span_singleton]
  refine exists_congr fun z => ?_
  rw [Units.smul_def, Units.smul_def, smul_eq_iff_hermitian hconj,
    smul_eq_iff_hermitian hconj, haa, hab, hba, hbb]

/-- The identity of an ordered field is anisotropic. -/
theorem isAnisotropic_id [LinearOrder K] [IsStrictOrderedRing K] :
    IsAnisotropic (RingHom.id K) := by
  intro X _ v h
  exact dotProduct_self_eq_zero.mp h

end Gram

/-- Complex conjugation is anisotropic. -/
theorem isAnisotropic_complexConj : IsAnisotropic (starRingEnd ℂ) := by
  intro X _ v h
  simp only [Complex.conj_mul'] at h
  have h' : ∑ x, ‖v x‖ ^ 2 = 0 := by exact_mod_cast h
  funext x
  have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg ‖v x‖)).mp h' x
    (Finset.mem_univ x)
  simpa using hx

/-- On a complex number that is zero or an `N`-th root of unity, with `N ≥ 2`,
conjugation is the power `N - 1`. -/
theorem complexConj_eq_pow {z : ℂ} {N : ℕ} (hN : 2 ≤ N) (hz : z = 0 ∨ z ^ N = 1) :
    starRingEnd ℂ z = z ^ (N - 1) := by
  rcases hz with rfl | hz
  · rw [map_zero, zero_pow (by omega)]
  · have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at hz
      exact zero_ne_one hz
    have hn : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz (by omega)
    apply mul_right_cancel₀ hz0
    rw [Complex.conj_mul', hn, ← pow_succ, Nat.sub_add_cancel (by omega), hz]
    simp

/-- Two families with the same equalities have ranges of the same size. -/
theorem nonempty_range_equiv {ι α β : Type*} (f : ι → α) (g : ι → β)
    (h : ∀ i j, f i = f j ↔ g i = g j) : Nonempty (Set.range f ≃ Set.range g) :=
  ⟨(Setoid.quotientKerEquivRange f).symm.trans
    ((Quotient.congrRight fun i j => h i j).trans (Setoid.quotientKerEquivRange g))⟩

/-! ### Gadgets as an index -/

/-- A gadget with `m` ordered terminals: a multigraph on the terminals and
finitely many other vertices with a terminal drawing. -/
structure PlaneGadget (m : ℕ) : Type 1 where
  /-- The vertices other than the terminals. -/
  V : Type
  /-- The edge occurrences. -/
  E : Type
  [fintypeV : Fintype V]
  [fintypeE : Fintype E]
  /-- The multigraph. -/
  graph : MultiGraph (Fin m ⊕ V) E
  /-- The gadget has a terminal drawing. -/
  drawn : Nonempty (TerminalDrawing graph)

attribute [instance] PlaneGadget.fintypeV PlaneGadget.fintypeE

section Index

variable {K C L R : Type} [Field K] [Fintype C] [Fintype L] [Fintype R]

theorem gadgetValues_eq_range (M : Matrix C C K) (m : ℕ) :
    gadgetValues M m = Set.range fun γ : PlaneGadget m => gadgetValue M γ.graph := by
  ext f
  constructor
  · rintro ⟨V, E, _, _, G, hd, rfl⟩
    exact ⟨⟨V, E, G, hd⟩, rfl⟩
  · rintro ⟨γ, rfl⟩
    exact ⟨γ.V, γ.E, inferInstance, inferInstance, γ.graph, γ.drawn, rfl⟩

theorem blockGadgetValues_eq_range (B : Matrix L R K) {m : ℕ} (word : Fin m → Fin 2) :
    blockGadgetValues B word = Set.range fun p : (γ : PlaneGadget m) × (γ.V → Fin 2) =>
      blockGadgetValue B p.1.graph (Sum.elim word p.2) := by
  ext f
  constructor
  · rintro ⟨V, E, _, _, G, hd, sort, rfl⟩
    exact ⟨⟨⟨V, E, G, hd⟩, sort⟩, rfl⟩
  · rintro ⟨⟨γ, sort⟩, rfl⟩
    exact ⟨γ.V, γ.E, inferInstance, inferInstance, γ.graph, γ.drawn, sort, rfl⟩

/-- The lines spanned by the gadget values of `M` at a boundary of `n` slots
reading `m` terminals. -/
def gadgetLines (M : Matrix C C K) (n m : ℕ) (occ : Fin n → Fin m) :
    Set (Submodule K ((Fin n → C) → K)) :=
  (fun T => Submodule.span K {T}) '' (identifyTerminals occ '' gadgetValues M m)

/-- The lines spanned by the gadget values of a bipartite block at a boundary
of `n` slots reading `m` terminals of shores `word`. -/
def blockGadgetLines (B : Matrix L R K) (n m : ℕ) (occ : Fin n → Fin m)
    (word : Fin m → Fin 2) : Set (Submodule K ((Fin n → L ⊕ R) → K)) :=
  (fun T => Submodule.span K {T}) '' (identifyTerminals occ '' blockGadgetValues B word)

theorem finiteType_iff_gadgetLines (M : Matrix C C K) :
    FiniteType M ↔ ∀ (n m : ℕ) (occ : Fin n → Fin m), Function.Surjective occ →
      (gadgetLines M n m occ).Finite := Iff.rfl

theorem finiteTypeBlock_iff_blockGadgetLines (B : Matrix L R K) :
    FiniteTypeBlock B ↔ ∀ (n m : ℕ) (occ : Fin n → Fin m), Function.Surjective occ →
      ∀ word : Fin m → Fin 2, (blockGadgetLines B n m occ word).Finite := Iff.rfl

theorem gadgetLines_eq_range (M : Matrix C C K) (n m : ℕ) (occ : Fin n → Fin m) :
    gadgetLines M n m occ = Set.range fun γ : PlaneGadget m =>
      Submodule.span K {identifyTerminals occ (gadgetValue M γ.graph)} := by
  rw [gadgetLines, gadgetValues_eq_range, ← Set.range_comp, ← Set.range_comp]
  rfl

theorem blockGadgetLines_eq_range (B : Matrix L R K) (n m : ℕ) (occ : Fin n → Fin m)
    (word : Fin m → Fin 2) :
    blockGadgetLines B n m occ word = Set.range fun p : (γ : PlaneGadget m) × (γ.V → Fin 2) =>
      Submodule.span K
        {identifyTerminals occ (blockGadgetValue B p.1.graph (Sum.elim word p.2))} := by
  rw [blockGadgetLines, blockGadgetValues_eq_range, ← Set.range_comp, ← Set.range_comp]
  rfl

end Index

/-! ### Equal values give equal types -/

section Types

variable {K : Type} [Field K] {conj : K →+* K}

/-- **Equal values on plane graphs give equally many lines.** For an
anisotropic conjugation `conj` (complex conjugation on `ℂ`, the identity of an
ordered field), if two matrices take equal values on every plane multigraph
whose edge occurrences carry the matrix or its conjugate, then at every
boundary, with terminals possibly repeated, their gadget values lie on equally
many lines. -/
theorem nonempty_gadgetLines_equiv_of_conjEdgeValue_eq (hconj : IsAnisotropic conj)
    {C C' : Type} [Fintype C]
    [Fintype C'] {M : Matrix C C K} {M' : Matrix C' C' K}
    (h : ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E), G.IsPlane →
      ∀ ε : E → Bool, conjEdgeValue conj M G ε = conjEdgeValue conj M' G ε)
    {n m : ℕ} (occ : Fin n → Fin m) (hocc : Function.Surjective occ) :
    Nonempty (gadgetLines M n m occ ≃ gadgetLines M' n m occ) := by
  classical
  have gram : ∀ γ δ : PlaneGadget m,
      ∑ x, conj (identifyTerminals occ (gadgetValue M γ.graph) x) *
          identifyTerminals occ (gadgetValue M δ.graph) x =
        ∑ x, conj (identifyTerminals occ (gadgetValue M' γ.graph) x) *
          identifyTerminals occ (gadgetValue M' δ.graph) x := by
    intro γ δ
    obtain ⟨dγ⟩ := γ.drawn
    obtain ⟨dδ⟩ := δ.drawn
    rw [sum_conj_identifyTerminals_mul conj occ hocc, sum_conj_identifyTerminals_mul conj occ hocc,
      ← conjEdgeValue_glueGraph, ← conjEdgeValue_glueGraph]
    exact h _ _ _ (glueGraph_isPlane dγ dδ) _
  rw [gadgetLines_eq_range, gadgetLines_eq_range]
  exact nonempty_range_equiv _ _ fun γ δ =>
    span_singleton_eq_iff_of_hermitian hconj (gram γ γ) (gram γ δ) (gram δ γ) (gram δ δ)

/-- **Equal values on plane graphs give equal types.** For an anisotropic
conjugation, two matrices with equal values on every plane multigraph whose
edge occurrences carry the matrix or its conjugate are both of finite type or
both not. -/
theorem finiteType_iff_of_conjEdgeValue_eq (hconj : IsAnisotropic conj) {C C' : Type}
    [Fintype C] [Fintype C'] {M : Matrix C C K} {M' : Matrix C' C' K}
    (h : ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E), G.IsPlane →
      ∀ ε : E → Bool, conjEdgeValue conj M G ε = conjEdgeValue conj M' G ε) :
    FiniteType M ↔ FiniteType M' := by
  simp only [finiteType_iff_gadgetLines]
  refine forall₃_congr fun n m occ => forall_congr' fun hocc => ?_
  obtain ⟨e⟩ := nonempty_gadgetLines_equiv_of_conjEdgeValue_eq hconj h occ hocc
  rw [← Set.finite_coe_iff, ← Set.finite_coe_iff]
  exact e.finite_iff

/-- **Equal values on plane bipartite graphs give equally many lines**, for
bipartite blocks: for an anisotropic conjugation, if two blocks take equal
values on every plane multigraph with declared shores whose edge occurrences
carry the block or its conjugate, then at every boundary word, with terminals
possibly repeated, their gadget values lie on equally many lines. -/
theorem nonempty_blockGadgetLines_equiv_of_blockConjEdgeValue_eq (hconj : IsAnisotropic conj)
    {L R L' R' : Type}
    [Fintype L] [Fintype R] [Fintype L'] [Fintype R'] {B : Matrix L R K} {B' : Matrix L' R' K}
    (h : ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E), G.IsPlane →
      ∀ (sort : V → Fin 2) (ε : E → Bool),
        blockConjEdgeValue conj B G sort ε = blockConjEdgeValue conj B' G sort ε)
    {n m : ℕ} (occ : Fin n → Fin m) (hocc : Function.Surjective occ) (word : Fin m → Fin 2) :
    Nonempty (blockGadgetLines B n m occ word ≃ blockGadgetLines B' n m occ word) := by
  classical
  have gram : ∀ p q : (γ : PlaneGadget m) × (γ.V → Fin 2),
      ∑ x, conj (identifyTerminals occ (blockGadgetValue B p.1.graph (Sum.elim word p.2)) x) *
          identifyTerminals occ (blockGadgetValue B q.1.graph (Sum.elim word q.2)) x =
        ∑ x, conj (identifyTerminals occ (blockGadgetValue B' p.1.graph (Sum.elim word p.2)) x) *
          identifyTerminals occ (blockGadgetValue B' q.1.graph (Sum.elim word q.2)) x := by
    intro p q
    obtain ⟨dp⟩ := p.1.drawn
    obtain ⟨dq⟩ := q.1.drawn
    rw [sum_conj_identifyTerminals_mul conj occ hocc, sum_conj_identifyTerminals_mul conj occ hocc,
      ← blockConjEdgeValue_glueGraph, ← blockConjEdgeValue_glueGraph]
    exact h _ _ _ (glueGraph_isPlane dp dq) _ _
  rw [blockGadgetLines_eq_range, blockGadgetLines_eq_range]
  exact nonempty_range_equiv _ _ fun p q =>
    span_singleton_eq_iff_of_hermitian hconj (gram p p) (gram p q) (gram q p) (gram q q)

/-- **Equal values on plane bipartite graphs give equal types**, for bipartite
blocks and an anisotropic conjugation: two blocks with equal values on every
plane multigraph with declared shores whose edge occurrences carry the block or
its conjugate are both of finite type or both not. -/
theorem finiteTypeBlock_iff_of_blockConjEdgeValue_eq (hconj : IsAnisotropic conj)
    {L R L' R' : Type} [Fintype L] [Fintype R] [Fintype L'] [Fintype R']
    {B : Matrix L R K} {B' : Matrix L' R' K}
    (h : ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E), G.IsPlane →
      ∀ (sort : V → Fin 2) (ε : E → Bool),
        blockConjEdgeValue conj B G sort ε = blockConjEdgeValue conj B' G sort ε) :
    FiniteTypeBlock B ↔ FiniteTypeBlock B' := by
  simp only [finiteTypeBlock_iff_blockGadgetLines]
  refine forall₃_congr fun n m occ => forall_congr' fun hocc => forall_congr' fun word => ?_
  obtain ⟨e⟩ := nonempty_blockGadgetLines_equiv_of_blockConjEdgeValue_eq hconj h occ hocc word
  rw [← Set.finite_coe_iff, ← Set.finite_coe_iff]
  exact e.finite_iff

/-- **Equal values on plane graphs give equal types, for root-of-unity
entries.** If conjugation acts on the entries of both matrices as the power
`N - 1` (as it does when every entry is a root of unity of order dividing `N`),
then an edge carrying the conjugate entries is `N - 1` parallel edges, and
plain equal values on every plane multigraph suffice: the two matrices are
both of finite type or both not. -/
theorem finiteType_iff_of_partitionFunction_eq_of_conj_pow (hconj : IsAnisotropic conj)
    {C C' : Type} [Fintype C] [Fintype C'] {M : Matrix C C K} {M' : Matrix C' C' K} (N : ℕ)
    (hM : ∀ x y, conj (M x y) = M x y ^ (N - 1)) (hM' : ∀ x y, conj (M' x y) = M' x y ^ (N - 1))
    (h : ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E),
      G.IsPlane → SymPlGH.Paper.Example.partitionFunction G M =
        SymPlGH.Paper.Example.partitionFunction G M') :
    FiniteType M ↔ FiniteType M' := by
  classical
  refine finiteType_iff_of_conjEdgeValue_eq hconj fun V E _ _ _ G hG ε => ?_
  rw [conjEdgeValue_eq_replicate conj M N hM, conjEdgeValue_eq_replicate conj M' N hM']
  exact h _ _ _ (replicateEdges_isPlane hG _)

/-- **Equal values on plane bipartite graphs give equal types, for
root-of-unity entries**, for bipartite blocks: if conjugation acts on the
entries of both blocks as the power `N - 1` with `N ≥ 2` (as it does when every
entry is zero or a root of unity of order dividing `N`), plain equal values on
every plane multigraph with declared shores suffice. -/
theorem finiteTypeBlock_iff_of_blockValue_eq_of_conj_pow (hconj : IsAnisotropic conj)
    {L R L' R' : Type} [Fintype L] [Fintype R] [Fintype L'] [Fintype R']
    {B : Matrix L R K} {B' : Matrix L' R' K} (N : ℕ) (hN : 2 ≤ N)
    (hB : ∀ x y, conj (B x y) = B x y ^ (N - 1)) (hB' : ∀ x y, conj (B' x y) = B' x y ^ (N - 1))
    (h : ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E), G.IsPlane →
      ∀ sort : V → Fin 2, blockValue B G sort = blockValue B' G sort) :
    FiniteTypeBlock B ↔ FiniteTypeBlock B' := by
  refine finiteTypeBlock_iff_of_blockConjEdgeValue_eq hconj fun V E _ _ _ G hG sort ε => ?_
  rw [blockConjEdgeValue_eq_replicate conj B N hN hB,
    blockConjEdgeValue_eq_replicate conj B' N hN hB']
  exact h _ _ _ (replicateEdges_isPlane hG _) sort

end Types

section Complex

/-- **Equal values on plane graphs give equal types, for complex matrices
whose entries are zero or roots of unity.** For `N ≥ 2` and two complex
matrices all of whose entries are zero or `N`-th roots of unity, equal values
on every plane multigraph give equal types. The root-of-unity hypothesis is
what lets plain equal values suffice: the conjugate of an entry is its
`(N - 1)`-st power, so a conjugate edge is `N - 1` parallel edges. -/
theorem finiteType_iff_of_partitionFunction_eq_of_roots {C C' : Type} [Fintype C]
    [Fintype C'] {M : Matrix C C ℂ} {M' : Matrix C' C' ℂ} (N : ℕ) (hN : 2 ≤ N)
    (hM : ∀ x y, M x y = 0 ∨ M x y ^ N = 1) (hM' : ∀ x y, M' x y = 0 ∨ M' x y ^ N = 1)
    (h : ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E),
      G.IsPlane → SymPlGH.Paper.Example.partitionFunction G M =
        SymPlGH.Paper.Example.partitionFunction G M') :
    FiniteType M ↔ FiniteType M' :=
  finiteType_iff_of_partitionFunction_eq_of_conj_pow isAnisotropic_complexConj N
    (fun x y => complexConj_eq_pow hN (hM x y)) (fun x y => complexConj_eq_pow hN (hM' x y)) h

/-- **Equal values on plane bipartite graphs give equal types, for complex
blocks whose entries are zero or roots of unity**: for `N ≥ 2` and two complex
blocks all of whose entries are zero or `N`-th roots of unity, equal values on
every plane multigraph with declared shores give equal types. The
root-of-unity hypothesis is what lets plain equal values suffice. -/
theorem finiteTypeBlock_iff_of_blockValue_eq_of_roots {L R L' R' : Type} [Fintype L]
    [Fintype R] [Fintype L'] [Fintype R'] {B : Matrix L R ℂ} {B' : Matrix L' R' ℂ} (N : ℕ)
    (hN : 2 ≤ N) (hB : ∀ x y, B x y = 0 ∨ B x y ^ N = 1)
    (hB' : ∀ x y, B' x y = 0 ∨ B' x y ^ N = 1)
    (h : ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E), G.IsPlane →
      ∀ sort : V → Fin 2, blockValue B G sort = blockValue B' G sort) :
    FiniteTypeBlock B ↔ FiniteTypeBlock B' :=
  finiteTypeBlock_iff_of_blockValue_eq_of_conj_pow isAnisotropic_complexConj N hN
    (fun x y => complexConj_eq_pow hN (hB x y)) (fun x y => complexConj_eq_pow hN (hB' x y)) h

end Complex

section Ordered

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Equal values on plane graphs give equal types, over an ordered field**
(for real matrices): two matrices with equal values on every plane multigraph
are both of finite type or both not. -/
theorem finiteType_iff_of_partitionFunction_eq_ordered {C C' : Type} [Fintype C] [Fintype C']
    {M : Matrix C C K} {M' : Matrix C' C' K}
    (h : ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E),
      G.IsPlane → SymPlGH.Paper.Example.partitionFunction G M =
        SymPlGH.Paper.Example.partitionFunction G M') :
    FiniteType M ↔ FiniteType M' := by
  classical
  refine finiteType_iff_of_conjEdgeValue_eq isAnisotropic_id fun V E _ _ _ G hG ε => ?_
  rw [conjEdgeValue_id, conjEdgeValue_id]
  exact h _ _ _ hG

/-- **Equal values on plane bipartite graphs give equal types, over an
ordered field**, for bipartite blocks: two blocks with equal values on every
plane multigraph with declared shores are both of finite type or both not. -/
theorem finiteTypeBlock_iff_of_blockValue_eq_ordered {L R L' R' : Type} [Fintype L] [Fintype R]
    [Fintype L'] [Fintype R'] {B : Matrix L R K} {B' : Matrix L' R' K}
    (h : ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E), G.IsPlane →
      ∀ sort : V → Fin 2, blockValue B G sort = blockValue B' G sort) :
    FiniteTypeBlock B ↔ FiniteTypeBlock B' := by
  refine finiteTypeBlock_iff_of_blockConjEdgeValue_eq isAnisotropic_id fun V E _ _ _
    G hG sort ε => ?_
  rw [blockConjEdgeValue_id, blockConjEdgeValue_id]
  exact h _ _ _ hG sort

end Ordered

end SymPlGH.Paper
