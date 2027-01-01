module

public import SymPlGH.Paper.Statement.LibGraph
public import SymPlGH.Paper.Example.Defs
public import SymPlGH.Problem.ClosedBoundaryPairDrawing
public import PlanarHom.PlanarRibbonExistence

@[expose] public section

noncomputable section

/-!
# Gluing a gadget to the mirror image of another

Two gadgets with the same number `n` of ordered terminals are glued along their
terminals: the first keeps its drawing in the upper half-plane, the second is
reflected into the lower half-plane, and terminal `i` of one is identified with
terminal `i` of the other. The glued graph is a closed plane multigraph. If the
edges of the first gadget carry the conjugate matrix, the value of the glued
graph is the Hermitian pairing `∑ x, conj (s x) * t x` of the two gadget values
`s` and `t`. For gadgets of a bipartite block the same holds with the shores of
both gadgets kept and the terminals of the shores of the common boundary word.
Identifying repeated terminals does not change the pairing.

An edge carrying the conjugate matrix is replaced by `N - 1` parallel edges
when conjugation acts on the entries as the power `N - 1`, as it does on roots
of unity of order dividing `N`; parallel copies keep a graph plane.
-/

namespace SymPlGH.Paper

open PlanarCounting.Statement

/-! ### The glued graph -/

section Glue

variable {n : ℕ} {V W E F : Type}

/-- The closed graph obtained from two gadgets with `n` terminals by
identifying terminal `i` of the first with terminal `i` of the second; the
other vertices and all edge occurrences of both are kept. -/
def glueGraph (G : MultiGraph (Fin n ⊕ V) E) (H : MultiGraph (Fin n ⊕ W) F) :
    MultiGraph (Fin n ⊕ (V ⊕ W)) (E ⊕ F) where
  src := Sum.elim (Sum.map id Sum.inl ∘ G.src) (Sum.map id Sum.inr ∘ H.src)
  dst := Sum.elim (Sum.map id Sum.inl ∘ G.dst) (Sum.map id Sum.inr ∘ H.dst)

/-- Gluing a gadget to the mirror image of another along their ordered
terminals gives a plane multigraph. -/
theorem glueGraph_isPlane {G : MultiGraph (Fin n ⊕ V) E} {H : MultiGraph (Fin n ⊕ W) F}
    (dG : TerminalDrawing G) (dH : TerminalDrawing H) : (glueGraph G H).IsPlane := by
  obtain ⟨d⟩ := (TerminalDrawing.toOrdered dG).closedBoundaryPair_planar
    (TerminalDrawing.toOrdered dH)
  exact ⟨{ point := d.point
           point_injective := d.point_injective
           curve := d.curve
           curve_zero := d.curve_zero
           curve_one := d.curve_one
           interior_injective := d.interior_injective
           interior_avoids := d.interior_avoids }⟩

end Glue

/-! ### Parallel copies -/

section Replicate

variable {V E : Type}

/-- The multigraph with `count e` parallel copies of each edge occurrence `e`. -/
def replicateEdges (G : MultiGraph V E) (count : E → ℕ) :
    MultiGraph V (Σ e : E, Fin (count e)) where
  src p := G.src p.1
  dst p := G.dst p.1

/-- Parallel copies of edge occurrences keep a finite multigraph plane. -/
theorem replicateEdges_isPlane [Finite V] [Finite E] {G : MultiGraph V E} (hG : G.IsPlane)
    (count : E → ℕ) : (replicateEdges G count).IsPlane := by
  obtain ⟨d⟩ := hG
  have hP : (⟨G.src, G.dst⟩ : PlanarHom.MultiGraph V E).Planar :=
    ⟨{ point := d.point
       point_injective := d.point_injective
       curve := d.curve
       curve_zero := d.curve_zero
       curve_one := d.curve_one
       interior_injective := d.interior_injective
       interior_avoids := d.interior_avoids }⟩
  obtain ⟨d'⟩ := hP.replicateOccurrences count
  exact ⟨{ point := d'.point
           point_injective := d'.point_injective
           curve := d'.curve
           curve_zero := d'.curve_zero
           curve_one := d'.curve_one
           interior_injective := d'.interior_injective
           interior_avoids := d'.interior_avoids }⟩

end Replicate

/-! ### Values of the glued graph -/

section Values

variable {K C : Type} [CommRing K] [Fintype C] {n : ℕ} {V W E F : Type}
  [Fintype V] [Fintype W] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq W]

/-- A sum over the colourings of a disjoint union is a double sum. -/
theorem sum_colourings_sumElim {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (f : (I ⊕ J → C) → K) :
    ∑ σ : I ⊕ J → C, f σ = ∑ x : I → C, ∑ y : J → C, f (Sum.elim x y) := by
  rw [← (Equiv.sumArrowEquivProdArrow I J C).symm.sum_comp, Fintype.sum_prod_type]
  rfl

/-- The value of the glued graph with vertex weights and one matrix per edge
occurrence: the colourings split into a colouring `x` of the terminals and
colourings of the two sets of other vertices. -/
theorem glue_weighted_sum (A : E ⊕ F → Matrix C C K) (w : Fin n ⊕ (V ⊕ W) → C → K)
    (G : MultiGraph (Fin n ⊕ V) E) (H : MultiGraph (Fin n ⊕ W) F) :
    ∑ f : Fin n ⊕ (V ⊕ W) → C,
        (∏ u, w u (f u)) * ∏ e, A e (f ((glueGraph G H).src e)) (f ((glueGraph G H).dst e)) =
      ∑ x : Fin n → C, (∏ i, w (.inl i) (x i)) *
        ((∑ σ : V → C, (∏ v, w (.inr (.inl v)) (σ v)) *
            ∏ e, A (.inl e) (Sum.elim x σ (G.src e)) (Sum.elim x σ (G.dst e))) *
          ∑ τ : W → C, (∏ v, w (.inr (.inr v)) (τ v)) *
            ∏ e, A (.inr e) (Sum.elim x τ (H.src e)) (Sum.elim x τ (H.dst e))) := by
  have hl (x : Fin n → C) (σ : V → C) (τ : W → C) (u : Fin n ⊕ V) :
      Sum.elim x (Sum.elim σ τ) (Sum.map id Sum.inl u) = Sum.elim x σ u := by
    rcases u with i | v <;> rfl
  have hr (x : Fin n → C) (σ : V → C) (τ : W → C) (u : Fin n ⊕ W) :
      Sum.elim x (Sum.elim σ τ) (Sum.map id Sum.inr u) = Sum.elim x τ u := by
    rcases u with i | v <;> rfl
  rw [sum_colourings_sumElim]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_colourings_sumElim, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, glueGraph,
    Function.comp_apply, hl, hr]
  ring

end Values

/-! ### Values under a ring map -/

section Map

variable {K K' : Type} [CommRing K] [CommRing K'] (φ : K →+* K')

theorem identifyTerminals_map {D : Type} [Fintype D] {n m : ℕ} (occ : Fin n → Fin m)
    (T : (Fin m → D) → K) :
    identifyTerminals occ (fun y => φ (T y)) = fun x => φ (identifyTerminals occ T x) := by
  funext x
  simp only [identifyTerminals, map_sum, map_mul, map_prod]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem gadgetValue_map {C : Type} [Fintype C] (M : Matrix C C K) {n : ℕ} {V E : Type}
    [Fintype V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E) :
    gadgetValue (M.map φ) G = fun x => φ (gadgetValue M G x) := by
  funext x
  simp only [gadgetValue, map_sum, map_prod, Matrix.map_apply]

theorem blockTable_map {L R : Type} (B : Matrix L R K) (i j : L ⊕ R) :
    blockTable (B.map φ) i j = φ (blockTable B i j) := by
  rcases i with i | i <;> rcases j with j | j <;>
    simp [blockTable, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]

theorem blockGadgetValue_map {L R : Type} [Fintype L] [Fintype R] (B : Matrix L R K) {n : ℕ}
    {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E)
    (sort : Fin n ⊕ V → Fin 2) :
    blockGadgetValue (B.map φ) G sort = fun x => φ (blockGadgetValue B G sort x) := by
  funext x
  simp only [blockGadgetValue, map_sum, map_mul, map_prod, blockTable_map]
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

end Map

/-! ### Ordinary gadgets -/

section Ordinary

variable {K C : Type} [CommRing K] [Fintype C] {n : ℕ} {V W E F : Type}
  [Fintype V] [Fintype W] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq W]

/-- **The value with conjugate edges**: the value of `M` on a multigraph in
which the edge occurrences marked by `ε` carry the conjugate entries
`conj (M x y)` and the others carry `M x y`. -/
noncomputable def conjEdgeValue (conj : K →+* K) (M : Matrix C C K) {U : Type} [Fintype U]
    [DecidableEq U] (G : MultiGraph U E) (ε : E → Bool) : K :=
  ∑ σ : U → C, ∏ e, if ε e then conj (M (σ (G.src e)) (σ (G.dst e)))
    else M (σ (G.src e)) (σ (G.dst e))

/-- A gadget value as a sum over the colourings of the other vertices. -/
theorem gadgetValue_eq_sum (M : Matrix C C K) (G : MultiGraph (Fin n ⊕ V) E) (x : Fin n → C) :
    gadgetValue M G x = ∑ σ : V → C, ∏ e, M (Sum.elim x σ (G.src e)) (Sum.elim x σ (G.dst e)) := by
  unfold gadgetValue
  congr!

/-- The value of the glued graph, with conjugate edges in the first gadget, is
the Hermitian pairing of the two gadget values. -/
theorem conjEdgeValue_glueGraph (conj : K →+* K) (M : Matrix C C K)
    (G : MultiGraph (Fin n ⊕ V) E) (H : MultiGraph (Fin n ⊕ W) F) :
    conjEdgeValue conj M (glueGraph G H) (Sum.elim (fun _ => true) fun _ => false) =
      ∑ x, conj (gadgetValue M G x) * gadgetValue M H x := by
  have h := glue_weighted_sum (fun e => if Sum.elim (fun _ => true) (fun _ => false) e
      then M.map conj else M) (fun _ _ => (1 : K)) G H
  simp only [Finset.prod_const_one, one_mul, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true] at h
  have hc (x : Fin n → C) : conj (gadgetValue M G x) = gadgetValue (M.map conj) G x := by
    rw [gadgetValue_map]
  simp only [hc]
  simp only [gadgetValue_eq_sum]
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun f _ => Finset.prod_congr rfl fun e _ => ?_
  split_ifs <;> rfl

/-- With the identity in place of conjugation, the value with conjugate edges
is the partition function. -/
theorem conjEdgeValue_id (M : Matrix C C K) (G : MultiGraph V E) (ε : E → Bool) :
    conjEdgeValue (RingHom.id K) M G ε = SymPlGH.Paper.Example.partitionFunction G M := by
  simp [conjEdgeValue, SymPlGH.Paper.Example.partitionFunction]

/-- If conjugation acts on the entries of `M` as the power `N - 1`, an edge
carrying the conjugate entries is `N - 1` parallel edges. -/
theorem conjEdgeValue_eq_replicate (conj : K →+* K) (M : Matrix C C K) (N : ℕ)
    (hM : ∀ x y, conj (M x y) = M x y ^ (N - 1)) (G : MultiGraph V E) (ε : E → Bool) :
    conjEdgeValue conj M G ε = SymPlGH.Paper.Example.partitionFunction
      (replicateEdges G fun e => if ε e then N - 1 else 1) M := by
  simp only [conjEdgeValue, SymPlGH.Paper.Example.partitionFunction, replicateEdges]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  split_ifs
  · exact hM _ _
  · exact (pow_one _).symm

end Ordinary

/-! ### Gadgets of a bipartite block -/

section Block

variable {K L R : Type} [CommRing K] [Fintype L] [Fintype R] {n : ℕ} {V W E F : Type}
  [Fintype V] [Fintype W] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq W]

/-- **The value of a bipartite block on a multigraph with declared shores**:
the sum over the colourings that give every vertex a colour of its declared
shore (a row on shore `0`, a column on shore `1`) of the product of one entry of
the block per edge occurrence, read between its row end and its column end; an
edge within one shore contributes `0`. -/
noncomputable def blockValue (B : Matrix L R K) {U : Type} [Fintype U] [DecidableEq U]
    (G : MultiGraph U E) (sort : U → Fin 2) : K :=
  ∑ f : {f : U → L ⊕ R // ∀ v, shore (f v) = sort v},
    ∏ e, blockTable B (f.val (G.src e)) (f.val (G.dst e))

/-- **The block value with conjugate edges**: the block value in which the
edge occurrences marked by `ε` carry the conjugate entries. -/
noncomputable def blockConjEdgeValue (conj : K →+* K) (B : Matrix L R K) {U : Type} [Fintype U]
    [DecidableEq U] (G : MultiGraph U E) (sort : U → Fin 2) (ε : E → Bool) : K :=
  ∑ f : {f : U → L ⊕ R // ∀ v, shore (f v) = sort v},
    ∏ e, if ε e then conj (blockTable B (f.val (G.src e)) (f.val (G.dst e)))
      else blockTable B (f.val (G.src e)) (f.val (G.dst e))

/-- The indicator that a colour lies on a given shore. -/
def shoreWeight (k : Fin 2) (c : L ⊕ R) : K := if shore c = k then 1 else 0

omit [Fintype L] [Fintype R] in
theorem shoreWeight_mul_self (k : Fin 2) (c : L ⊕ R) :
    (shoreWeight k c : K) * shoreWeight k c = shoreWeight k c := by
  unfold shoreWeight; split_ifs <;> simp

/-- A sum over the colourings with declared shores is the full sum with the
product of the shore indicators. -/
theorem sum_shore_subtype {U : Type} [Fintype U] [DecidableEq U] (sort : U → Fin 2)
    {_ : Fintype {f : U → L ⊕ R // ∀ v, shore (f v) = sort v}} (g : (U → L ⊕ R) → K) :
    ∑ f : {f : U → L ⊕ R // ∀ v, shore (f v) = sort v}, g f.val =
      ∑ f : U → L ⊕ R, (∏ v, shoreWeight (sort v) (f v)) * g f := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun f : U → L ⊕ R => ∀ v, shore (f v) = sort v)
    (by simp) g, Finset.sum_filter]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases h : ∀ v, shore (f v) = sort v
  · rw [ite_eq_left h, Finset.prod_eq_one fun v _ => by simp [shoreWeight, h v], one_mul]
  · push Not at h
    obtain ⟨v, hv⟩ := h
    rw [ite_eq_right (fun h' => hv (h' v)),
      Finset.prod_eq_zero (Finset.mem_univ v) (by simp [shoreWeight, hv]), zero_mul]

/-- The block value with conjugate edges as a vertex-weighted sum. -/
theorem blockConjEdgeValue_eq_weighted (conj : K →+* K) (B : Matrix L R K) {U : Type} [Fintype U]
    [DecidableEq U] (G : MultiGraph U E) (sort : U → Fin 2) (ε : E → Bool) :
    blockConjEdgeValue conj B G sort ε = ∑ f : U → L ⊕ R, (∏ v, shoreWeight (sort v) (f v)) *
      ∏ e, if ε e then conj (blockTable B (f (G.src e)) (f (G.dst e)))
        else blockTable B (f (G.src e)) (f (G.dst e)) := by
  rw [blockConjEdgeValue, sum_shore_subtype sort
    (fun f => ∏ e, if ε e then conj (blockTable B (f (G.src e)) (f (G.dst e)))
      else blockTable B (f (G.src e)) (f (G.dst e)))]

/-- The block value as a vertex-weighted sum. -/
theorem blockValue_eq_weighted (B : Matrix L R K) {U : Type} [Fintype U] [DecidableEq U]
    (G : MultiGraph U E) (sort : U → Fin 2) :
    blockValue B G sort = ∑ f : U → L ⊕ R, (∏ v, shoreWeight (sort v) (f v)) *
      ∏ e, blockTable B (f (G.src e)) (f (G.dst e)) := by
  rw [blockValue, sum_shore_subtype sort (fun f => ∏ e, blockTable B (f (G.src e)) (f (G.dst e)))]

/-- A gadget value of a bipartite block: the indicator of the shores at the
terminals times the vertex-weighted sum over the other vertices. -/
theorem blockGadgetValue_eq_weighted (B : Matrix L R K) (G : MultiGraph (Fin n ⊕ V) E)
    (word : Fin n → Fin 2) (sort : V → Fin 2) (x : Fin n → L ⊕ R) :
    blockGadgetValue B G (Sum.elim word sort) x =
      (∏ i, shoreWeight (word i) (x i)) *
        ∑ σ : V → L ⊕ R, (∏ v, shoreWeight (sort v) (σ v)) *
          ∏ e, blockTable B (Sum.elim x σ (G.src e)) (Sum.elim x σ (G.dst e)) := by
  classical
  have hdef : blockGadgetValue B G (Sum.elim word sort) x =
      ∑ f : {f : Fin n ⊕ V → L ⊕ R // ∀ v, shore (f v) = Sum.elim word sort v},
        (∏ i, if f.val (.inl i) = x i then (1 : K) else 0) *
          ∏ e, blockTable B (f.val (G.src e)) (f.val (G.dst e)) := by
    unfold blockGadgetValue
    congr!
  rw [hdef, sum_shore_subtype (Sum.elim word sort)
      (fun f => (∏ i, if f (.inl i) = x i then (1 : K) else 0) *
        ∏ e, blockTable B (f (G.src e)) (f (G.dst e))),
    sum_colourings_sumElim, Finset.sum_eq_single x, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, ite_true,
      Finset.prod_const_one, one_mul]
    ring
  · intro y _ hy
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
      by_contra h
      push Not at h
      exact hy (funext h)
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]
    simp
  · simp

/-- The value of the glued graph of two block gadgets with the same boundary
word, with conjugate edges in the first gadget, is the Hermitian pairing of the
two gadget values. -/
theorem blockConjEdgeValue_glueGraph (conj : K →+* K) (B : Matrix L R K)
    (G : MultiGraph (Fin n ⊕ V) E) (H : MultiGraph (Fin n ⊕ W) F) (word : Fin n → Fin 2)
    (sG : V → Fin 2) (sH : W → Fin 2) :
    blockConjEdgeValue conj B (glueGraph G H) (Sum.elim word (Sum.elim sG sH))
        (Sum.elim (fun _ => true) fun _ => false) =
      ∑ x, conj (blockGadgetValue B G (Sum.elim word sG) x) *
        blockGadgetValue B H (Sum.elim word sH) x := by
  have h := glue_weighted_sum (Sum.elim (fun _ => blockTable (B.map conj)) fun _ => blockTable B)
    (fun u c => (shoreWeight (Sum.elim word (Sum.elim sG sH) u) c : K)) G H
  rw [blockConjEdgeValue_eq_weighted]
  refine Eq.trans ?_ (h.trans ?_)
  · refine Finset.sum_congr rfl fun f _ => congrArg₂ (· * ·) rfl
      (Finset.prod_congr rfl fun e _ => ?_)
    rcases e with e | e
    · exact (blockTable_map conj B _ _).symm
    · rfl
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  have hc : conj (blockGadgetValue B G (Sum.elim word sG) x) =
      blockGadgetValue (B.map conj) G (Sum.elim word sG) x := by
    rw [blockGadgetValue_map]
  rw [hc, blockGadgetValue_eq_weighted, blockGadgetValue_eq_weighted]
  have hsq : (∏ i, (shoreWeight (word i) (x i) : K)) * ∏ i, shoreWeight (word i) (x i) =
      ∏ i, shoreWeight (word i) (x i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => shoreWeight_mul_self _ _
  calc _ = ((∏ i, (shoreWeight (word i) (x i) : K)) * ∏ i, shoreWeight (word i) (x i)) * _ := by
          rw [hsq]
    _ = _ := by ring

/-- With the identity in place of conjugation, the block value with conjugate
edges is the block value. -/
theorem blockConjEdgeValue_id (B : Matrix L R K) {U : Type} [Fintype U] [DecidableEq U]
    (G : MultiGraph U E) (sort : U → Fin 2) (ε : E → Bool) :
    blockConjEdgeValue (RingHom.id K) B G sort ε = blockValue B G sort := by
  simp [blockConjEdgeValue, blockValue]

/-- If conjugation acts on the entries of `B` as the power `N - 1`, with
`N ≥ 2` so that the zero entries between colours of one shore are kept, an edge
carrying the conjugate entries is `N - 1` parallel edges. -/
theorem blockConjEdgeValue_eq_replicate (conj : K →+* K) (B : Matrix L R K) (N : ℕ) (hN : 2 ≤ N)
    (hB : ∀ x y, conj (B x y) = B x y ^ (N - 1)) {U : Type} [Fintype U] [DecidableEq U]
    (G : MultiGraph U E) (sort : U → Fin 2) (ε : E → Bool) :
    blockConjEdgeValue conj B G sort ε =
      blockValue B (replicateEdges G fun e => if ε e then N - 1 else 1) sort := by
  have h0 : (0 : K) ^ (N - 1) = 0 := zero_pow (by omega)
  have hT : ∀ i j, conj (blockTable B i j) = blockTable B i j ^ (N - 1) := by
    rintro (i | i) (j | j) <;>
      simp [blockTable, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, hB, h0]
  simp only [blockConjEdgeValue, blockValue, replicateEdges]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  split_ifs
  · exact hT _ _
  · exact (pow_one _).symm

end Block

/-! ### Identifying repeated terminals keeps the pairing -/

section Pullback

variable {K D : Type} [CommRing K] [Fintype D] {n m : ℕ}

open scoped Classical in
theorem identifyTerminals_apply_eq (occ : Fin n → Fin m) (T : (Fin m → D) → K)
    (x : Fin n → D) :
    identifyTerminals occ T x = ∑ y, if (fun i => y (occ i)) = x then T y else 0 := by
  classical
  unfold identifyTerminals
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_boole]
  simp only [Finset.mem_univ, true_imp_iff]
  by_cases h : (fun i => y (occ i)) = x
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right (fun hall => h (funext fun i => (hall i).symm))]
    simp

/-- With every terminal read by some slot, identifying repeated terminals keeps
the pairing `⟨s, t⟩ = ∑ x, s x * t x`. -/
theorem sum_identifyTerminals_mul (occ : Fin n → Fin m) (hocc : Function.Surjective occ)
    (S T : (Fin m → D) → K) :
    ∑ x, identifyTerminals occ S x * identifyTerminals occ T x = ∑ y, S y * T y := by
  classical
  have inj : Function.Injective fun (y : Fin m → D) (i : Fin n) => y (occ i) := by
    intro y y' h
    funext j
    obtain ⟨i, rfl⟩ := hocc j
    exact congrFun h i
  simp_rw [identifyTerminals_apply_eq occ S, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), identifyTerminals_apply_eq occ T]
  congr 1
  rw [Finset.sum_eq_single y]
  · simp
  · intro y' _ hy'
    rw [ite_eq_right]
    exact fun h => hy' (inj h)
  · simp

/-- The Hermitian form of the pairing is kept as well. -/
theorem sum_conj_identifyTerminals_mul (conj : K →+* K) (occ : Fin n → Fin m)
    (hocc : Function.Surjective occ) (S T : (Fin m → D) → K) :
    ∑ x, conj (identifyTerminals occ S x) * identifyTerminals occ T x =
      ∑ y, conj (S y) * T y := by
  have h := congrFun (identifyTerminals_map conj occ S)
  simp only [← h]
  exact sum_identifyTerminals_mul occ hocc _ T

end Pullback

/-! ### Integer matrices and powers of two -/

section Integer

/-- The partition function of an integer matrix, cast into a commutative ring, is the cast of its
partition function. -/
theorem partitionFunction_map_intCast {K C U E : Type} [CommRing K] [Fintype C] [Fintype U]
    [DecidableEq U] [Fintype E] (G : MultiGraph U E) (H : Matrix C C ℤ) :
    SymPlGH.Paper.Example.partitionFunction G (H.map (Int.cast : ℤ → K)) =
      ((SymPlGH.Paper.Example.partitionFunction G H : ℤ) : K) := by
  simp [SymPlGH.Paper.Example.partitionFunction, Matrix.map_apply]

/-- The unit `2` of `ℚ`. -/
def twoUnit : ℚˣ := Units.mk0 2 two_ne_zero

/-- The group of the powers of `2` in `ℚˣ`. -/
def twoPowers : Subgroup ℚˣ := Subgroup.closure {twoUnit}

theorem twoPowers_fg : twoPowers.FG :=
  (Subgroup.fg_iff _).mpr ⟨{twoUnit}, rfl, Set.finite_singleton _⟩

end Integer

end SymPlGH.Paper
