module

public import SymPlGH.Paper.FiniteType.BlockFRTStatement
public import SymPlGH.Paper.FiniteType.BlockFRTLive

/-!
# Finite raw type of the blocks of a matrix

A gadget differs from its live part only by the scalar of its closed
components. On the live part every vertex reaches a mark, so a colouring
with a nonzero weight keeps every colour in the support component of the
colours at the marks. Hence the tensors of a closed block are scalar
multiples of tensors of the whole matrix, read at the block colours.

In sorted mode the shore at one mark fixes the shore of every vertex of
its component. After the edges are turned to run from shore `0` to shore
`1`, a sorted gadget of a bipartite block becomes an ordinary gadget of
the whole matrix, up to the scalar of the closed components and the
indicator that the boundary colours carry the boundary shores.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.FiniteType

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Algorithm.Pfaffian
open scoped BigOperators Classical

section Rays

variable {K : Type} [Field K]

/-- Vectors that are zero or scalar multiples of images of a set with
finitely many rays have finitely many rays. -/
theorem finite_projectiveRay_of_smul_image {X Y : Type} [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (Φ : X →ₗ[K] Y) (S : Set X)
    (hS : (projectiveRay K '' S).Finite) (T : Set Y)
    (hT : ∀ t ∈ T, t = 0 ∨ ∃ s : K, ∃ u ∈ S, t = s • Φ u) :
    (projectiveRay K '' T).Finite := by
  refine ((finite_projectiveRay_image K Φ S hS).insert ⊥).subset ?_
  rintro _ ⟨t, ht, rfl⟩
  rcases hT t ht with rfl | ⟨s, u, hu, rfl⟩
  · exact Set.mem_insert_iff.mpr (Or.inl (projectiveRay_zero K))
  · by_cases hs : s = 0
    · exact Set.mem_insert_iff.mpr (Or.inl (by rw [hs, zero_smul, projectiveRay_zero]))
    · exact Set.mem_insert_iff.mpr
        (Or.inr ⟨Φ u, ⟨u, hu, rfl⟩, (projectiveRay_smul_nonzero K s hs _).symm⟩)

end Rays

section Closed

variable {n : ℕ} {V E C D K : Type} [Fintype V] [Fintype E] [Fintype C] [Fintype D]
  [CommSemiring K]

/-- On a graph in which every vertex reaches a mark, the value of the
restriction of `M` to a closed colour set equals the value of `M` at
the same boundary colours. -/
theorem boundaryGraphValue_submatrix_of_rooted (G : MultiGraph (Fin n ⊕ V) E)
    (hroot : ∀ u, ∃ i, Relation.EqvGen (EndpointStep G.src G.dst) (.inl i) u)
    (M : Matrix C C K) (emb : D → C) (hemb : Function.Injective emb)
    (hclosed : ∀ x y, M x y ≠ 0 → (x ∈ Set.range emb ↔ y ∈ Set.range emb)) (x : Fin n → D) :
    boundaryGraphValue G (fun _ => M.submatrix emb emb) (fun _ => 1) x =
      boundaryGraphValue G (fun _ => M) (fun _ => 1) (emb ∘ x) := by
  unfold boundaryGraphValue
  simp only [Finset.prod_const_one, one_mul]
  refine Fintype.sum_of_injective (fun τ : V → D => emb ∘ τ)
    (fun τ τ' h => funext fun v => hemb (congrFun h v)) _ _ ?_ ?_
  · intro c hc
    have hv : ∃ v, c v ∉ Set.range emb := by
      by_contra hall
      push Not at hall
      exact hc ⟨fun v => (hall v).choose, funext fun v => (hall v).choose_spec⟩
    obtain ⟨v, hv⟩ := hv
    by_contra hprod
    have hedge : ∀ e, M (Sum.elim (emb ∘ x) c (G.src e)) (Sum.elim (emb ∘ x) c (G.dst e)) ≠ 0 :=
      fun e h0 => hprod (Finset.prod_eq_zero (Finset.mem_univ e) h0)
    exact hv (holds_of_rooted G hroot (fun u => Sum.elim (emb ∘ x) c u ∈ Set.range emb)
      (fun i => ⟨x i, rfl⟩) (fun e => hclosed _ _ (hedge e)) (.inr v))
  · intro τ
    have hcomp : ∀ u, Sum.elim (emb ∘ x) (emb ∘ τ) u = emb (Sum.elim x τ u) := by
      rintro (i | v) <;> rfl
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [hcomp, hcomp]
    rfl

end Closed

/-- **Finite raw type of a closed colour set.** -/
theorem submatrix_frt : SubmatrixFRT := by
  intro C D K _ _ _ M emb hemb hclosed hM
  rw [ordinaryFRT_iff_distinct] at hM ⊢
  intro m
  let Φ : ((Fin m → C) → K) →ₗ[K] ((Fin m → D) → K) :=
    LinearMap.funLeft K K (fun x : Fin m → D => emb ∘ x)
  refine finite_projectiveRay_of_smul_image Φ (ordinaryMarkedTensors M m) (hM m) _ ?_
  rintro T ⟨V, E, _, _, G, ⟨Dr⟩, A, hA, rfl⟩
  have hA' : A = fun _ => M.submatrix emb emb := funext fun e => hA e
  subst hA'
  obtain ⟨s, hs⟩ := boundaryGraphValue_live G (fun _ => M.submatrix emb emb)
  refine Or.inr ⟨s, boundaryGraphValue (liveGraph G) (fun _ => M) (fun _ => 1),
    ⟨_, _, inferInstance, inferInstance, liveGraph G,
      ⟨SymPlGH.FiniteType.OrderedBoundaryDrawing.live G Dr⟩, fun _ => M, fun _ => rfl, rfl⟩, ?_⟩
  funext x
  rw [hs x, boundaryGraphValue_submatrix_of_rooted (liveGraph G) (live_rooted G) M emb hemb
    hclosed x]
  rfl

section Typed

variable {m : ℕ} {V E C S K : Type} [Fintype V] [Fintype E] [Fintype C] [CommSemiring K]

/-- A typed boundary value is the indicator that the boundary colours
carry the boundary sorts times the boundary value with the sort
indicator as vertex weight. -/
theorem typedBoundaryGraphValue_eq_weighted [DecidableEq S] (G : MultiGraph (Fin m ⊕ V) E)
    (W : E → Matrix C C K) (tag : C → S) (σ : Fin m ⊕ V → S) (x : Fin m → C) :
    typedBoundaryGraphValue G W tag σ x =
      (if ∀ i, tag (x i) = σ (.inl i) then 1 else 0) *
        vertexWeightedBoundaryValue G W (fun v c => if tag c = σ (.inr v) then 1 else 0) x := by
  by_cases hx : ∀ i, tag (x i) = σ (.inl i)
  · rw [typedBoundaryGraphValue_eq_pinned G W tag σ x hx, ite_eq_left hx, one_mul]
    unfold vertexWeightedBoundaryValue
    congr!
  · obtain ⟨i, hi⟩ := not_forall.mp hx
    rw [typedBoundaryGraphValue_zero_of_wrongPin G W tag σ x i hi, ite_eq_right hx, zero_mul]

end Typed

section Bipartite

variable {C L R K : Type} [Fintype C] [Fintype L] [Fintype R] [Field K]

/-- The two shores of `side`, numbered by `L` and `R`, as colours of `M`. -/
def blockShoreColour (side : C → Bool) (eL : L ≃ {x // side x = false})
    (eR : R ≃ {x // side x = true}) : L ⊕ R → C :=
  Sum.elim (fun l => (eL l).1) (fun r => (eR r).1)

omit [Fintype C] [Fintype L] [Fintype R] [Field K] in
theorem shoreColour_bijective (side : C → Bool) (eL : L ≃ {x // side x = false})
    (eR : R ≃ {x // side x = true}) : Function.Bijective (blockShoreColour side eL eR) := by
  constructor
  · rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (eL.injective (Subtype.ext h))
    · exact absurd ((eL a).2.symm.trans (congrArg side h ▸ (eR b).2)) (by decide)
    · exact absurd ((eR a).2.symm.trans (congrArg side h ▸ (eL b).2)) (by decide)
    · exact congrArg Sum.inr (eR.injective (Subtype.ext h))
  · intro c
    cases hc : side c
    · exact ⟨.inl (eL.symm ⟨c, hc⟩), by simp [blockShoreColour]⟩
    · exact ⟨.inr (eR.symm ⟨c, hc⟩), by simp [blockShoreColour]⟩

omit [Fintype C] [Fintype L] [Fintype R] in
theorem shoreOf_ne_of_submatrix_ne_zero (M : Matrix C C K) (side : C → Bool)
    (eL : L ≃ {x // side x = false}) (eR : R ≃ {x // side x = true})
    (hM : ∀ x y, M x y ≠ 0 → side x ≠ side y) (a b : L ⊕ R)
    (h : M.submatrix (blockShoreColour side eL eR) (blockShoreColour side eL eR) a b ≠ 0) :
    shoreOf a ≠ shoreOf b := by
  have hs := hM _ _ h
  rcases a with a | a <;> rcases b with b | b
  · exact absurd ((eL a).2.trans (eL b).2.symm) hs
  · simp [shoreOf]
  · simp [shoreOf]
  · exact absurd ((eR a).2.trans (eR b).2.symm) hs

omit [Fintype C] [Fintype L] [Fintype R] in
/-- Between shore `0` and shore `1` the double table of the block, read
in either orientation, is the entry of `M` from the row shore to the
column shore. -/
theorem doubleTable_eq_submatrix (M : Matrix C C K) (side : C → Bool)
    (eL : L ≃ {x // side x = false}) (eR : R ≃ {x // side x = true}) (a b : L ⊕ R)
    (ha : shoreOf a = 0) (hb : shoreOf b = 1) :
    doubleTable (Matrix.of fun i j => M (eL i).1 (eR j).1) a b =
        M.submatrix (blockShoreColour side eL eR) (blockShoreColour side eL eR) a b ∧
      doubleTable (Matrix.of fun i j => M (eL i).1 (eR j).1) b a =
        M.submatrix (blockShoreColour side eL eR) (blockShoreColour side eL eR) a b := by
  rcases a with a | a <;> rcases b with b | b
  · exact absurd hb (by simp [shoreOf])
  · simp [doubleTable, blockShoreColour]
  · exact absurd ha (by simp [shoreOf])
  · exact absurd ha (by simp [shoreOf])

omit [Fintype L] [Fintype R] in
theorem doubleTable_eq_zero_of_shoreOf_eq (B : Matrix L R K) (a b : L ⊕ R)
    (h : shoreOf a = shoreOf b) : doubleTable B a b = 0 := by
  rcases a with a | a <;> rcases b with b | b
  · simp [doubleTable]
  · exact absurd h (by simp [shoreOf])
  · exact absurd h (by simp [shoreOf])
  · simp [doubleTable]

theorem fin_two_iff_of_ne {p q r s : Fin 2} (hpq : p ≠ q) (hrs : r ≠ s) : (p = r ↔ q = s) := by
  revert p q r s; decide

variable {n : ℕ} {V E : Type} [Fintype V] [Fintype E]

omit [Fintype C] in
/-- On a graph in which every vertex reaches a mark and every edge joins
two sorts, with each edge turned to run from sort `0` to sort `1`, the
sort-weighted value of the double table of a bipartite block is the
ordinary value of `M` read on the shores, at boundary colours that carry
the boundary sorts. -/
theorem weightedDoubleTable_eq_boundaryGraphValue (M : Matrix C C K) (side : C → Bool)
    (eL : L ≃ {x // side x = false}) (eR : R ≃ {x // side x = true})
    (hM : ∀ x y, M x y ≠ 0 → side x ≠ side y) (G : MultiGraph (Fin n ⊕ V) E)
    (hroot : ∀ u, ∃ i, Relation.EqvGen (EndpointStep G.src G.dst) (.inl i) u)
    (σ : Fin n ⊕ V → Fin 2) (hσ : ∀ e, σ (G.src e) ≠ σ (G.dst e)) (x : Fin n → L ⊕ R)
    (hx : ∀ i, shoreOf (x i) = σ (.inl i)) :
    vertexWeightedBoundaryValue G (fun _ => doubleTable (Matrix.of fun i j => M (eL i).1 (eR j).1))
        (fun v c => if shoreOf c = σ (.inr v) then 1 else 0) x =
      boundaryGraphValue (reorientBoundaryEdges G fun e => decide (σ (G.src e) = 1))
        (fun _ => M.submatrix (blockShoreColour side eL eR) (blockShoreColour side eL eR))
          (fun _ => 1) x := by
  set N := M.submatrix (blockShoreColour side eL eR) (blockShoreColour side eL eR)
  unfold vertexWeightedBoundaryValue boundaryGraphValue
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Finset.prod_const_one, one_mul]
  by_cases hc : ∀ v, shoreOf (c v) = σ (.inr v)
  · have hall : ∀ u, shoreOf (Sum.elim x c u) = σ u := by
      rintro (i | v)
      · exact hx i
      · exact hc v
    rw [Finset.prod_eq_one (fun v _ => ite_eq_left (hc v)), one_mul]
    refine Finset.prod_congr rfl fun e _ => ?_
    simp only [reorientBoundaryEdges]
    have hs := hall (G.src e)
    have hd := hall (G.dst e)
    have hne := hσ e
    by_cases h1 : σ (G.src e) = 1
    · have h0 : σ (G.dst e) = 0 := by omega
      simp only [h1, decide_true, ite_true]
      exact (doubleTable_eq_submatrix M side eL eR _ _ (hd.trans h0) (hs.trans h1)).2
    · have h0 : σ (G.src e) = 0 := by omega
      have h1' : σ (G.dst e) = 1 := by omega
      simp only [h1, decide_false, Bool.false_eq_true, ite_false]
      exact (doubleTable_eq_submatrix M side eL eR _ _ (hs.trans h0) (hd.trans h1')).1
  · obtain ⟨v, hv⟩ := not_forall.mp hc
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right hv), zero_mul]
    symm
    by_contra hprod
    have hedge : ∀ e, shoreOf (Sum.elim x c (G.src e)) ≠ shoreOf (Sum.elim x c (G.dst e)) := by
      intro e
      have hN : N (Sum.elim x c ((reorientBoundaryEdges G fun e => decide (σ (G.src e) = 1)).src e))
          (Sum.elim x c ((reorientBoundaryEdges G fun e => decide (σ (G.src e) = 1)).dst e)) ≠ 0 :=
        fun h0 => hprod (Finset.prod_eq_zero (Finset.mem_univ e) h0)
      have := shoreOf_ne_of_submatrix_ne_zero M side eL eR hM _ _ hN
      simp only [reorientBoundaryEdges] at this
      split at this
      · exact Ne.symm this
      · exact this
    exact hv (holds_of_rooted G hroot (fun u => shoreOf (Sum.elim x c u) = σ u) hx
      (fun e => fin_two_iff_of_ne (hedge e) (hσ e)) (.inr v))

end Bipartite

/-- **Finite raw type of a bipartite block.** -/
theorem bipartite_block_frt : BipartiteBlockFRT := by
  intro C L R K _ _ _ _ M side eL eR hM hFRT
  have hN : OrdinaryFRT (M.submatrix (blockShoreColour side eL eR) (blockShoreColour side eL eR)) :=
    submatrix_frt M _ (shoreColour_bijective side eL eR).1
      (fun x y _ => by simp [((shoreColour_bijective side eL eR).2.range_eq)]) hFRT
  rw [ordinaryFRT_iff_distinct] at hN
  rw [sortedFRT_iff_distinct]
  intro m word
  let χ : (Fin m → L ⊕ R) → K := fun x => if ∀ i, shoreOf (x i) = word i then 1 else 0
  let Ψ : ((Fin m → L ⊕ R) → K) →ₗ[K] ((Fin m → L ⊕ R) → K) :=
    { toFun := fun g x => χ x * g x
      map_add' := fun g g' => funext fun x => mul_add _ _ _
      map_smul' := fun a g => funext fun x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  refine finite_projectiveRay_of_smul_image Ψ _ (hN m) _ ?_
  rintro T ⟨V, E, _, _, G, ⟨Dr⟩, sort, rfl⟩
  set σ : Fin m ⊕ V → Fin 2 := Sum.elim word sort
  by_cases hproper : ∀ e, σ (G.src e) ≠ σ (G.dst e)
  · obtain ⟨s, hs⟩ := vertexWeightedBoundaryValue_live G
      (fun _ => doubleTable (Matrix.of fun i j => M (eL i).1 (eR j).1))
      (fun v c => if shoreOf c = σ (.inr v) then 1 else 0)
    let σ' : Fin m ⊕ LiveVertex G → Fin 2 := Sum.elim word fun v => sort v.1
    have hσ' : ∀ u (hu : Reach G u), σ' (liveVertex G u hu) = σ u := by
      rintro (i | v) hu <;> rfl
    have hproper' : ∀ e, σ' ((liveGraph G).src e) ≠ σ' ((liveGraph G).dst e) := by
      intro e
      change σ' (liveVertex G _ e.2) ≠ σ' (liveVertex G _ (reach_dst e.1 e.2))
      rw [hσ', hσ']
      exact hproper e.1
    let flip : LiveEdge G → Bool := fun e => decide (σ' ((liveGraph G).src e) = 1)
    refine Or.inr ⟨s, boundaryGraphValue (reorientBoundaryEdges (liveGraph G) flip)
      (fun _ => M.submatrix (blockShoreColour side eL eR)
        (blockShoreColour side eL eR)) (fun _ => 1),
      ⟨_, _, inferInstance, inferInstance, reorientBoundaryEdges (liveGraph G) flip,
        ⟨orderedBoundaryDrawingReorient (SymPlGH.FiniteType.OrderedBoundaryDrawing.live G Dr) flip⟩,
        fun _ => _, fun _ => rfl, rfl⟩, ?_⟩
    funext x
    refine (typedBoundaryGraphValue_eq_weighted _ _ _ _ x).trans ?_
    refine (congrArg (HMul.hMul _) (hs x)).trans ?_
    change _ = s * (χ x * _)
    by_cases hx : ∀ i, shoreOf (x i) = word i
    · have h := weightedDoubleTable_eq_boundaryGraphValue M side eL eR hM (liveGraph G)
        (live_rooted G) σ' hproper' x hx
      have h1 : (if ∀ i, shoreOf (x i) = σ (.inl i) then (1 : K) else 0) = 1 := ite_eq_left hx
      have h2 : χ x = 1 := ite_eq_left hx
      rw [h1, h2, one_mul, one_mul]
      exact congrArg (HMul.hMul s) h
    · have h1 : (if ∀ i, shoreOf (x i) = σ (.inl i) then (1 : K) else 0) = 0 := ite_eq_right hx
      have h2 : χ x = 0 := ite_eq_right hx
      rw [h1, h2, zero_mul, zero_mul, mul_zero]
  · left
    obtain ⟨e0, he0⟩ := not_forall_not.mp hproper
    funext x
    rw [typedBoundaryGraphValue_eq_weighted]
    by_cases hx : ∀ i, shoreOf (x i) = σ (.inl i)
    · rw [ite_eq_left hx]
      unfold vertexWeightedBoundaryValue
      rw [Finset.sum_eq_zero, mul_zero]
      · rfl
      intro c _
      by_cases hc : ∀ v, shoreOf (c v) = σ (.inr v)
      · have hall : ∀ u, shoreOf (Sum.elim x c u) = σ u := by
          rintro (i | v)
          · exact hx i
          · exact hc v
        rw [Finset.prod_eq_zero (Finset.mem_univ e0)
          (doubleTable_eq_zero_of_shoreOf_eq _ _ _ (by rw [hall, hall, he0])), mul_zero]
      · obtain ⟨v, hv⟩ := not_forall.mp hc
        rw [Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right hv), zero_mul]
    · rw [ite_eq_right hx, zero_mul]
      rfl

end SymPlGH.Paper.FiniteType
