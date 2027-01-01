module

public import SymPlGH.FiniteType.Basic
public import SymPlGH.Paper.Choices.Defs

@[expose] public section

attribute [local simp] Function.swap

/-!
# Sheets with proportional core moments have finite raw type together

Section 47. A table in sheet form is
`D(x, y) = μ θ_x θ'_y H(a_x, b_y)`, with a nonzero scalar `μ`, root-of-unity
gauges `θ`, `θ'` and onto core labels `a`, `b`; in ordinary mode
`M(x, y) = μ θ_x θ_y H(a_x, a_y)`. The core moment of a core label `c` at
degree `d` is the sum of `θ_x^d` over the colours `x` of label `c`.

On an open plane graph the value of such a table factors: every edge gives
`μ`, every vertex of degree `d` gives `θ^d`, and the sum over the colours of
an unmarked vertex of one core label is its core moment. So the boundary
tensor is `μ^{|E|}` times an injective linear image of a core tensor, which
has the core moments at the unmarked vertices and none at the marked ones,
and the linear map depends only on the degrees of the marked vertices modulo
a common order of the gauges. When the core moments of two tables with the
same core are proportional degree by degree, with nonzero scalars, their
core tensors are proportional graph by graph. Hence the two tables have
finite raw type together, in both modes.

* `physicalValue_eq`: the factorization through the core tensor.
* `projectiveRay_finite_iff_of_lifts`: finitely many rays upstairs and
  downstairs under finitely many injective linear maps.
* `sortedFRT_iff_of_sheetForm` and `ordinaryFRT_iff_of_sheetForm`: the two
  modes for abstract sheet-form tables; the primed forms state the core
  moments as sums over the fibres of the labels.
* `GridPresentation.sortedFRT_sheet_iff` and
  `GridPresentation.ordinaryFRT_ordinarySheet_iff`: the same for the sheets of
  two presentations with one core up to relabelling.
-/

noncomputable section


namespace SymPlGH.Paper.Choices

open SymPlGH.FiniteType SymPlGH.Structure SymPlGH
open scoped BigOperators Classical

section Generic

variable {I V E P C K : Type} [Fintype I] [Fintype V] [Fintype E] [Fintype P] [Fintype C]
  [Field K]

/-- The degree of a vertex: the number of edge ends at it (a loop counts twice). -/
def vertexDegree (G : PlanarHom.MultiGraph (I ⊕ V) E) (w : I ⊕ V) : ℕ :=
  (Finset.univ.filter fun e => G.src e = w).card + (Finset.univ.filter fun e => G.dst e = w).card

/-- The core moment `∑_{π p = c} θ_p^d` of the colours with core label `c`. -/
def fibreMoment (π : P → C) (θ : P → K) (c : C) (d : ℕ) : K :=
  ∑ p, if π p = c then θ p ^ d else 0

/-- The boundary value of a table `D` on physical colours, with a vertex weight
`ω v` read on core labels at every unmarked vertex. -/
def physicalValue (G : PlanarHom.MultiGraph (I ⊕ V) E) (D : Matrix P P K) (π : P → C)
    (ω : V → C → K) (x : I → P) : K :=
  ∑ f : V → P, (∏ v, ω v (π (f v))) *
    ∏ e, D (Sum.elim x f (G.src e)) (Sum.elim x f (G.dst e))

/-- The core tensor: core labels at the marked vertices, the sum over core
labels at the unmarked vertices, each weighted by its moment `M` at its
degree. -/
def coreValue (G : PlanarHom.MultiGraph (I ⊕ V) E) (W : Matrix C C K) (ω : V → C → K)
    (M : C → ℕ → K) (a : I → C) : K :=
  ∑ c : V → C, (∏ v, ω v (c v) * M (c v) (vertexDegree G (.inr v))) *
    ∏ e, W (Sum.elim a c (G.src e)) (Sum.elim a c (G.dst e))

theorem prod_comp_eq_prod_pow {X : Type} [Fintype X] [DecidableEq X] (s : E → X) (φ : X → K) :
    ∏ e, φ (s e) = ∏ w, φ w ^ (Finset.univ.filter fun e => s e = w).card := by
  rw [← Finset.prod_fiberwise Finset.univ s (fun e => φ (s e))]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => φ w) (fun e he => by rw [(Finset.mem_filter.mp he).2]),
    Finset.prod_const]

omit [Fintype P] [Fintype C] in
/-- Edge products of a sheet-form table: `μ` per edge, `θ^d` per vertex. -/
theorem edgeProduct_eq (G : PlanarHom.MultiGraph (I ⊕ V) E) {D : Matrix P P K} {W : Matrix C C K}
    {π : P → C} {θ : P → K} {μ : K}
    (hD : ∀ p p', D p p' = μ * θ p * θ p' * W (π p) (π p')) (g : I ⊕ V → P) :
    ∏ e, D (g (G.src e)) (g (G.dst e)) =
      μ ^ Fintype.card E * (∏ w, θ (g w) ^ vertexDegree G w) *
        ∏ e, W (π (g (G.src e))) (π (g (G.dst e))) := by
  simp only [hD, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [prod_comp_eq_prod_pow G.src (fun w => θ (g w)),
    prod_comp_eq_prod_pow G.dst (fun w => θ (g w))]
  simp only [vertexDegree, pow_add, Finset.prod_mul_distrib]
  ring

/-- Summing over colours with fixed core labels gives the products of fibre
sums. -/
theorem sum_comp_mul_prod (π : P → C) (F : (V → C) → K) (φ : V → P → K) :
    ∑ f : V → P, F (π ∘ f) * ∏ v, φ v (f v) =
      ∑ c : V → C, F c * ∏ v, ∑ p, if π p = c v then φ v p else 0 := by
  simp_rw [Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_eq_single (π ∘ f)]
  · simp
  · intro c _ hc
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hc
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (by
        simp only [Function.comp_apply] at hv; simp [Ne.symm hv]),
      mul_zero]
  · simp

/-- **Factorization through the core tensor.** At a sheet-form table the
boundary value is `μ^{|E|}`, times `θ^d` at every marked vertex of degree `d`,
times the core tensor with the core moments of the table. -/
theorem physicalValue_eq (G : PlanarHom.MultiGraph (I ⊕ V) E) {D : Matrix P P K}
    {W : Matrix C C K} {π : P → C} {θ : P → K} {μ : K}
    (hD : ∀ p p', D p p' = μ * θ p * θ p' * W (π p) (π p')) (ω : V → C → K) (x : I → P) :
    physicalValue G D π ω x =
      μ ^ Fintype.card E * (∏ i, θ (x i) ^ vertexDegree G (.inl i)) *
        coreValue G W ω (fibreMoment π θ) (π ∘ x) := by
  have hcomp : ∀ f : V → P, π ∘ Sum.elim x f = Sum.elim (π ∘ x) (π ∘ f) := fun f => by
    funext w; cases w <;> rfl
  have step : ∀ f : V → P, (∏ v, ω v (π (f v))) *
      ∏ e, D (Sum.elim x f (G.src e)) (Sum.elim x f (G.dst e)) =
      μ ^ Fintype.card E * (∏ i, θ (x i) ^ vertexDegree G (.inl i)) *
        (((∏ v, ω v ((π ∘ f) v)) * ∏ e, W (Sum.elim (π ∘ x) (π ∘ f) (G.src e))
          (Sum.elim (π ∘ x) (π ∘ f) (G.dst e))) *
          ∏ v, θ (f v) ^ vertexDegree G (.inr v)) := by
    intro f
    rw [edgeProduct_eq G hD, Fintype.prod_sum_type]
    have hW : ∀ e, W (π (Sum.elim x f (G.src e))) (π (Sum.elim x f (G.dst e))) =
        W (Sum.elim (π ∘ x) (π ∘ f) (G.src e)) (Sum.elim (π ∘ x) (π ∘ f) (G.dst e)) := fun e => by
      rw [← hcomp]; rfl
    simp only [hW, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    ring
  unfold physicalValue coreValue
  simp_rw [step]
  rw [← Finset.mul_sum, sum_comp_mul_prod π
    (fun c => (∏ v, ω v (c v)) * ∏ e, W (Sum.elim (π ∘ x) c (G.src e))
      (Sum.elim (π ∘ x) c (G.dst e)))
    (fun v p => θ p ^ vertexDegree G (.inr v))]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.prod_mul_distrib]
  simp only [fibreMoment]
  ring

omit [Fintype I] in
/-- Proportional moments give proportional core tensors: if at every unmarked
vertex of nonzero weight the moment `M'` at its degree is `κ_v` times `M`,
the core tensor of `M'` is `∏_v κ_v` times that of `M`. -/
theorem coreValue_of_proportional (G : PlanarHom.MultiGraph (I ⊕ V) E) (W : Matrix C C K)
    (ω : V → C → K) (M M' : C → ℕ → K) (κ : V → K)
    (h : ∀ v c, ω v c ≠ 0 → M' c (vertexDegree G (.inr v)) = κ v * M c (vertexDegree G (.inr v)))
    (a : I → C) :
    coreValue G W ω M' a = (∏ v, κ v) * coreValue G W ω M a := by
  unfold coreValue
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hv : ∀ v, ω v (c v) * M' (c v) (vertexDegree G (.inr v)) =
      κ v * (ω v (c v) * M (c v) (vertexDegree G (.inr v))) := fun v => by
    by_cases hw : ω v (c v) = 0
    · simp [hw]
    · rw [h v (c v) hw]; ring
  simp_rw [hv, Finset.prod_mul_distrib]
  ring

/-- The linear map from core tensors to physical tensors at marked degrees `r`:
pull back along the core labels and multiply by `θ^{r_i}` at every slot. -/
def phaseLift {m : ℕ} (π : P → C) (θ : P → K) (r : Fin m → ℕ) :
    ((Fin m → C) → K) →ₗ[K] ((Fin m → P) → K) where
  toFun t x := (∏ i, θ (x i) ^ r i) * t (π ∘ x)
  map_add' t t' := by funext x; simp only [Pi.add_apply]; ring
  map_smul' u t := by funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

omit [Fintype P] [Fintype C] in
theorem phaseLift_injective {m : ℕ} {π : P → C} {θ : P → K} (hπ : Function.Surjective π)
    (hθ : ∀ p, θ p ≠ 0) (r : Fin m → ℕ) : Function.Injective (phaseLift π θ r) := by
  intro t t' h
  funext a
  let x : Fin m → P := fun i => Function.surjInv hπ (a i)
  have hx : π ∘ x = a := funext fun i => Function.surjInv_eq hπ (a i)
  have e := congrFun h x
  simp only [phaseLift, LinearMap.coe_mk, AddHom.coe_mk] at e
  rw [← hx]
  exact mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hθ _)) e

/-- **Rays under finitely many injective linear maps.** If every tensor of `S`
is a nonzero multiple of an image `Ψ_r t` of a tensor of `T`, and every tensor
of `T` arises so, then `S` has finitely many rays exactly when `T` does. -/
theorem projectiveRay_finite_iff_of_lifts {X Y ρ : Type} [Finite ρ]
    (Ψ : ρ → (Y → K) →ₗ[K] (X → K)) (hΨ : ∀ r, Function.Injective (Ψ r))
    (S : Set (X → K)) (T : Set (Y → K))
    (hS : ∀ f ∈ S, ∃ r, ∃ t ∈ T, ∃ u : K, u ≠ 0 ∧ f = u • Ψ r t)
    (hT : ∀ t ∈ T, ∃ r, ∃ f ∈ S, ∃ u : K, u ≠ 0 ∧ f = u • Ψ r t) :
    (projectiveRay K '' S).Finite ↔ (projectiveRay K '' T).Finite := by
  constructor
  · intro hfin
    refine (Set.finite_iUnion fun r => hfin.image (Submodule.comap (Ψ r))).subset ?_
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨r, f, hf, u, hu, rfl⟩ := hT t ht
    refine Set.mem_iUnion.mpr ⟨r, projectiveRay K (u • Ψ r t), ⟨_, hf, rfl⟩, ?_⟩
    rw [projectiveRay_smul_nonzero K u hu, ← projectiveRay_map,
      Submodule.comap_map_eq_of_injective (hΨ r)]
  · intro hfin
    refine (Set.finite_iUnion fun r => hfin.image (Submodule.map (Ψ r))).subset ?_
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨r, t, ht, u, hu, rfl⟩ := hS f hf
    refine Set.mem_iUnion.mpr ⟨r, projectiveRay K t, ⟨_, ht, rfl⟩, ?_⟩
    rw [projectiveRay_smul_nonzero K u hu, ← projectiveRay_map]

/-- Root-of-unity gauges have a common positive order. -/
theorem exists_common_gauge_order (θ : P → K) (hθ : ∀ p, IsOfFinOrder (θ p)) :
    ∃ N, 0 < N ∧ ∀ p, θ p ^ N = 1 := by
  refine ⟨∏ p, orderOf (θ p), Finset.prod_pos fun p _ => (hθ p).orderOf_pos, fun p => ?_⟩
  exact orderOf_dvd_iff_pow_eq_one.mp (Finset.dvd_prod_of_mem _ (Finset.mem_univ p))

theorem pow_eq_pow_mod_order {x : K} {N : ℕ} (hx : x ^ N = 1) (d : ℕ) : x ^ d = x ^ (d % N) := by
  conv_lhs => rw [← Nat.div_add_mod d N]
  rw [pow_add, pow_mul, hx, one_pow, one_mul]

/-- A boundary value of a sheet-form table is `μ^{|E|}` times the phase lift,
at the marked degrees reduced modulo a common order `N`, of the core tensor. -/
theorem physicalValue_eq_smul_phaseLift {m : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : PlanarHom.MultiGraph (Fin m ⊕ V) E) {D : Matrix P P K}
    {W : Matrix C C K} {π : P → C} {θ : P → K} {μ : K} {N : ℕ} (hN : 0 < N)
    (hθN : ∀ p, θ p ^ N = 1)
    (hD : ∀ p p', D p p' = μ * θ p * θ p' * W (π p) (π p')) (ω : V → C → K)
    (pin : (Fin m → C) → K) :
    (fun x => pin (π ∘ x) * physicalValue G D π ω x) =
      μ ^ Fintype.card E • phaseLift π θ
        (fun i => ((⟨vertexDegree G (.inl i) % N, Nat.mod_lt _ hN⟩ : Fin N) : ℕ))
        (fun a => pin a * coreValue G W ω (fibreMoment π θ) a) := by
  funext x
  simp only [physicalValue_eq G hD, phaseLift, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
    smul_eq_mul]
  rw [Finset.prod_congr rfl fun i _ => pow_eq_pow_mod_order (hθN (x i)) (vertexDegree G (.inl i))]
  ring

end Generic
section Sorted

variable {L R C₁ C₂ K : Type} [Fintype L] [Fintype R] [Fintype C₁] [Fintype C₂] [Field K]

/-- The vertex weight of a declared shore, read on core labels. -/
def shoreWeight {V : Type} (sort : V → Fin 2) (v : V) (c : C₁ ⊕ C₂) : K :=
  if shoreOf c = sort v then 1 else 0

/-- The core tensor of a sorted open graph: zero at marks of the wrong shore,
otherwise the core value of the double core table with the moments `M`. -/
def sortedCoreValue {m : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : PlanarHom.MultiGraph (Fin m ⊕ V) E) (H : Matrix C₁ C₂ K) (M : C₁ ⊕ C₂ → ℕ → K)
    (sort : Fin m ⊕ V → Fin 2) (a : Fin m → C₁ ⊕ C₂) : K :=
  (∏ i, if shoreOf (a i) = sort (.inl i) then (1 : K) else 0) *
    coreValue G (doubleTable H) (shoreWeight (fun v => sort (.inr v))) M a

/-- The sorted core tensors at `m` distinct ordered marks of shores `word`. -/
def sortedCoreTensors (H : Matrix C₁ C₂ K) (M : C₁ ⊕ C₂ → ℕ → K) {m : ℕ}
    (word : Fin m → Fin 2) : Set ((Fin m → C₁ ⊕ C₂) → K) :=
  {t | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E)
    (G : PlanarHom.MultiGraph (Fin m ⊕ V) E),
    Nonempty (OrderedBoundaryDrawing G) ∧ ∃ sort : V → Fin 2,
      t = sortedCoreValue G H M (Sum.elim word sort)}

omit [Fintype L] [Fintype R] [Fintype C₁] [Fintype C₂] in
theorem shoreOf_map (a : L → C₁) (b : R → C₂) (p : L ⊕ R) :
    shoreOf (Sum.map a b p) = shoreOf p := by
  cases p <;> rfl

omit [Fintype L] [Fintype R] [Fintype C₁] [Fintype C₂] in
theorem doubleTable_eq_of_sheetForm {D : Matrix L R K} {H : Matrix C₁ C₂ K} {μ : K}
    {θ : L → K} {θ' : R → K} {a : L → C₁} {b : R → C₂}
    (hD : ∀ x y, D x y = μ * θ x * θ' y * H (a x) (b y)) (p p' : L ⊕ R) :
    doubleTable D p p' = μ * Sum.elim θ θ' p * Sum.elim θ θ' p' *
      doubleTable H (Sum.map a b p) (Sum.map a b p') := by
  rcases p with x | y <;> rcases p' with x' | y' <;>
    simp only [doubleTable, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        Matrix.transpose_apply,
      Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr, hD, mul_zero]
  ring

omit [Fintype C₁] [Fintype C₂] in
theorem fibreMoment_inl (a : L → C₁) (b : R → C₂) (θ : L → K) (θ' : R → K) (c : C₁) (d : ℕ) :
    fibreMoment (Sum.map a b) (Sum.elim θ θ') (.inl c) d = fibreMoment a θ c d := by
  simp [fibreMoment, Fintype.sum_sum_type]

omit [Fintype C₁] [Fintype C₂] in
theorem fibreMoment_inr (a : L → C₁) (b : R → C₂) (θ : L → K) (θ' : R → K) (c : C₂) (d : ℕ) :
    fibreMoment (Sum.map a b) (Sum.elim θ θ') (.inr c) d = fibreMoment b θ' c d := by
  simp [fibreMoment, Fintype.sum_sum_type]

omit [Fintype C₁] [Fintype C₂] in
/-- The sorted boundary value of a table is the shore indicator of the marks
times its physical value with the shore weights. -/
theorem typedValue_eq_physicalValue {m : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : PlanarHom.MultiGraph (Fin m ⊕ V) E) (D : Matrix L R K) (a : L → C₁) (b : R → C₂)
    (sort : Fin m ⊕ V → Fin 2) (x : Fin m → L ⊕ R) :
    typedBoundaryGraphValue G (fun _ => doubleTable D) shoreOf sort x =
      (∏ i, if shoreOf ((Sum.map a b ∘ x) i) = sort (.inl i) then (1 : K) else 0) *
        physicalValue G (doubleTable D) (Sum.map a b) (shoreWeight (fun v => sort (.inr v))) x := by
  by_cases fits : ∀ i, shoreOf (x i) = sort (.inl i)
  · rw [typedBoundaryGraphValue_eq_pinned G _ shoreOf sort x fits]
    simp only [Function.comp_apply, shoreOf_map, fits, ite_true, Finset.prod_const_one, one_mul,
      physicalValue, shoreWeight]
    refine Finset.sum_congr rfl fun f _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    split_ifs <;> rfl
  · obtain ⟨i, hi⟩ := not_forall.mp fits
    rw [typedBoundaryGraphValue_zero_of_wrongPin G _ shoreOf sort x i hi,
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [shoreOf_map, hi]), zero_mul]

/-- Sorted finite raw type of a sheet-form table is finiteness of the rays of
the core tensors, for any moments `M` to which the table's core moments are
proportional degree by degree, with nonzero scalars, on each shore. -/
theorem sortedFRT_iff_core (D : Matrix L R K) (H : Matrix C₁ C₂ K) (μ : K) (hμ : μ ≠ 0)
    (θ : L → K) (θ' : R → K) (hθ : ∀ x, IsOfFinOrder (θ x)) (hθ' : ∀ y, IsOfFinOrder (θ' y))
    (a : L → C₁) (b : R → C₂) (ha : Function.Surjective a) (hb : Function.Surjective b)
    (hD : ∀ x y, D x y = μ * θ x * θ' y * H (a x) (b y)) (M : C₁ ⊕ C₂ → ℕ → K)
    (hL : ∀ d, ∃ κ : K, κ ≠ 0 ∧ ∀ c, fibreMoment a θ c d = κ * M (.inl c) d)
    (hR : ∀ d, ∃ κ : K, κ ≠ 0 ∧ ∀ c, fibreMoment b θ' c d = κ * M (.inr c) d) :
    SortedFRT D ↔ ∀ m (word : Fin m → Fin 2),
      (projectiveRay K '' sortedCoreTensors H M word).Finite := by
  choose κL hκL0 hκL using hL
  choose κR hκR0 hκR using hR
  have hθ2 : ∀ p, IsOfFinOrder (Sum.elim θ θ' p) := fun p => by cases p <;> simp [hθ, hθ']
  obtain ⟨N, hN, hθN⟩ := exists_common_gauge_order _ hθ2
  have hπ : Function.Surjective (Sum.map a b) := by
    rintro (c | c)
    · obtain ⟨x, rfl⟩ := ha c; exact ⟨.inl x, rfl⟩
    · obtain ⟨y, rfl⟩ := hb c; exact ⟨.inr y, rfl⟩
  have hD2 := doubleTable_eq_of_sheetForm hD
  have hcore : ∀ {m : ℕ} {V E : Type} [Fintype V] [Fintype E]
      (G : PlanarHom.MultiGraph (Fin m ⊕ V) E) (sort : Fin m ⊕ V → Fin 2),
      (fun a' => (∏ i, if shoreOf (a' i) = sort (.inl i) then (1 : K) else 0) *
        coreValue G (doubleTable H) (shoreWeight (fun v => sort (.inr v)))
          (fibreMoment (Sum.map a b) (Sum.elim θ θ')) a') =
      (∏ v, if sort (.inr v) = 0 then κL (vertexDegree G (.inr v))
        else κR (vertexDegree G (.inr v))) • sortedCoreValue G H M sort := by
    intro m V E _ _ G sort
    funext a'
    simp only [sortedCoreValue, Pi.smul_apply, smul_eq_mul]
    rw [coreValue_of_proportional G _ _ M _ _ ?_ a']
    · ring
    intro v c hw
    have hs : shoreOf c = sort (.inr v) := by
      by_contra hne
      exact hw (by simp [shoreWeight, hne])
    rcases c with c | c
    · have h0 : sort (.inr v) = 0 := hs.symm
      simp [h0, fibreMoment_inl, hκL]
    · have h1 : sort (.inr v) = 1 := hs.symm
      simp [h1, fibreMoment_inr, hκR]
  have hκne : ∀ {m : ℕ} {V E : Type} [Fintype V] [Fintype E]
      (G : PlanarHom.MultiGraph (Fin m ⊕ V) E) (sort : Fin m ⊕ V → Fin 2),
      (∏ v, if sort (.inr v) = 0 then κL (vertexDegree G (.inr v))
        else κR (vertexDegree G (.inr v))) ≠ 0 := by
    intro m V E _ _ G sort
    refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
    split_ifs
    · exact hκL0 _
    · exact hκR0 _
  have hval : ∀ {m : ℕ} {V E : Type} [Fintype V] [Fintype E]
      (G : PlanarHom.MultiGraph (Fin m ⊕ V) E) (sort : Fin m ⊕ V → Fin 2),
      typedBoundaryGraphValue G (fun _ => doubleTable D) shoreOf sort =
        (μ ^ Fintype.card E * ∏ v, if sort (.inr v) = 0 then κL (vertexDegree G (.inr v))
          else κR (vertexDegree G (.inr v))) •
          phaseLift (Sum.map a b) (Sum.elim θ θ')
            (fun i => ((⟨vertexDegree G (.inl i) % N, Nat.mod_lt _ hN⟩ : Fin N) : ℕ))
            (sortedCoreValue G H M sort) := by
    intro m V E _ _ G sort
    have e := physicalValue_eq_smul_phaseLift G hN hθN hD2
      (shoreWeight (fun v => sort (.inr v)))
      (fun a' => ∏ i, if shoreOf (a' i) = sort (.inl i) then (1 : K) else 0)
    rw [hcore G sort, map_smul, smul_smul] at e
    rw [← e]
    funext x
    exact typedValue_eq_physicalValue G D a b _ x
  rw [sortedFRT_iff_distinct]
  refine forall_congr' fun m => forall_congr' fun word => ?_
  refine projectiveRay_finite_iff_of_lifts
    (fun r : Fin m → Fin N => phaseLift (Sum.map a b) (Sum.elim θ θ') (fun i => (r i : ℕ)))
    (fun r => phaseLift_injective hπ (fun p => (hθ2 p).isUnit.ne_zero) _) _ _ ?_ ?_
  · rintro f ⟨V, E, hV, hE, G, hG, sort, rfl⟩
    exact ⟨_, _, ⟨V, E, hV, hE, G, hG, sort, rfl⟩, _,
      mul_ne_zero (pow_ne_zero _ hμ) (hκne G _), hval G _⟩
  · rintro t ⟨V, E, hV, hE, G, hG, sort, rfl⟩
    exact ⟨_, _, ⟨V, E, hV, hE, G, hG, sort, rfl⟩, _,
      mul_ne_zero (pow_ne_zero _ hμ) (hκne G _), hval G _⟩

/-- **Sheets with proportional core moments, sorted mode** (Section 47).
Two tables in sheet form `μ θ_x θ'_y H(a_x, b_y)` and `μ' φ_x φ'_y H(a'_x, b'_y)`
with the same core `H`, onto labels, root-of-unity gauges and, on each shore,
core moments proportional degree by degree with nonzero scalars, have sorted
finite raw type together. -/
theorem sortedFRT_iff_of_sheetForm {L' R' : Type} [Fintype L'] [Fintype R']
    (H : Matrix C₁ C₂ K)
    (D : Matrix L R K) (μ : K) (hμ : μ ≠ 0) (θ : L → K) (θ' : R → K)
    (hθ : ∀ x, IsOfFinOrder (θ x)) (hθ' : ∀ y, IsOfFinOrder (θ' y))
    (a : L → C₁) (b : R → C₂) (ha : Function.Surjective a) (hb : Function.Surjective b)
    (hD : ∀ x y, D x y = μ * θ x * θ' y * H (a x) (b y))
    (D' : Matrix L' R' K) (μ' : K) (hμ' : μ' ≠ 0) (φ : L' → K) (φ' : R' → K)
    (hφ : ∀ x, IsOfFinOrder (φ x)) (hφ' : ∀ y, IsOfFinOrder (φ' y))
    (a' : L' → C₁) (b' : R' → C₂) (ha' : Function.Surjective a') (hb' : Function.Surjective b')
    (hD' : ∀ x y, D' x y = μ' * φ x * φ' y * H (a' x) (b' y))
    (hL : ∀ d, ∃ κ : K, κ ≠ 0 ∧ ∀ c, fibreMoment a' φ c d = κ * fibreMoment a θ c d)
    (hR : ∀ d, ∃ κ : K, κ ≠ 0 ∧ ∀ c, fibreMoment b' φ' c d = κ * fibreMoment b θ' c d) :
    SortedFRT D ↔ SortedFRT D' := by
  rw [sortedFRT_iff_core D H μ hμ θ θ' hθ hθ' a b ha hb hD
      (fun c d => Sum.elim (fibreMoment a θ) (fibreMoment b θ') c d)
      (fun d => ⟨1, one_ne_zero, fun c => (one_mul _).symm⟩)
      (fun d => ⟨1, one_ne_zero, fun c => (one_mul _).symm⟩),
    sortedFRT_iff_core D' H μ' hμ' φ φ' hφ hφ' a' b' ha' hb' hD'
      (fun c d => Sum.elim (fibreMoment a θ) (fibreMoment b θ') c d)
      (fun d => let ⟨κ, h0, h⟩ := hL d; ⟨κ, h0, fun c => h c⟩)
      (fun d => let ⟨κ, h0, h⟩ := hR d; ⟨κ, h0, fun c => h c⟩)]

end Sorted

section Ordinary

variable {Q C K : Type} [Fintype Q] [Fintype C] [Field K]

/-- The ordinary core tensors at `m` distinct ordered marks. -/
def ordinaryCoreTensors (H : Matrix C C K) (M : C → ℕ → K) (m : ℕ) : Set ((Fin m → C) → K) :=
  {t | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E)
    (G : PlanarHom.MultiGraph (Fin m ⊕ V) E),
    Nonempty (OrderedBoundaryDrawing G) ∧ t = coreValue G H (fun _ _ => 1) M}

/-- Ordinary finite raw type of a sheet-form table is finiteness of the rays
of the core tensors, for any moments `M` to which the table's core moments are
proportional degree by degree with nonzero scalars. -/
theorem ordinaryFRT_iff_core (A : Matrix Q Q K) (H : Matrix C C K) (μ : K) (hμ : μ ≠ 0)
    (θ : Q → K) (hθ : ∀ x, IsOfFinOrder (θ x)) (a : Q → C) (ha : Function.Surjective a)
    (hA : ∀ x y, A x y = μ * θ x * θ y * H (a x) (a y)) (M : C → ℕ → K)
    (hM : ∀ d, ∃ κ : K, κ ≠ 0 ∧ ∀ c, fibreMoment a θ c d = κ * M c d) :
    OrdinaryFRT A ↔ ∀ m, (projectiveRay K '' ordinaryCoreTensors H M m).Finite := by
  choose κ hκ0 hκ using hM
  obtain ⟨N, hN, hθN⟩ := exists_common_gauge_order _ hθ
  have hval : ∀ {m : ℕ} {V E : Type} [Fintype V] [Fintype E]
      (G : PlanarHom.MultiGraph (Fin m ⊕ V) E),
      boundaryGraphValue G (fun _ => A) (fun _ => 1) =
        (μ ^ Fintype.card E * ∏ v, κ (vertexDegree G (.inr v))) •
          phaseLift a θ (fun i => ((⟨vertexDegree G (.inl i) % N, Nat.mod_lt _ hN⟩ : Fin N) : ℕ))
            (coreValue G H (fun _ _ => 1) M) := by
    intro m V E _ _ G
    have hcore : (fun a' => (1 : K) * coreValue G H (fun _ _ => 1) (fibreMoment a θ) a') =
        (∏ v, κ (vertexDegree G (.inr v))) • coreValue G H (fun _ _ => 1) M := by
      funext a'
      simp only [one_mul, Pi.smul_apply, smul_eq_mul]
      exact coreValue_of_proportional G H _ M _ _ (fun v c _ => hκ _ c) a'
    have e := physicalValue_eq_smul_phaseLift G hN hθN hA (fun _ _ => 1) (fun _ => 1)
    rw [hcore, map_smul, smul_smul] at e
    rw [← e]
    funext x
    simp [boundaryGraphValue, physicalValue]
  have hκne : ∀ {V E : Type} [Fintype V] [Fintype E] {m : ℕ}
      (G : PlanarHom.MultiGraph (Fin m ⊕ V) E), (∏ v, κ (vertexDegree G (.inr v))) ≠ 0 :=
    fun G => Finset.prod_ne_zero_iff.mpr fun v _ => hκ0 _
  rw [ordinaryFRT_iff_distinct]
  refine forall_congr' fun m => ?_
  refine projectiveRay_finite_iff_of_lifts
    (fun r : Fin m → Fin N => phaseLift a θ (fun i => (r i : ℕ)))
    (fun r => phaseLift_injective ha (fun p => (hθ p).isUnit.ne_zero) _) _ _ ?_ ?_
  · rintro f ⟨V, E, hV, hE, G, hG, W, hW, rfl⟩
    have hW' : W = fun _ => A := funext fun e => hW e
    subst hW'
    exact ⟨_, _, ⟨V, E, hV, hE, G, hG, rfl⟩, _,
      mul_ne_zero (pow_ne_zero _ hμ) (hκne G), hval G⟩
  · rintro t ⟨V, E, hV, hE, G, hG, rfl⟩
    exact ⟨_, _, ⟨V, E, hV, hE, G, hG, fun _ => A, fun _ => rfl, rfl⟩, _,
      mul_ne_zero (pow_ne_zero _ hμ) (hκne G), hval G⟩

/-- **Sheets with proportional core moments, ordinary mode** (Section 47).
Two tables in ordinary sheet form `μ θ_x θ_y H(a_x, a_y)` and
`μ' φ_x φ_y H(a'_x, a'_y)` with the same core `H`, onto labels,
root-of-unity gauges and core moments proportional degree by degree with
nonzero scalars, have ordinary finite raw type together. -/
theorem ordinaryFRT_iff_of_sheetForm {Q' : Type} [Fintype Q'] (H : Matrix C C K)
    (A : Matrix Q Q K) (μ : K) (hμ : μ ≠ 0) (θ : Q → K) (hθ : ∀ x, IsOfFinOrder (θ x))
    (a : Q → C) (ha : Function.Surjective a) (hA : ∀ x y, A x y = μ * θ x * θ y * H (a x) (a y))
    (A' : Matrix Q' Q' K) (μ' : K) (hμ' : μ' ≠ 0) (φ : Q' → K) (hφ : ∀ x, IsOfFinOrder (φ x))
    (a' : Q' → C) (ha' : Function.Surjective a')
    (hA' : ∀ x y, A' x y = μ' * φ x * φ y * H (a' x) (a' y))
    (hM : ∀ d, ∃ κ : K, κ ≠ 0 ∧ ∀ c, fibreMoment a' φ c d = κ * fibreMoment a θ c d) :
    OrdinaryFRT A ↔ OrdinaryFRT A' := by
  rw [ordinaryFRT_iff_core A H μ hμ θ hθ a ha hA (fibreMoment a θ)
      (fun d => ⟨1, one_ne_zero, fun c => (one_mul _).symm⟩),
    ordinaryFRT_iff_core A' H μ' hμ' φ hφ a' ha' hA' (fibreMoment a θ) hM]

end Ordinary

section Sheets

variable {l r l' r' : ℕ}

/-- The core moments of a sheet, read on relabelled core labels, are the
moments of the presentation at that word. -/
theorem fibreMoment_word {n : ℕ} {Ax C' C : Type} [Fintype Ax] [DecidableEq Ax] [Fintype C]
    (core : Fin n → C')
    (word : Fin n → Ax → Bool) (θ : Fin n → ℂ) (s : Ax → Bool) (e : C' ≃ C) (c : C) (d : ℕ) :
    fibreMoment (fun i : {x // word x = s} => e (core i.1)) (fun i => θ i.1) c d =
      labelMoment core word θ (e.symm c) s d := by
  unfold fibreMoment labelMoment
  rw [← Finset.sum_subtype (Finset.univ.filter fun x => word x = s) (by simp)
    (fun x => if e (core x) = c then θ x ^ d else 0), Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hw : word x = s <;> by_cases hc : core x = e.symm c <;>
    simp [hw, hc, ← Equiv.eq_symm_apply]

theorem sheetWordFactor_ne_zero {A : Fin l → Fin r → ℂ} (G : GridPresentation A)
    (s u : G.Axis → Bool) : wordFactor G.axis s u ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => by split_ifs; exacts [one_ne_zero, G.axis_ne_zero j]

/-- **Sheets of two presentations, sorted mode** (Section 47). Let two
presentations have the same core up to a relabelling `e` of core labels. If
at the chosen words their core moments are proportional degree by degree with
nonzero scalars on each shore, the two sheets have sorted finite raw type
together. -/
theorem _root_.SymPlGH.Structure.GridPresentation.sortedFRT_sheet_iff
    {D : Fin l → Fin r → ℂ} {D' : Fin l' → Fin r' → ℂ}
    (G : GridPresentation D) (G' : GridPresentation D') (e : G'.Core ≃ G.Core)
    (hcore : ∀ a b, G'.core a b = G.core (e a) (e b))
    (s u : G.Axis → Bool) (s' u' : G'.Axis → Bool)
    (hL : ∀ d, ∃ κ : ℂ, κ ≠ 0 ∧ ∀ a, labelMoment G'.leftCore G'.leftWord G'.leftPhase a s' d =
      κ * labelMoment G.leftCore G.leftWord G.leftPhase (e a) s d)
    (hR : ∀ d, ∃ κ : ℂ, κ ≠ 0 ∧ ∀ b, labelMoment G'.rightCore G'.rightWord G'.rightPhase b u' d =
      κ * labelMoment G.rightCore G.rightWord G.rightPhase (e b) u d) :
    SortedFRT (G.sheet s u) ↔ SortedFRT (G'.sheet s' u') := by
  refine sortedFRT_iff_of_sheetForm G.core (G.sheet s u) (G.scale * wordFactor G.axis s u)
    (mul_ne_zero G.scale_ne_zero (sheetWordFactor_ne_zero G s u))
    (fun i => G.leftPhase i.1) (fun j => G.rightPhase j.1)
    (fun i => G.leftPhase_torsion i.1) (fun j => G.rightPhase_torsion j.1)
    (fun i => (Equiv.refl _) (G.leftCore i.1)) (fun j => (Equiv.refl _) (G.rightCore j.1)) ?_ ?_ ?_
    (G'.sheet s' u') (G'.scale * wordFactor G'.axis s' u')
    (mul_ne_zero G'.scale_ne_zero (sheetWordFactor_ne_zero G' s' u'))
    (fun i => G'.leftPhase i.1) (fun j => G'.rightPhase j.1)
    (fun i => G'.leftPhase_torsion i.1) (fun j => G'.rightPhase_torsion j.1)
    (fun i => e (G'.leftCore i.1)) (fun j => e (G'.rightCore j.1)) ?_ ?_ ?_ ?_ ?_
  · intro c
    obtain ⟨x, hx, hw⟩ := G.left_onto c s
    exact ⟨⟨x, hw⟩, hx⟩
  · intro c
    obtain ⟨y, hy, hw⟩ := G.right_onto c u
    exact ⟨⟨y, hw⟩, hy⟩
  · intro i j
    simp only [GridPresentation.sheet, G.entry, i.2, j.2, Equiv.refl_apply]
    ring
  · intro c
    obtain ⟨x, hx, hw⟩ := G'.left_onto (e.symm c) s'
    exact ⟨⟨x, hw⟩, by simp [hx]⟩
  · intro c
    obtain ⟨y, hy, hw⟩ := G'.right_onto (e.symm c) u'
    exact ⟨⟨y, hw⟩, by simp [hy]⟩
  · intro i j
    simp only [GridPresentation.sheet, G'.entry, i.2, j.2, hcore]
    ring
  · intro d
    obtain ⟨κ, hκ, h⟩ := hL d
    refine ⟨κ, hκ, fun c => ?_⟩
    refine ((fibreMoment_word G'.leftCore G'.leftWord G'.leftPhase s' e c d).trans ?_).trans
      (congrArg (κ * ·) (fibreMoment_word G.leftCore G.leftWord G.leftPhase s
        (Equiv.refl _) c d)).symm
    rw [h]
    simp
  · intro d
    obtain ⟨κ, hκ, h⟩ := hR d
    refine ⟨κ, hκ, fun c => ?_⟩
    refine ((fibreMoment_word G'.rightCore G'.rightWord G'.rightPhase u' e c d).trans ?_).trans
      (congrArg (κ * ·) (fibreMoment_word G.rightCore G.rightWord G.rightPhase u
        (Equiv.refl _) c d)).symm
    rw [h]
    simp

/-- **Sheets of two ordinary presentations** (Section 47). Let two ordinary
presentations have the same core up to a relabelling `e` of core labels. If
at the chosen words their core moments are proportional degree by degree with
nonzero scalars, the two ordinary sheets have ordinary finite raw type
together. -/
theorem _root_.SymPlGH.Structure.GridPresentation.ordinaryFRT_ordinarySheet_iff
    {D : Fin l → Fin l → ℂ} {D' : Fin l' → Fin l' → ℂ}
    (G : GridPresentation D) (G' : GridPresentation D') (hG : G.IsOrdinary)
    (hG' : G'.IsOrdinary) (e : G'.Core ≃ G.Core)
    (hcore : ∀ a b, G'.core a b = G.core (e a) (e b))
    (s : G.Axis → Bool) (s' : G'.Axis → Bool)
    (hM : ∀ d, ∃ κ : ℂ, κ ≠ 0 ∧ ∀ a, labelMoment G'.leftCore G'.leftWord G'.leftPhase a s' d =
      κ * labelMoment G.leftCore G.leftWord G.leftPhase (e a) s d) :
    OrdinaryFRT (G.ordinarySheet s) ↔ OrdinaryFRT (G'.ordinarySheet s') := by
  obtain ⟨hc, hw, hp, -⟩ := hG
  obtain ⟨hc', hw', hp', -⟩ := hG'
  refine ordinaryFRT_iff_of_sheetForm G.core (G.ordinarySheet s) (G.scale * wordFactor G.axis s s)
    (mul_ne_zero G.scale_ne_zero (sheetWordFactor_ne_zero G s s))
    (fun i => G.leftPhase i.1) (fun i => G.leftPhase_torsion i.1)
    (fun i => (Equiv.refl _) (G.leftCore i.1)) ?_ ?_
    (G'.ordinarySheet s') (G'.scale * wordFactor G'.axis s' s')
    (mul_ne_zero G'.scale_ne_zero (sheetWordFactor_ne_zero G' s' s'))
    (fun i => G'.leftPhase i.1) (fun i => G'.leftPhase_torsion i.1)
    (fun i => e (G'.leftCore i.1)) ?_ ?_ ?_
  · intro c
    obtain ⟨x, hx, hw⟩ := G.left_onto c s
    exact ⟨⟨x, hw⟩, hx⟩
  · intro i j
    have h1 : G.rightWord j.1 = s := by rw [hw]; exact j.2
    simp only [GridPresentation.ordinarySheet, G.entry, i.2, h1, hc, hp, Equiv.refl_apply]
    ring
  · intro c
    obtain ⟨x, hx, hw⟩ := G'.left_onto (e.symm c) s'
    exact ⟨⟨x, hw⟩, by simp [hx]⟩
  · intro i j
    have h1 : G'.rightWord j.1 = s' := by rw [hw']; exact j.2
    simp only [GridPresentation.ordinarySheet, G'.entry, i.2, h1, hc', hp', hcore]
    ring
  · intro d
    obtain ⟨κ, hκ, h⟩ := hM d
    refine ⟨κ, hκ, fun c => ?_⟩
    refine ((fibreMoment_word G'.leftCore G'.leftWord G'.leftPhase s' e c d).trans ?_).trans
      (congrArg (κ * ·) (fibreMoment_word G.leftCore G.leftWord G.leftPhase s
        (Equiv.refl _) c d)).symm
    rw [h]
    simp

end Sheets

section FilterForm

variable {C₁ C₂ X Y X' Y' : Type} [Fintype C₁] [Fintype C₂] [DecidableEq C₁] [DecidableEq C₂]
  [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']

omit [Fintype C₁] in
theorem sum_filter_eq_fibreMoment {P : Type} [Fintype P] (a : P → C₁) (θ : P → ℂ) (c : C₁)
    (d : ℕ) : (∑ x ∈ Finset.univ.filter (a · = c), θ x ^ d) = fibreMoment a θ c d := by
  rw [Finset.sum_filter]
  unfold fibreMoment
  exact Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl

/-- Sorted mode of `sortedFRT_iff_of_sheetForm` over `ℂ`, with the core moments
written as sums over the fibres of the labels. -/
theorem sortedFRT_iff_of_sheetForm' (H : Matrix C₁ C₂ ℂ)
    (T : Matrix X Y ℂ) (T' : Matrix X' Y' ℂ) (a : X → C₁) (b : Y → C₂) (a' : X' → C₁)
    (b' : Y' → C₂) (ha : Function.Surjective a) (hb : Function.Surjective b)
    (ha' : Function.Surjective a') (hb' : Function.Surjective b')
    (μ μ' : ℂ) (hμ : μ ≠ 0) (hμ' : μ' ≠ 0) (θ : X → ℂ) (φ : Y → ℂ) (θ' : X' → ℂ) (φ' : Y' → ℂ)
    (hθ : ∀ x, IsOfFinOrder (θ x)) (hφ : ∀ y, IsOfFinOrder (φ y))
    (hθ' : ∀ x, IsOfFinOrder (θ' x)) (hφ' : ∀ y, IsOfFinOrder (φ' y))
    (hT : ∀ x y, T x y = μ * θ x * φ y * H (a x) (b y))
    (hT' : ∀ x y, T' x y = μ' * θ' x * φ' y * H (a' x) (b' y))
    (hL : ∀ d, ∃ κ : ℂ, κ ≠ 0 ∧ ∀ c₀, (∑ x ∈ Finset.univ.filter (a' · = c₀), θ' x ^ d) =
      κ * ∑ x ∈ Finset.univ.filter (a · = c₀), θ x ^ d)
    (hR : ∀ d, ∃ κ : ℂ, κ ≠ 0 ∧ ∀ c₀, (∑ y ∈ Finset.univ.filter (b' · = c₀), φ' y ^ d) =
      κ * ∑ y ∈ Finset.univ.filter (b · = c₀), φ y ^ d) :
    SortedFRT T ↔ SortedFRT T' :=
  sortedFRT_iff_of_sheetForm H T μ hμ θ φ hθ hφ a b ha hb hT T' μ' hμ' θ' φ' hθ' hφ' a' b' ha' hb'
    hT'
    (fun d => let ⟨κ, h0, h⟩ := hL d
      ⟨κ, h0, fun c => by simpa only [sum_filter_eq_fibreMoment] using h c⟩)
    (fun d => let ⟨κ, h0, h⟩ := hR d
      ⟨κ, h0, fun c => by simpa only [sum_filter_eq_fibreMoment] using h c⟩)

/-- Ordinary mode of `ordinaryFRT_iff_of_sheetForm` over `ℂ`, with the core
moments written as sums over the fibres of the labels. No symmetry of `H` is
needed. -/
theorem ordinaryFRT_iff_of_sheetForm' (H : Matrix C₁ C₁ ℂ)
    (T : Matrix X X ℂ) (T' : Matrix X' X' ℂ) (a : X → C₁) (a' : X' → C₁)
    (ha : Function.Surjective a) (ha' : Function.Surjective a')
    (μ μ' : ℂ) (hμ : μ ≠ 0) (hμ' : μ' ≠ 0) (θ : X → ℂ) (θ' : X' → ℂ)
    (hθ : ∀ x, IsOfFinOrder (θ x)) (hθ' : ∀ x, IsOfFinOrder (θ' x))
    (hT : ∀ x y, T x y = μ * θ x * θ y * H (a x) (a y))
    (hT' : ∀ x y, T' x y = μ' * θ' x * θ' y * H (a' x) (a' y))
    (hM : ∀ d, ∃ κ : ℂ, κ ≠ 0 ∧ ∀ c₀, (∑ x ∈ Finset.univ.filter (a' · = c₀), θ' x ^ d) =
      κ * ∑ x ∈ Finset.univ.filter (a · = c₀), θ x ^ d) :
    OrdinaryFRT T ↔ OrdinaryFRT T' :=
  ordinaryFRT_iff_of_sheetForm H T μ hμ θ hθ a ha hT T' μ' hμ' θ' hθ' a' ha' hT'
    (fun d => let ⟨κ, h0, h⟩ := hM d
      ⟨κ, h0, fun c => by simpa only [sum_filter_eq_fibreMoment] using h c⟩)

end FilterForm

end SymPlGH.Paper.Choices
