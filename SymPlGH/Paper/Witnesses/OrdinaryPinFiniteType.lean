module

public import SymPlGH.Paper.Witnesses.OrdinaryPinExtension
public import SymPlGH.FiniteType.Basic

/-!
# Finite type of the library with the class indicators

Pinned one-face evaluation of ordinary sheets with a nonzero odd moment, for the one-face theorem of Section 48:
the test is finite type of the library of `M` with the class indicators `1_{C_i}` as freely placed
fields. Its boundary tensors
are the values of plane graphs with ordered cofacial marks in which every unmarked vertex
carries the field one or the indicator of one class (`fieldedMarkedTensors`,
`ClassIndicatorFRT`).

The ordinary finite raw type of the twin extension follows (`ordinaryFRT_twinExtension`). At an
unmarked vertex the copy sum is `B^{|C|}` times the field `[p_c ∣ d for every c ≠ a x]`, which is
one, a class indicator or zero, by the divisibility pattern of the degree. At a marked vertex
the copy contributes its phase to its degree, which depends on the degree only modulo `B`. So
every boundary tensor of the extension is zero or a nonzero multiple of one of finitely many
fixed linear images of a tensor of the library with the class indicators.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Witnesses

open SymPlGH.FiniteType SymPlGH
open scoped BigOperators

/-! ### End counts on drawn multigraphs -/

section Ends

variable {W E K : Type} [Fintype W] [Fintype E] [CommMonoid K]

/-- The number of edge ends at a vertex; a loop counts twice. -/
noncomputable def endCount (G : PlanarHom.MultiGraph W E) (w : W) : ℕ := by
  classical
  exact (Finset.univ.filter fun e => G.src e = w).card +
    (Finset.univ.filter fun e => G.dst e = w).card

/-- The endpoint factors of all edges, regrouped by vertex. -/
theorem prod_pow_endCount (G : PlanarHom.MultiGraph W E) (f : W → K) :
    ∏ w, f w ^ endCount G w = ∏ e, f (G.src e) * f (G.dst e) := by
  classical
  simp only [endCount, pow_add, Finset.prod_mul_distrib]
  congr 1
  · simpa only [Finset.prod_const] using
      (Finset.prod_fiberwise' (Finset.univ : Finset E) G.src f)
  · simpa only [Finset.prod_const] using
      (Finset.prod_fiberwise' (Finset.univ : Finset E) G.dst f)

end Ends

/-! ### The library with fields -/

section Fielded

open scoped Classical

variable {Q C K : Type} [Fintype Q] [Fintype C] [DecidableEq C] [Field K]

/-- The boundary value of a drawn graph whose unmarked vertices carry fields `ω v` on the
colours: the marks take the colours `x`, every unmarked vertex is summed with its field. -/
def fieldedBoundaryValue {m : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : PlanarHom.MultiGraph (Fin m ⊕ V) E) (A : Matrix Q Q K) (ω : V → Q → K)
    (x : Fin m → Q) : K :=
  ∑ f : V → Q, (∏ v, ω v (f v)) *
    ∏ e, A (Sum.elim x f (G.src e)) (Sum.elim x f (G.dst e))

/-- The fields one and the indicators `1_{C_i}` of the classes `C_i = a⁻¹(i)`. -/
def classIndicatorFields (a : Q → C) : Set (Q → K) :=
  insert (fun _ => 1) (Set.range fun i x => if a x = i then 1 else 0)

/-- The boundary tensors at `m` distinct ordered cofacial marks of the library of `A` with the
fields `F` placed freely at the unmarked vertices. -/
def fieldedMarkedTensors (A : Matrix Q Q K) (F : Set (Q → K)) (m : ℕ) :
    Set ((Fin m → Q) → K) :=
  {f | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : PlanarHom.MultiGraph (Fin m ⊕ V) E),
    Nonempty (OrderedBoundaryDrawing G) ∧ ∃ ω : V → Q → K, (∀ v, ω v ∈ F) ∧
      f = fieldedBoundaryValue G A ω}

/-- **Finite raw type of the library with freely placed fields** `F`: at every boundary,
distinct or with repeated slots, finitely many rays including zero. -/
def FieldedFRT (A : Matrix Q Q K) (F : Set (Q → K)) : Prop :=
  ∀ (n m : ℕ) (occ : Fin n → Fin m), Function.Surjective occ →
    (projectiveRay K '' (equalityPullback occ '' fieldedMarkedTensors A F m)).Finite

/-- **Finite type of the library with the class indicators** (Section 48): finite raw
type of the library of `A` with the field one and the indicators of the classes of `a` placed
freely at unmarked vertices. -/
def ClassIndicatorFRT (A : Matrix Q Q K) (a : Q → C) : Prop :=
  FieldedFRT A (classIndicatorFields a)

theorem fieldedFRT_distinct {A : Matrix Q Q K} {F : Set (Q → K)} (h : FieldedFRT A F) (m : ℕ) :
    (projectiveRay K '' fieldedMarkedTensors A F m).Finite := by
  have := h m m id Function.surjective_id
  rwa [show (equalityPullback (K := K) (D := Q) (id : Fin m → Fin m) :
      ((Fin m → Q) → K) → _) = id from funext equalityPullback_id, Set.image_id] at this

/-- Repeated slots add nothing to the finite type of a library with fields. -/
theorem fieldedFRT_iff_distinct (A : Matrix Q Q K) (F : Set (Q → K)) :
    FieldedFRT A F ↔ ∀ m, (projectiveRay K '' fieldedMarkedTensors A F m).Finite :=
  ⟨fieldedFRT_distinct, fun h _ m _ _ => finite_projectiveRay_image K _ _ (h m)⟩

theorem fieldedBoundaryValue_map {K' : Type} [Field K'] (φ : K →+* K') {m : ℕ} {V E : Type}
    [Fintype V] [Fintype E] (G : PlanarHom.MultiGraph (Fin m ⊕ V) E) (A : Matrix Q Q K)
    (ω : V → Q → K) (x : Fin m → Q) :
    φ (fieldedBoundaryValue G A ω x) =
      fieldedBoundaryValue G (A.map φ) (fun v y => φ (ω v y)) x := by
  simp [fieldedBoundaryValue, map_sum, map_prod, map_mul]

theorem map_mem_classIndicatorFields {K' : Type} [Field K'] (φ : K →+* K') (a : Q → C)
    {u : Q → K} (hu : u ∈ classIndicatorFields a) :
    (fun y => φ (u y)) ∈ classIndicatorFields (K := K') a := by
  rcases hu with rfl | ⟨i, rfl⟩
  · exact (Set.mem_insert_iff.mpr ∘ Or.inl) (funext fun _ => map_one φ)
  · refine Set.mem_insert_of_mem _ ⟨i, funext fun y => ?_⟩
    beta_reduce
    split_ifs <;> simp

theorem exists_map_classIndicatorFields {K' : Type} [Field K'] (φ : K →+* K') (a : Q → C)
    {u' : Q → K'} (hu : u' ∈ classIndicatorFields (K := K') a) :
    ∃ u ∈ classIndicatorFields (K := K) a, (fun y => φ (u y)) = u' := by
  rcases hu with rfl | ⟨i, rfl⟩
  · exact ⟨_, Set.mem_insert _ _, funext fun _ => map_one φ⟩
  · refine ⟨_, Set.mem_insert_of_mem _ ⟨i, rfl⟩, funext fun y => ?_⟩
    beta_reduce
    split_ifs <;> simp

/-- **Finite type with the class indicators does not depend on the field** of the entries. -/
theorem classIndicatorFRT_map_iff {K' : Type} [Field K'] (φ : K →+* K') (A : Matrix Q Q K)
    (a : Q → C) : ClassIndicatorFRT (A.map φ) a ↔ ClassIndicatorFRT A a := by
  unfold ClassIndicatorFRT
  rw [fieldedFRT_iff_distinct, fieldedFRT_iff_distinct]
  refine forall_congr' fun m => ?_
  have hset : fieldedMarkedTensors (A.map φ) (classIndicatorFields (K := K') a) m =
      (fun f x => φ (f x)) '' fieldedMarkedTensors A (classIndicatorFields (K := K) a) m := by
    ext f
    constructor
    · rintro ⟨V, E, hV, hE, G, hG, ω', hω', rfl⟩
      choose ω hω hωφ using fun v => exists_map_classIndicatorFields φ a (hω' v)
      refine ⟨_, ⟨V, E, hV, hE, G, hG, ω, hω, rfl⟩, funext fun x => ?_⟩
      beta_reduce
      rw [fieldedBoundaryValue_map, show (fun v y => φ (ω v y)) = ω' from funext hωφ]
    · rintro ⟨g, ⟨V, E, hV, hE, G, hG, ω, hω, rfl⟩, rfl⟩
      exact ⟨V, E, hV, hE, G, hG, _, fun v => map_mem_classIndicatorFields φ a (hω v),
        funext fun x => fieldedBoundaryValue_map φ G A ω x⟩
  rw [hset]
  exact finite_projectiveRay_map_iff φ _

/-- The field of the divisibility pattern of a degree: one at the colours `x` with `p_c ∣ d`
for every class `c ≠ a x`. -/
def patternField (a : Q → C) (p : C → ℕ) (d : ℕ) (x : Q) : K :=
  if ∀ c, c ≠ a x → p c ∣ d then 1 else 0

/-- **A divisibility pattern is one, a class indicator or zero.** -/
theorem patternField_mem (a : Q → C) (p : C → ℕ) (d : ℕ) :
    patternField (K := K) a p d ∈ classIndicatorFields a ∨ patternField (K := K) a p d = 0 := by
  classical
  by_cases hall : ∀ c, p c ∣ d
  · left
    refine (Set.mem_insert_iff.mpr ∘ Or.inl) ?_
    funext x
    simp only [patternField]
    exact ite_eq_left fun c _ => hall c
  · push Not at hall
    obtain ⟨c₀, hc₀⟩ := hall
    by_cases huniq : ∀ c, c ≠ c₀ → p c ∣ d
    · left
      refine Set.mem_insert_of_mem _ ⟨c₀, ?_⟩
      funext x
      simp only [patternField]
      by_cases hx : a x = c₀
      · rw [ite_eq_left hx, ite_eq_left]
        intro c hc
        exact huniq c (hx ▸ hc)
      · rw [ite_eq_right hx, ite_eq_right]
        intro h
        exact hc₀ (h c₀ (Ne.symm hx))
    · right
      push Not at huniq
      obtain ⟨c₁, hc₁, hd₁⟩ := huniq
      funext x
      simp only [patternField, Pi.zero_apply]
      rw [ite_eq_right]
      intro h
      by_cases hx : a x = c₀
      · exact hd₁ (h c₁ (hx ▸ hc₁))
      · exact hc₀ (h c₀ (Ne.symm hx))

end Fielded

/-! ### The twin extension -/

section Extension

open scoped Classical

variable {Q C Z K : Type} [Fintype Q] [Fintype C] [DecidableEq C] [Fintype Z] [Field K]

/-- **The boundary value of a twin extension**: the phases of the marked copies to their
degrees, times the boundary value of `A` with the copy sums as fields. -/
theorem fieldedBoundaryValue_twinExtension {m : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : PlanarHom.MultiGraph (Fin m ⊕ V) E) (A : Matrix Q Q K) (g : Q → Z → K)
    (x : Fin m → Q × Z) :
    fieldedBoundaryValue G (twinExtension A g) (fun _ _ => 1) x =
      (∏ j, g (x j).1 (x j).2 ^ endCount G (.inl j)) *
        fieldedBoundaryValue G A (fun v y => ∑ α, g y α ^ endCount G (.inr v))
          (fun j => (x j).1) := by
  unfold fieldedBoundaryValue
  rw [← (arrowProdSplit V Q Z).symm.sum_comp, Fintype.sum_prod_type,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hterm : ∀ τ : V → Z,
      (∏ _v : V, (1 : K)) *
        ∏ e, twinExtension A g
          (Sum.elim x ((arrowProdSplit V Q Z).symm (σ, τ)) (G.src e))
          (Sum.elim x ((arrowProdSplit V Q Z).symm (σ, τ)) (G.dst e)) =
      (∏ j, g (x j).1 (x j).2 ^ endCount G (.inl j)) *
        ((∏ e, A (Sum.elim (fun j => (x j).1) σ (G.src e))
          (Sum.elim (fun j => (x j).1) σ (G.dst e))) *
          ∏ v, g (σ v) (τ v) ^ endCount G (.inr v)) := by
    intro τ
    set F := Sum.elim x ((arrowProdSplit V Q Z).symm (σ, τ))
    have hF : ∀ w, (F w).1 = Sum.elim (fun j => (x j).1) σ w := by
      intro w; cases w <;> rfl
    have hphase := prod_pow_endCount G (fun w => g (F w).1 (F w).2)
    rw [Fintype.prod_sum_type] at hphase
    have hinr : ∀ v, F (.inr v) = (σ v, τ v) := fun v => rfl
    have hinl : ∀ j, F (.inl j) = x j := fun j => rfl
    simp only [hinr, hinl] at hphase
    have hA : ∀ e, twinExtension A g (F (G.src e)) (F (G.dst e)) =
        A (Sum.elim (fun j => (x j).1) σ (G.src e)) (Sum.elim (fun j => (x j).1) σ (G.dst e)) *
          (g (F (G.src e)).1 (F (G.src e)).2 * g (F (G.dst e)).1 (F (G.dst e)).2) := by
      intro e
      simp only [twinExtension, hF]
      ring
    simp only [Finset.prod_const_one, one_mul]
    rw [Finset.prod_congr rfl (fun e _ => hA e), Finset.prod_mul_distrib, ← hphase]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  congr 1
  rw [← Finset.mul_sum, ← Fintype.prod_sum (fun v α => g (σ v) α ^ endCount G (.inr v)),
    mul_comm]

/-- The boundary phases of the copies at the marks, at degrees `r`. -/
def markPhase {m : ℕ} (g : Q → Z → K) (r : Fin m → ℕ) (x : Fin m → Q × Z) : K :=
  ∏ j, g (x j).1 (x j).2 ^ r j

/-- Composition with the original colours, times the boundary phases. -/
def markLift {m : ℕ} (g : Q → Z → K) (r : Fin m → ℕ) :
    ((Fin m → Q) → K) →ₗ[K] ((Fin m → Q × Z) → K) where
  toFun T x := markPhase g r x * T (fun j => (x j).1)
  map_add' T T' := by funext x; simp [mul_add]
  map_smul' c T := by funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The fields scaled by a constant multiply the boundary value by its power. -/
theorem fieldedBoundaryValue_smul_fields {m : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : PlanarHom.MultiGraph (Fin m ⊕ V) E) (A : Matrix Q Q K) (s : K) (ω : V → Q → K)
    (x : Fin m → Q) :
    fieldedBoundaryValue G A (fun v y => s * ω v y) x =
      s ^ Fintype.card V * fieldedBoundaryValue G A ω x := by
  unfold fieldedBoundaryValue
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  ring

/-- A zero field at one vertex makes the boundary value zero. -/
theorem fieldedBoundaryValue_zero_field {m : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : PlanarHom.MultiGraph (Fin m ⊕ V) E) (A : Matrix Q Q K) (ω : V → Q → K) (v : V)
    (hv : ω v = 0) : fieldedBoundaryValue G A ω = 0 := by
  funext x
  unfold fieldedBoundaryValue
  refine Finset.sum_eq_zero fun f _ => ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ v) (by rw [hv]; rfl), zero_mul]

/-- **Finite type of the twin extension from the library with the class indicators** (Section 48).
Let `ζ_c` be primitive roots of orders `p_c ∣ B` with `B ≠ 0` in `K`. If the
library of `A` with the class indicators of `a` has finite raw type, so has the twin extension
of `A` by the copy phases `∏_{c ≠ a x} ζ_c^{α_c}`. -/
theorem ordinaryFRT_twinExtension {B : ℕ} (A : Matrix Q Q K) (a : Q → C) (ζ : C → K)
    (p : C → ℕ) (hprim : ∀ c, IsPrimitiveRoot (ζ c) (p c)) (hB : ∀ c, p c ∣ B)
    (hB0 : (B : K) ≠ 0) (h : ClassIndicatorFRT A a) :
    OrdinaryFRT (twinExtension A (copyPhase (B := B) a ζ)) := by
  classical
  set g := copyPhase (B := B) a ζ
  have hζB : ∀ c, ζ c ^ B = 1 := fun c => (hprim c).pow_eq_one_iff_dvd B |>.mpr (hB c)
  have hgB : ∀ y α, g y α ^ B = 1 := by
    intro y α
    simp only [g, copyPhase, ← Finset.prod_pow]
    refine Finset.prod_eq_one fun c _ => ?_
    split_ifs
    · exact one_pow B
    · rw [← pow_mul, mul_comm, pow_mul, hζB, one_pow]
  rw [ordinaryFRT_iff_distinct]
  intro m
  let S := fieldedMarkedTensors A (classIndicatorFields (K := K) a) m
  have hS := fieldedFRT_distinct h m
  let big : Set (Submodule K ((Fin m → Q × (C → Fin B)) → K)) :=
    insert ⊥ (⋃ r : Fin m → Fin B, projectiveRay K '' (markLift g (fun j => (r j : ℕ)) '' S))
  have hbig : big.Finite :=
    (Set.finite_iUnion fun r => finite_projectiveRay_image K _ S hS).insert ⊥
  refine hbig.subset ?_
  rintro _ ⟨f, ⟨V, E, hV, hE, G, hG, W, hW, rfl⟩, rfl⟩
  have hW' : W = fun _ => twinExtension A g := funext fun e => hW e
  subst hW'
  -- the boundary tensor of the extension
  have hval : boundaryGraphValue G (fun _ => twinExtension A g) (fun _ => 1) =
      fieldedBoundaryValue G (twinExtension A g) (fun _ _ => 1) := by
    funext x
    simp [boundaryGraphValue, fieldedBoundaryValue]
  rw [hval]
  -- the copy sums are scaled pattern fields
  have hcopy : ∀ v y, (∑ α, g y α ^ endCount G (.inr v)) =
      (B : K) ^ Fintype.card C * patternField a p (endCount G (.inr v)) y := by
    intro v y
    rw [show g = copyPhase (B := B) a ζ from rfl, copySum_eq_of_primitive a ζ p hprim hB y]
    simp only [patternField]
    split_ifs <;> simp
  have hext : fieldedBoundaryValue G (twinExtension A g) (fun _ _ => 1) =
      ((B : K) ^ Fintype.card C) ^ Fintype.card V •
        markLift g (fun j => ((⟨endCount G (.inl j) % B, Nat.mod_lt _
          (Nat.pos_of_ne_zero fun h0 => hB0 (by rw [h0, Nat.cast_zero]))⟩ : Fin B) : ℕ))
          (fieldedBoundaryValue G A fun v => patternField a p (endCount G (.inr v))) := by
    funext x
    rw [fieldedBoundaryValue_twinExtension]
    simp_rw [hcopy]
    rw [fieldedBoundaryValue_smul_fields]
    simp only [Pi.smul_apply, smul_eq_mul, markLift, LinearMap.coe_mk, AddHom.coe_mk, markPhase]
    have hph : ∀ j, g (x j).1 (x j).2 ^ endCount G (.inl j) =
        g (x j).1 (x j).2 ^ (endCount G (.inl j) % B) :=
      fun j => pow_eq_pow_of_mod (hgB _ _) (Nat.mod_mod _ _).symm
    simp_rw [hph]
    ring
  rw [hext]
  by_cases hzero : ∃ v, patternField (K := K) a p (endCount G (.inr v)) = 0
  · obtain ⟨v, hv⟩ := hzero
    rw [fieldedBoundaryValue_zero_field G A _ v hv, map_zero, smul_zero, projectiveRay_zero]
    exact Set.mem_insert _ _
  · push Not at hzero
    refine Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨fun j => ⟨endCount G (.inl j) % B,
      Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => hB0 (by rw [h0, Nat.cast_zero]))⟩, ?_⟩)
    rw [projectiveRay_smul_nonzero K _ (pow_ne_zero _ (pow_ne_zero _ hB0))]
    refine ⟨_, ⟨_, ⟨V, E, hV, hE, G, hG, _, fun v => ?_, rfl⟩, rfl⟩, rfl⟩
    exact (patternField_mem a p _).resolve_right (hzero v)

end Extension

end SymPlGH.Paper.Witnesses
