module

public import SymPlGH.Paper.PrintedForms.TwinClassFiniteType
public import SymPlGH.Paper.NormalForm.TypesSheet
public import SymPlGH.Paper.Statement.Lettered

/-!
# Section 6: finite type on twin classes, order one, twins

For a twinned Hadamard matrix of either kind, with a period `ℓ`:

* *Finite type on twin classes*, as an equivalence: the matrix (the block) has
  finite type if and only if, for each number of distinct terminals, each choice
  of their sides and each choice of their degrees modulo `ℓ`, the values on twin
  classes of the plane gadgets with such terminals lie on finitely many lines.
* Lemma 6.4 (order one): if `m = 1`, then in either kind the matrix has finite
  type and its problem is in FP, and the value of every graph (bipartite with its
  sides named in the bipartite kind) is `(c H(1,1))^{|E|}` times the moments of
  the vertices at their degrees, on the side of each vertex.
* Lemma 6.5(ii): in either kind, and for a gadget with any number of terminals,
  replacing the colours of the terminals by twins of them multiplies the value by
  a root of unity.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement
open scoped BigOperators

/-! ### Lines under an injective linear map, up to nonzero factors -/

/-- If `Φ` is injective and a nonzero multiple of the image of every element of `Z`
lies in a set `S` on finitely many lines, then `Z` lies on finitely many lines. -/
theorem lines_finite_of_injective_smul {K X Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (Φ : X →ₗ[K] Y) (hΦ : Function.Injective Φ) (Z : Set X)
    (S : Set Y) (hS : ((fun y => Submodule.span K {y}) '' S).Finite)
    (hZ : ∀ z ∈ Z, ∃ c : K, c ≠ 0 ∧ c • Φ z ∈ S) :
    ((fun z => Submodule.span K {z}) '' Z).Finite := by
  refine lines_finite_of_injective Φ hΦ Z {y | ∃ c : K, c ≠ 0 ∧ c • y ∈ S} (hS.subset ?_)
    fun z hz => hZ z hz
  rintro _ ⟨y, ⟨c, hc, hy⟩, rfl⟩
  exact ⟨c • y, hy, Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc) y⟩

open scoped Classical in
/-- Reading distinct terminals, one slot each, leaves a value unchanged. -/
theorem identifyTerminals_id {K : Type} [CommRing K] {D : Type} [Fintype D] {n : ℕ}
    (T : (Fin n → D) → K) : identifyTerminals (id : Fin n → Fin n) T = T := by
  funext x
  unfold identifyTerminals
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra h
      push Not at h
      exact hy (funext fun i => (h i).symm)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ x) h

/-! ### Roots of unity -/

theorem isRootOfUnity_one : IsRootOfUnity (1 : Qbar) := ⟨1, one_pos, one_pow 1⟩

theorem IsRootOfUnity.pow {z : Qbar} (hz : IsRootOfUnity z) (k : ℕ) : IsRootOfUnity (z ^ k) := by
  obtain ⟨n, hn, h⟩ := hz
  exact ⟨n, hn, by rw [← pow_mul, mul_comm, pow_mul, h, one_pow]⟩

theorem isRootOfUnity_prod {ι : Type} (s : Finset ι) (f : ι → Qbar)
    (hf : ∀ i ∈ s, IsRootOfUnity (f i)) : IsRootOfUnity (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRootOfUnity_one
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).mul
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem prod_div_pow_mul_prod_pow {n : ℕ} (a b : Fin n → Qbar) (hb : ∀ i, b i ≠ 0)
    (d : Fin n → ℕ) : (∏ i, (a i / b i) ^ d i) * ∏ i, b i ^ d i = ∏ i, a i ^ d i := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (hb i))]

/-! ### The nonbipartite kind -/

namespace TwinnedHadamard

variable {q : ℕ} {M : Fin q → Fin q → Qbar}

/-- The phases of the terminals at fixed degrees form an injective linear map. -/
theorem phaseLin_injective (T : TwinnedHadamard M) {n : ℕ} (d : Fin n → ℕ) :
    Function.Injective (T.phaseLin d) := by
  intro z z' h
  funext α
  choose rep hrep using T.twinClass_surjective
  have hx : T.twinClass ∘ (fun i => rep (α i)) = α := funext fun i => hrep (α i)
  have e := congrFun h fun i => rep (α i)
  simp only [phaseLin, LinearMap.coe_mk, AddHom.coe_mk, hx] at e
  exact mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ =>
    pow_ne_zero _ (T.phase_ne_zero _)) e

/-- **Finite type on twin classes** (nonbipartite kind), as an equivalence. The
matrix has finite type if and only if, for every number of distinct terminals and
every choice of their degrees modulo a period `ℓ`, the values on twin classes of
the plane gadgets with such terminals lie on finitely many lines. -/
theorem finiteType_iff_classValuesMod (T : TwinnedHadamard M) {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) :
    FiniteType (Matrix.of M) ↔ ∀ (n : ℕ) (d : Fin n → ℕ),
      ((fun z => Submodule.span Qbar {z}) '' T.classValuesMod ℓ n d).Finite := by
  refine ⟨fun hft n d => ?_, T.finiteType_of_classValuesMod hℓ⟩
  refine lines_finite_of_injective_smul (T.phaseLin d) (T.phaseLin_injective d) _ _
    (hft n n id Function.surjective_id) ?_
  rintro _ ⟨V, E, _, _, G, hG, hdeg, rfl⟩
  refine ⟨T.scale ^ Fintype.card E, pow_ne_zero _ T.scale_ne_zero, gadgetValue (Matrix.of M) G,
    ⟨V, E, inferInstance, inferInstance, G, hG, rfl⟩, ?_⟩
  rw [identifyTerminals_id]
  funext x
  rw [T.gadgetValue_eq_classValue]
  simp only [phaseLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
  have hp : ∀ j, T.phase (x j) ^ vertexDegree G (.inl j) = T.phase (x j) ^ d j := fun j => by
    rw [hℓ.phase_pow_mod, show vertexDegree G (.inl j) % ℓ = d j % ℓ from hdeg j,
      ← hℓ.phase_pow_mod]
  simp only [hp]
  ring

/-- **Twins multiply the value by a root of unity** (nonbipartite kind): for a
gadget with any number of terminals, replacing the colours of the terminals by
twins of them multiplies the value by a root of unity. -/
theorem gadgetValue_twins (T : TwinnedHadamard M) {n : ℕ} {V E : Type} [Fintype V]
    [Fintype E] (G : MultiGraph (Fin n ⊕ V) E) (x x' : Fin n → Fin q)
    (hx : ∀ i, T.twinClass (x' i) = T.twinClass (x i)) :
    ∃ ζ : Qbar, IsRootOfUnity ζ ∧
      gadgetValue (Matrix.of M) G x' = ζ * gadgetValue (Matrix.of M) G x := by
  refine ⟨∏ i, (T.phase (x' i) / T.phase (x i)) ^ vertexDegree G (.inl i),
    isRootOfUnity_prod _ _ fun i _ => ((T.phase_root _).div (T.phase_root _)).pow _, ?_⟩
  have hcl : T.twinClass ∘ x' = T.twinClass ∘ x := funext hx
  rw [T.gadgetValue_eq_classValue, T.gadgetValue_eq_classValue, hcl,
    ← prod_div_pow_mul_prod_pow (fun i => T.phase (x' i)) (fun i => T.phase (x i))
      (fun i => T.phase_ne_zero _)]
  ring

end TwinnedHadamard

/-! ### The bipartite kind -/

namespace TwinnedHadamardBlock

variable {l r : ℕ} {B : Fin l → Fin r → Qbar}

open scoped Classical in
/-- The sides and the phases of the terminals at fixed degrees form an injective
linear map. -/
theorem phaseLin_injective (T : TwinnedHadamardBlock B) {n : ℕ} (word : Fin n → Fin 2)
    (d : Fin n → ℕ) : Function.Injective (T.phaseLin word d) := by
  intro z z' h
  funext α
  have hx : T.colourClass ∘ (fun i => T.sideRep (word i) (α i)) = α :=
    funext fun i => T.colourClass_sideRep _ _
  have hs : ∀ i, SymPlGH.FiniteType.shoreOf (T.sideRep (word i) (α i)) = word i :=
    fun i => T.shoreOf_sideRep _ _
  have e := congrFun h fun i => T.sideRep (word i) (α i)
  simp only [phaseLin, LinearMap.coe_mk, AddHom.coe_mk, hx, hs, implies_true, ↓reduceIte,
    one_mul] at e
  exact mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ =>
    pow_ne_zero _ (T.colourPhase_ne_zero _)) e

/-- **Finite type on twin classes** (bipartite kind), as an equivalence. The block
has finite type if and only if, for every number of distinct terminals, every
choice of their sides and every choice of their degrees modulo a period `ℓ`, the
values on twin classes of the plane gadgets with sides with such terminals lie on
finitely many lines. -/
theorem finiteTypeBlock_iff_classValuesMod (T : TwinnedHadamardBlock B) {ℓ : ℕ}
    (hℓ : T.IsPeriod ℓ) :
    FiniteTypeBlock (Matrix.of B) ↔ ∀ (n : ℕ) (word : Fin n → Fin 2) (d : Fin n → ℕ),
      ((fun z => Submodule.span Qbar {z}) '' T.classValuesMod ℓ n word d).Finite := by
  classical
  refine ⟨fun hft n word d => ?_, T.finiteTypeBlock_of_classValuesMod hℓ⟩
  refine lines_finite_of_injective_smul (T.phaseLin word d) (T.phaseLin_injective word d) _ _
    (hft n n id Function.surjective_id word) ?_
  rintro _ ⟨V, E, _, _, G, sort, hG, hdeg, rfl⟩
  refine ⟨T.scale ^ Fintype.card E, pow_ne_zero _ T.scale_ne_zero,
    blockGadgetValue (Matrix.of B) G (Sum.elim word sort),
    ⟨V, E, inferInstance, inferInstance, G, hG, sort, rfl⟩, ?_⟩
  rw [identifyTerminals_id]
  funext x
  simp only [phaseLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
  by_cases hx : ∀ j, SymPlGH.FiniteType.shoreOf (x j) = word j
  · rw [T.blockGadgetValue_eq_sidedClassValue G _ x hx, ite_eq_left_of_eq_true _ _ (eq_true hx)]
    have hp : ∀ j, T.colourPhase (x j) ^ vertexDegree G (.inl j) = T.colourPhase (x j) ^ d j :=
      fun j => by
        rw [pow_eq_pow_mod (T.colourPhase_pow hℓ (x j)),
          show vertexDegree G (.inl j) % ℓ = d j % ℓ from hdeg j,
          ← pow_eq_pow_mod (T.colourPhase_pow hℓ (x j))]
    simp only [hp]
    ring
  · rw [blockGadgetValue_eq_zero_of_not_fits G _ x hx, ite_eq_right_of_eq_false _ _ (eq_false hx)]
    ring

/-- **Twins multiply the value by a root of unity** (bipartite kind): for a gadget
with sides and any number of terminals, replacing the colours of the terminals by
twins of them (colours of the same side and the same index) multiplies the value
by a root of unity. -/
theorem blockGadgetValue_twins (T : TwinnedHadamardBlock B) {n : ℕ} {V E : Type} [Fintype V]
    [Fintype E] (G : MultiGraph (Fin n ⊕ V) E) (sort : Fin n ⊕ V → Fin 2)
    (x x' : Fin n → Fin l ⊕ Fin r)
    (hx : ∀ i, SymPlGH.FiniteType.shoreOf (x' i) = SymPlGH.FiniteType.shoreOf (x i) ∧
      T.colourClass (x' i) = T.colourClass (x i)) :
    ∃ ζ : Qbar, IsRootOfUnity ζ ∧
      blockGadgetValue (Matrix.of B) G sort x' = ζ * blockGadgetValue (Matrix.of B) G sort x := by
  have hroot : ∀ u : Fin l ⊕ Fin r, IsRootOfUnity (T.colourPhase u) := by
    rintro (y | y)
    · exact T.rowPhase_root y
    · exact T.colPhase_root y
  by_cases hfit : ∀ i, SymPlGH.FiniteType.shoreOf (x i) = sort (.inl i)
  · have hfit' : ∀ i, SymPlGH.FiniteType.shoreOf (x' i) = sort (.inl i) :=
      fun i => (hx i).1.trans (hfit i)
    refine ⟨∏ i, (T.colourPhase (x' i) / T.colourPhase (x i)) ^ vertexDegree G (.inl i),
      isRootOfUnity_prod _ _ fun i _ => ((hroot _).div (hroot _)).pow _, ?_⟩
    have hcl : T.colourClass ∘ x' = T.colourClass ∘ x := funext fun i => (hx i).2
    rw [T.blockGadgetValue_eq_sidedClassValue G sort x hfit,
      T.blockGadgetValue_eq_sidedClassValue G sort x' hfit', hcl,
      ← prod_div_pow_mul_prod_pow (fun i => T.colourPhase (x' i)) (fun i => T.colourPhase (x i))
        (fun i => T.colourPhase_ne_zero _)]
    ring
  · have hfit' : ¬ ∀ i, SymPlGH.FiniteType.shoreOf (x' i) = sort (.inl i) :=
      fun h => hfit fun i => (hx i).1.symm.trans (h i)
    refine ⟨1, isRootOfUnity_one, ?_⟩
    rw [blockGadgetValue_eq_zero_of_not_fits G sort x hfit,
      blockGadgetValue_eq_zero_of_not_fits G sort x' hfit', mul_zero]

/-- The colourings with sides of a graph are those of the gadget without terminals. -/
def closedColourings {W : Type} (side : W → Fin 2) :
    {f : W → Fin l ⊕ Fin r // ∀ v, shore (f v) = side v} ≃
      {f : Fin 0 ⊕ W → Fin l ⊕ Fin r // ∀ v, shore (f v) = Sum.elim Fin.elim0 side v} where
  toFun f := ⟨Sum.elim Fin.elim0 f.1, by
    rintro (i | w)
    · exact i.elim0
    · exact f.2 w⟩
  invFun f := ⟨fun w => f.1 (.inr w), fun w => f.2 (.inr w)⟩
  left_inv f := rfl
  right_inv f := Subtype.ext (funext fun u => by
    rcases u with i | w
    · exact i.elim0
    · rfl)

open scoped Classical in
/-- **Order one, bipartite kind: the value.** If the Hadamard factor has order one,
with its unique index `a`, then for every graph `G` bipartite with its sides named
(`side`, every edge joining the two sides) the value with sides is
`(c H(a, a))^{|E|}` times the moment of each vertex, on its side, at its degree. -/
theorem sidedValue_of_order_eq_one (T : TwinnedHadamardBlock B) (h : T.order = 1)
    (a : Fin T.order) {W E : Type} [Fintype W] [Fintype E] (G : MultiGraph W E)
    (side : W → Fin 2) (hside : ∀ e, side (G.src e) ≠ side (G.dst e)) :
    ∑ f : {f : W → Fin l ⊕ Fin r // ∀ v, shore (f v) = side v},
        ∏ e, blockTable (Matrix.of B) (f.1 (G.src e)) (f.1 (G.dst e)) =
      (T.scale * T.core a a) ^ Fintype.card E * ∏ v, T.sideMoment (side v) a (vertexDegree G v) := by
  have hs : ∀ b : Fin T.order, b = a := fun b => Fin.ext (by have := b.2; have := a.2; omega)
  have hval := T.blockGadgetValue_eq_sidedClassValue (TwinnedHadamard.closedGadget G)
    (Sum.elim Fin.elim0 side) Fin.elim0 (fun i => i.elim0)
  have hlhs : blockGadgetValue (Matrix.of B) (TwinnedHadamard.closedGadget G)
      (Sum.elim Fin.elim0 side) Fin.elim0 =
      ∑ f : {f : W → Fin l ⊕ Fin r // ∀ v, shore (f v) = side v},
        ∏ e, blockTable (Matrix.of B) (f.1 (G.src e)) (f.1 (G.dst e)) := by
    unfold blockGadgetValue
    rw [← Equiv.sum_comp (closedColourings side)]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    rfl
  rw [← hlhs, hval]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  unfold sidedClassValue
  rw [Finset.sum_eq_single (fun _ => a)]
  · have he : ∀ e, T.sideRead (Sum.elim Fin.elim0 side ((TwinnedHadamard.closedGadget G).src e))
        (Sum.elim Fin.elim0 side ((TwinnedHadamard.closedGadget G).dst e))
        (Sum.elim (T.colourClass ∘ Fin.elim0) (fun _ => a)
          ((TwinnedHadamard.closedGadget G).src e))
        (Sum.elim (T.colourClass ∘ Fin.elim0) (fun _ => a)
          ((TwinnedHadamard.closedGadget G).dst e)) = T.core a a := by
      intro e
      have hne := hside e
      simp only [TwinnedHadamard.closedGadget, Sum.elim_inr, sideRead]
      have k : ∀ s t : Fin 2, s ≠ t → (if s = 0 ∧ t = 1 then T.core a a
          else if s = 1 ∧ t = 0 then T.core a a else 0) = T.core a a := by
        intro s t hst
        fin_cases s <;> fin_cases t <;> simp at hst ⊢
      exact k _ _ hne
    simp only [he, Finset.prod_const, Finset.card_univ, TwinnedHadamard.vertexDegree_closedGadget,
      Sum.elim_inr]
    ring
  · intro β _ hβ
    exact absurd (funext fun v => hs (β v)) hβ
  · intro hn
    exact absurd (Finset.mem_univ _) hn

end TwinnedHadamardBlock

/-! ### Lemma 6.4, Lemma 6.5(ii) and the named step -/

open scoped Classical in
/-- **Lemma 6.4 (order one).** If the Hadamard factor has order `m = 1`, with its
unique index `a`, then in either kind the twinned Hadamard matrix has finite type and
its problem is in FP (in the bipartite kind, the problem of the bipartite double);
and for every graph `G` (planar or not), bipartite with its sides named in the
bipartite kind, `Z(G) = (c H(a,a))^{|E|} ∏_{v ∈ L} μ_a(deg v) ∏_{v ∈ R} μ'_a(deg v)`,
which in the nonbipartite kind reads `(c H(a,a))^{|E|} ∏_{v ∈ V} μ_a(deg v)`. -/
theorem order_one_printed :
    (∀ (q : ℕ) (M : Fin q → Fin q → Qbar) (T : TwinnedHadamard M), T.order = 1 →
      FiniteType (Matrix.of M) ∧
      ∀ (a : Fin T.order) (W E : Type) [Fintype W] [Fintype E] (G : MultiGraph W E),
        ∑ σ : W → Fin q, ∏ e, M (σ (G.src e)) (σ (G.dst e)) =
          (T.scale * T.core a a) ^ Fintype.card E * ∏ v, T.moment a (vertexDegree G v)) ∧
    (∀ (q : ℕ) (P : Presentation q) (T : TwinnedHadamard P.denotation.table), T.order = 1 →
      HasPolynomialTimeAlgorithm P) ∧
    (∀ (l r : ℕ) (B : Fin l → Fin r → Qbar) (T : TwinnedHadamardBlock B), T.order = 1 →
      FiniteTypeBlock (Matrix.of B) ∧
      ∀ (a : Fin T.order) (W E : Type) [Fintype W] [Fintype E] (G : MultiGraph W E)
        (side : W → Fin 2), (∀ e, side (G.src e) ≠ side (G.dst e)) →
        ∑ f : {f : W → Fin l ⊕ Fin r // ∀ v, shore (f v) = side v},
            ∏ e, blockTable (Matrix.of B) (f.1 (G.src e)) (f.1 (G.dst e)) =
          (T.scale * T.core a a) ^ Fintype.card E *
            ∏ v, T.sideMoment (side v) a (vertexDegree G v)) ∧
    ∀ (l r : ℕ) (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
      (T : TwinnedHadamardBlock fun x y => F.intoQbar (B x y)), T.order = 1 →
      HasPolynomialTimeAlgorithm (bipartiteDouble F B) := by
  obtain ⟨h1, h2, -⟩ := order_one
  refine ⟨h1, h2, fun l r B T h => ⟨T.finiteTypeBlock_of_order_eq_one h,
    fun a W E _ _ G side hside => T.sidedValue_of_order_eq_one h a G side hside⟩,
    fun l r F B T h => (twinned_hadamard_dichotomy.2 l r F B ⟨T⟩).1 ?_⟩
  exact (SymPlGH.Paper.finiteTypeBlock_map_iff (Matrix.of B) F.intoQbar).1
    (T.finiteTypeBlock_of_order_eq_one h)

open scoped Classical in
/-- **Lemma 6.5(ii) (neutral vertices).** In either kind, and for a gadget with any
number of terminals, replacing the colours of the terminals by twins of them
multiplies the value by a root of unity. In the bipartite kind the gadget has sides,
and a twin of a colour is a colour of the same side and the same index. -/
theorem neutral_vertices_twins :
    (∀ (q : ℕ) (M : Fin q → Fin q → Qbar) (T : TwinnedHadamard M) (n : ℕ) (V E : Type)
      [Fintype V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E) (x x' : Fin n → Fin q),
      (∀ i, T.twinClass (x' i) = T.twinClass (x i)) →
      ∃ ζ : Qbar, IsRootOfUnity ζ ∧
        gadgetValue (Matrix.of M) G x' = ζ * gadgetValue (Matrix.of M) G x) ∧
    ∀ (l r : ℕ) (B : Fin l → Fin r → Qbar) (T : TwinnedHadamardBlock B) (n : ℕ) (V E : Type)
      [Fintype V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E) (sort : Fin n ⊕ V → Fin 2)
      (x x' : Fin n → Fin l ⊕ Fin r),
      (∀ i, SymPlGH.FiniteType.shoreOf (x' i) = SymPlGH.FiniteType.shoreOf (x i) ∧
        T.colourClass (x' i) = T.colourClass (x i)) →
      ∃ ζ : Qbar, IsRootOfUnity ζ ∧
        blockGadgetValue (Matrix.of B) G sort x' = ζ * blockGadgetValue (Matrix.of B) G sort x :=
  ⟨fun _ _ T _ _ _ _ _ G x x' hx => T.gadgetValue_twins G x x' hx,
    fun _ _ _ T _ _ _ _ _ G sort x x' hx => T.blockGadgetValue_twins G sort x x' hx⟩

/-- **Finite type on twin classes**, both kinds, as an equivalence. For a period
`ℓ`, the twinned Hadamard matrix has finite type if and only if, for each number of
distinct terminals, each choice of their sides (bipartite kind) and each choice of
their degrees modulo `ℓ`, the values on twin classes of the gadgets with such
terminals lie on finitely many lines. -/
theorem finiteType_iff_classValuesMod_printed :
    (∀ (q : ℕ) (M : Fin q → Fin q → Qbar) (T : TwinnedHadamard M) (ℓ : ℕ), T.IsPeriod ℓ →
      (FiniteType (Matrix.of M) ↔ ∀ (n : ℕ) (d : Fin n → ℕ),
        ((fun z => Submodule.span Qbar {z}) '' T.classValuesMod ℓ n d).Finite)) ∧
    ∀ (l r : ℕ) (B : Fin l → Fin r → Qbar) (T : TwinnedHadamardBlock B) (ℓ : ℕ), T.IsPeriod ℓ →
      (FiniteTypeBlock (Matrix.of B) ↔ ∀ (n : ℕ) (word : Fin n → Fin 2) (d : Fin n → ℕ),
        ((fun z => Submodule.span Qbar {z}) '' T.classValuesMod ℓ n word d).Finite) :=
  ⟨fun _ _ T _ hℓ => T.finiteType_iff_classValuesMod hℓ,
    fun _ _ _ T _ hℓ => T.finiteTypeBlock_iff_classValuesMod hℓ⟩

/-- **Reduction to legs**, both kinds, as an equivalence. The twinned Hadamard matrix
has finite type if and only if, for every `w`, the values on twin classes of the plane
gadgets with `w` legs (left terminals of degree one in the bipartite kind) lie on
finitely many lines. -/
theorem finiteType_iff_legValues_printed :
    (∀ (q : ℕ) (M : Fin q → Fin q → Qbar) (T : TwinnedHadamard M),
      (FiniteType (Matrix.of M) ↔
        ∀ w, ((fun z => Submodule.span Qbar {z}) '' T.legValues w).Finite)) ∧
    ∀ (l r : ℕ) (B : Fin l → Fin r → Qbar) (T : TwinnedHadamardBlock B),
      (FiniteTypeBlock (Matrix.of B) ↔
        ∀ w, ((fun z => Submodule.span Qbar {z}) '' T.legValues w).Finite) := by
  refine ⟨fun q M T => ⟨fun hft w => ?_, T.finiteType_of_legValues⟩,
    fun l r B T => ⟨fun hft w => ?_, T.finiteTypeBlock_of_legValues⟩⟩
  · obtain ⟨ℓ, hℓ⟩ := T.exists_period
    refine (((T.finiteType_iff_classValuesMod hℓ).1 hft w fun _ => 1).subset
      (Set.image_mono ?_))
    rintro _ ⟨V, E, _, _, G, hG, hdeg, rfl⟩
    exact ⟨V, E, inferInstance, inferInstance, G, hG,
      fun i => by rw [hdeg i], rfl⟩
  · obtain ⟨ℓ, hℓ⟩ := T.exists_period
    refine (((T.finiteTypeBlock_iff_classValuesMod hℓ).1 hft w (fun _ => 0) fun _ => 1).subset
      (Set.image_mono ?_))
    rintro _ ⟨V, E, _, _, G, sort, hG, hdeg, rfl⟩
    exact ⟨V, E, inferInstance, inferInstance, G, sort, hG,
      fun i => by rw [hdeg i], rfl⟩

end SymPlGH.Paper
