module

public import SymPlGH.Paper.ConditionF

/-!
# Finite type gives Condition F (Lemma 9.1)

Let `Ψ` be a bipartite twinned Hadamard matrix of finite type, with a choice `T`
of its Hadamard factor `H` and phases, and let `N` be a period of `T`. A gadget
of `H` (inner vertices of degrees divisible by `N`) is a gadget with sides of `Ψ`.
At colours `x` of the terminals its value for `Ψ` is a nonzero number times
`θ(x₁)^{d₁} θ(x₂)^{d₂}` times its value for `H` at the classes of `x` (the
moment of a neutral inner vertex is the size of its class). For fixed degrees
`d` of the terminals modulo `N` this is the image of the value for `H` under an
injective linear map, so the values for `H` lie on finitely many lines.

* `TwinnedHadamardBlock.coreBlock`: `H` as a twinned Hadamard block with one
  colour per class and phases one.
* `TwinnedHadamardBlock.blockGadgetValue_eq_neutral`: the identity above.
* `TwinnedHadamardBlock.conditionF_of_finiteTypeBlock`: Lemma 9.1.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement
open scoped BigOperators Classical

namespace TwinnedHadamardBlock

variable {l r : ℕ} {Ψ : Fin l → Fin r → Qbar} (T : TwinnedHadamardBlock Ψ)

private theorem card_filter_rowClass' (a : Fin T.order) :
    (Finset.univ.filter fun x => T.rowClass x = a).card = T.rowSize := by
  rw [← T.rowClass_card a, Fintype.card_subtype]

private theorem card_filter_colClass' (a : Fin T.order) :
    (Finset.univ.filter fun y => T.colClass y = a).card = T.colSize := by
  rw [← T.colClass_card a, Fintype.card_subtype]

omit T in
/-- The moments of a side at a multiple of a period. -/
private theorem sideMoment_of_dvd' {T : TwinnedHadamardBlock Ψ} {ℓ : ℕ} (hℓ : T.IsPeriod ℓ)
    (a : Fin T.order) {d : ℕ} (hd : ℓ ∣ d) :
    T.sideMoment 0 a d = T.rowSize ∧ T.sideMoment 1 a d = T.colSize := by
  obtain ⟨k, rfl⟩ := hd
  have hrow : ∀ x, T.rowPhase x ^ (ℓ * k) = 1 := fun x => by
    rw [pow_mul, hℓ.rowPhase_pow, one_pow]
  have hcol : ∀ y, T.colPhase y ^ (ℓ * k) = 1 := fun y => by
    rw [pow_mul, hℓ.colPhase_pow, one_pow]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  unfold sideMoment
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [colourClass_inl, colourClass_inr, shoreOf_inl', shoreOf_inr', colourPhase,
    Sum.elim_inl, Sum.elim_inr, hrow, hcol, ite_true, h10, h10.symm, ite_false, mul_one,
    ite_self, Finset.sum_const_zero, add_zero, zero_add]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  simp only [Finset.sum_const, card_filter_rowClass', card_filter_colClass', nsmul_eq_mul, mul_one]
  trivial

omit T in
private theorem blockGadgetValue_eq_zero_of_not_fits' {a b : ℕ} {B : Fin a → Fin b → Qbar} {n : ℕ}
    {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E) (sort : Fin n ⊕ V → Fin 2) (x : Fin n → Fin a ⊕ Fin b)
    (hx : ¬ ∀ i, SymPlGH.FiniteType.shoreOf (x i) = sort (.inl i)) :
    blockGadgetValue (Matrix.of B) G sort x = 0 := by
  push Not at hx
  obtain ⟨i, hi⟩ := hx
  unfold blockGadgetValue
  refine Finset.sum_eq_zero fun f _ => ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ i), zero_mul]
  split_ifs with hfi
  · refine absurd ?_ hi
    rw [← hfi]
    have := f.2 (.inl i)
    rcases h : f.val (.inl i) <;> rw [h] at this <;> exact this
  · rfl

/-- The Hadamard factor as a twinned Hadamard block: one colour per class, all
phases one, scalar one. -/
def coreBlock : TwinnedHadamardBlock (fun a b : Fin T.order => T.core a b) where
  order := T.order
  order_pos := T.order_pos
  core := T.core
  core_hadamard := T.core_hadamard
  rowClass := id
  colClass := id
  rowSize := 1
  colSize := 1
  rowSize_pos := one_pos
  colSize_pos := one_pos
  rowClass_card k := by simp
  colClass_card k := by simp
  scale := 1
  scale_ne_zero := one_ne_zero
  rowPhase _ := 1
  colPhase _ := 1
  rowPhase_root _ := ⟨1, one_pos, one_pow 1⟩
  colPhase_root _ := ⟨1, one_pos, one_pow 1⟩
  entry _ _ := by simp

theorem coreBlock_isPeriod {N : ℕ} (hN : T.IsPeriod N) : T.coreBlock.IsPeriod N :=
  ⟨hN.pos, hN.even, fun _ => one_pow _, fun _ => one_pow _, hN.core_pow⟩

/-- The classes of the colours, side by side. -/
def classMap : Fin l ⊕ Fin r → Fin T.order ⊕ Fin T.order := Sum.map T.rowClass T.colClass

theorem classMap_surjective : Function.Surjective T.classMap := by
  rintro (a | b)
  · obtain ⟨x, hx⟩ := exists_mem_class T.order_pos T.rowSize_pos T.rowClass T.rowClass_card
    have : 0 < Fintype.card {x // T.rowClass x = a} := (T.rowClass_card a).symm ▸ T.rowSize_pos
    obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.mp this
    exact ⟨.inl x, by simp [classMap, hx]⟩
  · have : 0 < Fintype.card {y // T.colClass y = b} := (T.colClass_card b).symm ▸ T.colSize_pos
    obtain ⟨⟨y, hy⟩⟩ := Fintype.card_pos_iff.mp this
    exact ⟨.inr y, by simp [classMap, hy]⟩

/-- The size of the class of a side. -/
def sideSize (s : Fin 2) : ℕ := if s = 0 then T.rowSize else T.colSize

/-- **A gadget of `H` read in `Ψ`**: at every colouring `x` of the terminals the
value for `Ψ` is `c^{|E|} (∏_v t_v) ∏_i θ(x_i)^{d_i}` times the value for `H` at
the classes of `x`, where `t_v` is the size of a class of the side of the inner
vertex `v`. -/
theorem blockGadgetValue_eq_neutral {N : ℕ} (hN : T.IsPeriod N) {n : ℕ} {V E : Type} [Fintype V]
    [Fintype E] (G : MultiGraph (Fin n ⊕ V) E) (word : Fin n → Fin 2) (sort : V → Fin 2)
    (neutral : ∀ v, N ∣ vertexDegree G (.inr v)) (x : Fin n → Fin l ⊕ Fin r) :
    blockGadgetValue (Matrix.of Ψ) G (Sum.elim word sort) x =
      (T.scale ^ Fintype.card E * ∏ i, T.colourPhase (x i) ^ vertexDegree G (.inl i)) *
      ((∏ v, (T.sideSize (sort v) : Qbar)) *
      blockGadgetValue (Matrix.of fun a b => T.core a b) G (Sum.elim word sort)
        (fun i => T.classMap (x i))) := by
  by_cases fits : ∀ i, SymPlGH.FiniteType.shoreOf (x i) = Sum.elim word sort (.inl i)
  · have fits' : ∀ i, SymPlGH.FiniteType.shoreOf (T.classMap (x i)) =
        Sum.elim word sort (.inl i) := fun i => by
      rw [← fits i]; rcases x i <;> rfl
    rw [T.blockGadgetValue_eq_sidedClassValue G _ x fits,
      T.coreBlock.blockGadgetValue_eq_sidedClassValue G _ _ fits']
    have hc : T.coreBlock.colourClass ∘ (fun i => T.classMap (x i)) = T.colourClass ∘ x := by
      funext i
      simp only [Function.comp_apply]
      rcases x i with a | b <;> rfl
    have h0 : ∀ i, T.coreBlock.colourPhase (T.classMap (x i)) = 1 := fun i => by
      rcases x i <;> rfl
    simp only [h0, one_pow, Finset.prod_const_one, mul_one, hc]
    have one : T.coreBlock.scale = 1 := rfl
    rw [one, one_pow, one_mul]
    have hs : T.sidedClassValue G (Sum.elim word sort) (T.colourClass ∘ x) =
        (∏ v, (T.sideSize (sort v) : Qbar)) *
          T.coreBlock.sidedClassValue G (Sum.elim word sort) (T.colourClass ∘ x) := by
      unfold sidedClassValue
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      have hm : ∀ v, T.sideMoment (Sum.elim word sort (.inr v)) (β v) (vertexDegree G (.inr v)) =
          T.sideSize (sort v) * T.coreBlock.sideMoment (Sum.elim word sort (.inr v)) (β v)
            (vertexDegree G (.inr v)) := fun v => by
        obtain ⟨h0, h1⟩ := sideMoment_of_dvd' hN (β v) (neutral v)
        obtain ⟨c0, c1⟩ := sideMoment_of_dvd' (T.coreBlock_isPeriod hN) (β v) (neutral v)
        simp only [Sum.elim_inr, sideSize]
        rcases Fin.exists_fin_two.mp ⟨sort v, rfl⟩ with h | h <;> rw [h]
        · rw [h0, c0]; simp [coreBlock]
        · rw [h1, c1]; simp [coreBlock]
      simp only [hm, Finset.prod_mul_distrib]
      have hr : ∀ s s' a b, T.coreBlock.sideRead s s' a b = T.sideRead s s' a b :=
        fun _ _ _ _ => rfl
      simp only [hr]
      rw [mul_assoc]
      congr!
    rw [hs]
    congr!

  · have nf : ¬ ∀ i, SymPlGH.FiniteType.shoreOf (T.classMap (x i)) =
        Sum.elim word sort (.inl i) := fun h => fits fun i => by
      rw [← h i]; rcases x i <;> rfl
    rw [blockGadgetValue_eq_zero_of_not_fits' G _ x fits,
      blockGadgetValue_eq_zero_of_not_fits' G _ _ nf, mul_zero, mul_zero]

private theorem lines_finite_of_injective' {K X Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (Φ : X →ₗ[K] Y) (hΦ : Function.Injective Φ) (Z : Set X)
    (S : Set Y) (hS : ((fun y => Submodule.span K {y}) '' S).Finite) (hZ : ∀ z ∈ Z, Φ z ∈ S) :
    ((fun z => Submodule.span K {z}) '' Z).Finite := by
  refine (hS.preimage (Submodule.map_injective_of_injective hΦ).injOn).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨Φ z, hZ z hz, ?_⟩
  change Submodule.span K {Φ z} = Submodule.map Φ (Submodule.span K {z})
  rw [Submodule.map_span, Set.image_singleton]

private theorem identifyTerminals_id {D : Type} [Fintype D] {n : ℕ} (f : (Fin n → D) → Qbar) :
    identifyTerminals (id : Fin n → Fin n) f = f := by
  funext x
  unfold identifyTerminals
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra h; push Not at h; exact hy (funext h).symm
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
  · simp

/-- The phase factor of the terminals at degrees `d`, composed with the classes:
a linear map from the functions on classes of two terminals to the functions on
colours. -/
def phaseClassLin {n : ℕ} (d : Fin n → ℕ) :
    ((Fin n → Fin T.order ⊕ Fin T.order) → Qbar) →ₗ[Qbar] ((Fin n → Fin l ⊕ Fin r) → Qbar) where
  toFun f x := (∏ i, T.colourPhase (x i) ^ d i) * f (fun i => T.classMap (x i))
  map_add' f g := by funext x; simp [mul_add]
  map_smul' c f := by funext x; simp; ring

theorem phaseClassLin_injective {n : ℕ} (d : Fin n → ℕ) : Function.Injective (T.phaseClassLin d) := by
  intro f g h
  funext y
  choose lift hlift using T.classMap_surjective
  have hx := congrFun h (fun i => lift (y i))
  simp only [phaseClassLin, LinearMap.coe_mk, AddHom.coe_mk, hlift] at hx
  have hne : (∏ i, T.colourPhase (lift (y i)) ^ d i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (by
      rcases lift (y i) with a | b
      · exact T.rowPhase_ne_zero a
      · exact T.colPhase_ne_zero b)
  exact mul_left_cancel₀ hne hx

theorem colourPhase_pow_period {N : ℕ} (hN : T.IsPeriod N) (u : Fin l ⊕ Fin r) :
    T.colourPhase u ^ N = 1 := by
  rcases u with a | b
  · exact hN.rowPhase_pow a
  · exact hN.colPhase_pow b

/-- **Lemma 9.1, finite type gives Condition F.** Let `Ψ` be a bipartite twinned
Hadamard matrix of finite type, `T` a choice of its Hadamard factor `H` and
phases, and `N` a period of `T`. Then `H` satisfies Condition F at the period `N`:
for each side, the values of the gadgets of `H` (inner vertices of degrees
divisible by `N`) with two terminals on that side lie on finitely many lines. -/
theorem conditionF_of_finiteTypeBlock (ft : FiniteTypeBlock (Matrix.of Ψ)) {N : ℕ}
    (hN : T.IsPeriod N) : ConditionF (Matrix.of fun a b => T.core a b) N := by
  intro s
  let w : Fin 2 → Fin 2 := fun _ => s
  let S := neutralGadgetValues (Matrix.of fun a b => T.core a b) N w
  let Y := blockGadgetValues (Matrix.of Ψ) w
  have hY : ((fun g => Submodule.span Qbar {g}) '' Y).Finite := by
    have := ft 2 2 id Function.surjective_id w
    simpa only [identifyTerminals_id, Set.image_id'] using this
  let Y' : Set ((Fin 2 → Fin l ⊕ Fin r) → Qbar) := {g | ∃ c : Qbar, c ≠ 0 ∧ ∃ y ∈ Y, g = c • y}
  have hY' : ((fun g => Submodule.span Qbar {g}) '' Y').Finite := hY.subset (by
    rintro _ ⟨g, ⟨c, hc, y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, (Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc) y).symm⟩)
  let Z (d : Fin 2 → Fin N) : Set ((Fin 2 → Fin T.order ⊕ Fin T.order) → Qbar) :=
    {f | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin 2 ⊕ V) E),
      Nonempty (TerminalDrawing G) ∧ ∃ sort : V → Fin 2,
        (∀ v, N ∣ vertexDegree G (.inr v)) ∧ (∀ i, vertexDegree G (.inl i) % N = d i) ∧
        f = blockGadgetValue (Matrix.of fun a b => T.core a b) G (Sum.elim w sort)}
  have cover : S ⊆ ⋃ d, Z d := by
    rintro f ⟨V, E, _, _, G, dr, sort, neutral, rfl⟩
    exact Set.mem_iUnion.mpr ⟨fun i => ⟨vertexDegree G (.inl i) % N, Nat.mod_lt _ hN.pos⟩,
      V, E, inferInstance, inferInstance, G, dr, sort, neutral, fun i => rfl, rfl⟩
  refine (Set.finite_iUnion fun d => ?_).subset ((Set.image_mono cover).trans
    (Set.image_iUnion).subset)
  refine lines_finite_of_injective' (T.phaseClassLin fun i => (d i : ℕ))
    (T.phaseClassLin_injective _) (Z d) Y' hY' ?_
  rintro f ⟨V, E, _, _, G, dr, sort, neutral, degs, rfl⟩
  have hc : (T.scale ^ Fintype.card E * ∏ v, (T.sideSize (sort v) : Qbar)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ T.scale_ne_zero) (Finset.prod_ne_zero_iff.mpr fun v _ => by
      unfold sideSize; split_ifs
      · exact Nat.cast_ne_zero.mpr T.rowSize_pos.ne'
      · exact Nat.cast_ne_zero.mpr T.colSize_pos.ne')
  refine ⟨(T.scale ^ Fintype.card E * ∏ v, (T.sideSize (sort v) : Qbar))⁻¹, inv_ne_zero hc,
    blockGadgetValue (Matrix.of Ψ) G (Sum.elim w sort), ⟨V, E, inferInstance, inferInstance, G, dr,
      sort, rfl⟩, ?_⟩
  funext x
  rw [Pi.smul_apply, T.blockGadgetValue_eq_neutral hN G w sort neutral x, smul_eq_mul]
  simp only [phaseClassLin, LinearMap.coe_mk, AddHom.coe_mk]
  have hdeg : ∀ i, T.colourPhase (x i) ^ vertexDegree G (.inl i) =
      T.colourPhase (x i) ^ ((d i : ℕ)) := fun i => by
    rw [← degs i]
    conv_lhs => rw [← Nat.mod_add_div (vertexDegree G (.inl i)) N]
    rw [pow_add, pow_mul, T.colourPhase_pow_period hN, one_pow, mul_one]
  simp only [hdeg]
  symm
  rw [inv_mul_eq_iff_eq_mul₀ hc, mul_mul_mul_comm]

end TwinnedHadamardBlock

end SymPlGH.Paper
