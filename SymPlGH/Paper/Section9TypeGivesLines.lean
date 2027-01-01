module

public import SymPlGH.Paper.TypeGivesConditionF

/-!
# Finite type gives finitely many lines at every boundary (Lemma 9.1)

Let `Ψ` be a bipartite twinned Hadamard matrix of finite type, with any choice `T` of its Hadamard
factor `H` and phases, and let `N` be a period of `T`. For every number of terminals and every
choice of their sides, the values, for the matrix `H`, of the gadgets with sides that have such
terminals and whose inner vertices have degrees divisible by `N` lie on finitely many lines. In
particular this holds, for each side, for the gadgets with two terminals on that side, and so `H`
satisfies Condition F.

* `TwinnedHadamardBlock.neutralGadgetValues_lines_finite`: the lines at every boundary;
* `TwinnedHadamardBlock.lemma_9_1`: the lemma.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement
open scoped BigOperators Classical

namespace TwinnedHadamardBlock

variable {l r : ℕ} {Ψ : Fin l → Fin r → Qbar} (T : TwinnedHadamardBlock Ψ)

private theorem lines_finite_of_injective_9 {K X Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (Φ : X →ₗ[K] Y) (hΦ : Function.Injective Φ) (Z : Set X)
    (S : Set Y) (hS : ((fun y => Submodule.span K {y}) '' S).Finite) (hZ : ∀ z ∈ Z, Φ z ∈ S) :
    ((fun z => Submodule.span K {z}) '' Z).Finite := by
  refine (hS.preimage (Submodule.map_injective_of_injective hΦ).injOn).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨Φ z, hZ z hz, ?_⟩
  change Submodule.span K {Φ z} = Submodule.map Φ (Submodule.span K {z})
  rw [Submodule.map_span, Set.image_singleton]


private theorem identifyTerminals_id_9 {D : Type} [Fintype D] {n : ℕ} (f : (Fin n → D) → Qbar) :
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

/-- **Finite type gives finitely many lines at every boundary.** Let `Ψ` be a bipartite twinned
Hadamard matrix of finite type, `T` any choice of its Hadamard factor `H` and phases, and `N` a
period of `T`. Then for every number `n` of terminals and every choice `word` of their sides, the
values, for `H`, of the gadgets with sides that have these terminals and whose inner vertices have
degrees divisible by `N` lie on finitely many lines. -/
theorem neutralGadgetValues_lines_finite (ft : FiniteTypeBlock (Matrix.of Ψ)) {N : ℕ}
    (hN : T.IsPeriod N) {n : ℕ} (w : Fin n → Fin 2) :
    ((fun T => Submodule.span Qbar {T}) ''
      neutralGadgetValues (Matrix.of fun a b => T.core a b) N w).Finite := by
  let S := neutralGadgetValues (Matrix.of fun a b => T.core a b) N w
  let Y := blockGadgetValues (Matrix.of Ψ) w
  have hY : ((fun g => Submodule.span Qbar {g}) '' Y).Finite := by
    have := ft n n id Function.surjective_id w
    simpa only [identifyTerminals_id_9, Set.image_id'] using this
  let Y' : Set ((Fin n → Fin l ⊕ Fin r) → Qbar) := {g | ∃ c : Qbar, c ≠ 0 ∧ ∃ y ∈ Y, g = c • y}
  have hY' : ((fun g => Submodule.span Qbar {g}) '' Y').Finite := hY.subset (by
    rintro _ ⟨g, ⟨c, hc, y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, (Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc) y).symm⟩)
  let Z (d : Fin n → Fin N) : Set ((Fin n → Fin T.order ⊕ Fin T.order) → Qbar) :=
    {f | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin n ⊕ V) E),
      Nonempty (TerminalDrawing G) ∧ ∃ sort : V → Fin 2,
        (∀ v, N ∣ vertexDegree G (.inr v)) ∧ (∀ i, vertexDegree G (.inl i) % N = d i) ∧
        f = blockGadgetValue (Matrix.of fun a b => T.core a b) G (Sum.elim w sort)}
  have cover : S ⊆ ⋃ d, Z d := by
    rintro f ⟨V, E, _, _, G, dr, sort, neutral, rfl⟩
    exact Set.mem_iUnion.mpr ⟨fun i => ⟨vertexDegree G (.inl i) % N, Nat.mod_lt _ hN.pos⟩,
      V, E, inferInstance, inferInstance, G, dr, sort, neutral, fun i => rfl, rfl⟩
  refine (Set.finite_iUnion fun d => ?_).subset ((Set.image_mono cover).trans
    (Set.image_iUnion).subset)
  refine lines_finite_of_injective_9 (T.phaseClassLin fun i => (d i : ℕ))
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

/-- **Lemma 9.1** (finite type gives Condition F). Let `Ψ` be a bipartite twinned Hadamard matrix
of finite type, with any choice `T` of its Hadamard factor `H` and phases, and let `N` be a period
of the choice. Then for every number of terminals and every choice of their sides, the values,
for `H`, of the gadgets with sides that have such terminals and whose inner vertices have degrees
divisible by `N` lie on finitely many lines; in particular this holds, for each side, for the
gadgets with two terminals on that side; hence `H` satisfies Condition F. -/
theorem lemma_9_1 (ft : FiniteTypeBlock (Matrix.of Ψ)) {N : ℕ} (hN : T.IsPeriod N) :
    (∀ (n : ℕ) (w : Fin n → Fin 2), ((fun T => Submodule.span Qbar {T}) ''
      neutralGadgetValues (Matrix.of fun a b => T.core a b) N w).Finite) ∧
      ConditionF (Matrix.of fun a b => T.core a b) N :=
  ⟨fun _ w => T.neutralGadgetValues_lines_finite ft hN w,
    fun s => T.neutralGadgetValues_lines_finite ft hN (fun _ : Fin 2 => s)⟩

end TwinnedHadamardBlock

end SymPlGH.Paper
