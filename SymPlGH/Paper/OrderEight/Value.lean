module

public import SymPlGH.Paper.OrderEight.AlgebraThird

@[expose] public section

noncomputable section

/-!
# The value of the matrix of order eight on plane multigraphs

In the phase formula, `F(λ₀)` is a Gauss sum of `q(h) + 2⟨h, λ₀⟩`, a phase of degree two with even
cross terms, and `∑_{s ∈ S} i^(ψ(y₀ + s))` is a Gauss sum of `ψ` on the coset `y₀ + S`, whose
third differences are `t₃ + 2t₄`. On a plane multigraph `t₃ ≡ 0 (mod 4)` on `S` and `t₄` is even
(the two parities), so both Gauss sums lie in `{0} ∪ {u (1 + i)^k : u⁴ = 1}`, and so does
`Z_C(G)`. In `ℂ` this is `{0} ∪ {u 2^(k/2) : u⁸ = 1}`.

The same holds for `C ⊗ ε`, whose value is `Z_C(G)` times the Gauss sum `∑_s ∏_e (-1)^(s_u+s_v)`,
and for the bipartite doubles, whose value is `Z` of the core times the number of proper
two-colourings of the shores, zero or a power of two.
-/

namespace SymPlGH.Paper.OrderEight

open PlanarCounting.Statement SymPlGH.Paper.Example
open scoped Classical

section Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E)

omit [Fintype V] [DecidableEq V] in
theorem thirdDiff_cutForm (x a b c : V → ZMod 2) : thirdDiff (cutForm G) x a b c = 0 := by
  simp only [thirdDiff, cutForm, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun e _ => ?_
  have e1 : ∀ u w : V → ZMod 2, (u + w) (G.src e) + (u + w) (G.dst e) =
      (u (G.src e) + u (G.dst e)) + (w (G.src e) + w (G.dst e)) := by
    intro u w; simp only [Pi.add_apply]; ring
  simp only [e1]
  exact lift_thirdDiff _ _ _ _

omit [Fintype V] [DecidableEq V] in
theorem thirdDiff_add (φ φ' : (V → ZMod 2) → ZMod 4) (x a b c : V → ZMod 2) :
    thirdDiff (fun w => φ w + φ' w) x a b c = thirdDiff φ x a b c + thirdDiff φ' x a b c := by
  simp only [thirdDiff]; ring

omit [DecidableEq V] in
theorem thirdDiff_twice_inner (lam x a b c : V → ZMod 2) :
    thirdDiff (fun h => twice (inner h lam)) x a b c = 0 := by
  simp only [thirdDiff, inner_add_left, twice_add]
  abel

/-- `F(λ)` is a Gauss sum of a phase of degree two. -/
theorem cutGaussSum_isGaussValue (lam : V → ZMod 2) : IsGaussValue (cutGaussSum G lam) :=
  gaussSum_isGaussValue _ (V → ZMod 2) rfl _ fun x a b c => by
    rw [thirdDiff_add, thirdDiff_cutForm, thirdDiff_twice_inner, add_zero]

theorem natCast_zmod_four_eq_zero {n : ℕ} (h : 4 ∣ n) : (n : ZMod 4) = 0 :=
  (ZMod.natCast_eq_zero_iff n 4).mpr h

theorem two_mul_even_cast {n : ℕ} (h : Even n) : 2 * (n : ZMod 4) = 0 := by
  obtain ⟨m, rfl⟩ := h
  rw [show m + m = 2 * m by ring]
  push_cast
  rw [← mul_assoc, show (2 : ZMod 4) * 2 = 0 from rfl, zero_mul]

/-- **Theorem (the value set), from the two parities.** If the two parities hold, then on every
plane multigraph `Z_C(G) ∈ {0} ∪ {u (1 + i)^k : u⁴ = 1}`. -/
theorem partitionFunction_isGaussValue (four : FourCutsEven) (three : ThreeCutsDivisible)
    (hG : G.IsPlane) : IsGaussValue (partitionFunction G orderEight) := by
  obtain ⟨lam₀, h₀⟩ := exists_cutCharacter G
  by_cases hsupp : ∃ y₀, InSupport G y₀
  swap
  · push Not at hsupp
    rw [partitionFunction_eq_zero G h₀ hsupp]
    exact IsGaussValue.zero
  obtain ⟨y₀, hy₀⟩ := hsupp
  rw [partitionFunction_eq_phaseSum G h₀ hy₀]
  refine ((IsGaussValue.pow_two _).mul (cutGaussSum_isGaussValue G lam₀).conj).mul ?_
  refine gaussSum_isGaussValue _ (radical G) rfl _ fun s a b c => ?_
  rw [thirdDiff_restrict]
  have hx : InSupport G (y₀ + s) := (inSupport_add_iff G hy₀ s).mpr s.2
  rw [thirdDiff_phase G h₀ hx a.2 b.2 c.2]
  have h3 := three G hG a b c ((mem_radical_iff G a).mp a.2) ((mem_radical_iff G b).mp b.2)
    ((mem_radical_iff G c).mp c.2)
  have h4 := four G hG (y₀ + s) a b c hx.1 (radical_harmonic G a.2) (radical_harmonic G b.2)
    (radical_harmonic G c.2)
  rw [natCast_zmod_four_eq_zero h3, two_mul_even_cast h4, add_zero]

/-! ### The twin signs -/

theorem twinSign_eq (s t : Fin 2) : twinSign s t = ipow (twice ((s : ZMod 2) + t)) := by
  fin_cases s <;> fin_cases t
  · change (if (0 : Fin 2) = 0 then (1 : GaussianRat) else -1) = ipow 0
    simp
  · change (if (0 : Fin 2) = 1 then (1 : GaussianRat) else -1) = ipow 2
    rw [ipow_two]; simp
  · change (if (1 : Fin 2) = 0 then (1 : GaussianRat) else -1) = ipow 2
    rw [ipow_two]; simp
  · change (if (1 : Fin 2) = 1 then (1 : GaussianRat) else -1) = ipow 0
    simp

/-- The value of the twin sign matrix is a Gauss sum of a linear phase. -/
theorem partitionFunction_twinSign_isGaussValue : IsGaussValue (partitionFunction G twinSign) := by
  have h : partitionFunction G twinSign = ∑ s : V → ZMod 2,
      ipow (∑ e, twice (s (G.src e) + s (G.dst e))) := by
    simp only [partitionFunction, twinSign_eq, ipow_sum]
    rfl
  rw [h]
  refine gaussSum_isGaussValue _ (V → ZMod 2) rfl _ fun x a b c => ?_
  simp only [thirdDiff, Pi.add_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun e _ => ?_
  simp only [twice_add]
  abel

/-- The value of a Kronecker product is the product of the values. -/
theorem partitionFunction_kronecker {m k : ℕ} (A : Matrix (Fin m) (Fin m) GaussianRat)
    (B : Matrix (Fin k) (Fin k) GaussianRat) :
    partitionFunction G (Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kronecker A B)) =
      partitionFunction G A * partitionFunction G B := by
  let e : (V → Fin (m * k)) ≃ (V → Fin m) × (V → Fin k) :=
    { toFun := fun σ => (fun v => (finProdFinEquiv.symm (σ v)).1,
        fun v => (finProdFinEquiv.symm (σ v)).2)
      invFun := fun t v => finProdFinEquiv (t.1 v, t.2 v)
      left_inv := fun σ => by funext v; exact finProdFinEquiv.apply_symm_apply (σ v)
      right_inv := fun t => Prod.ext (funext fun v => by simp) (funext fun v => by simp) }
  simp only [partitionFunction]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ed _ => ?_
  simp [e, Matrix.kronecker, Matrix.kroneckerMap_apply]

/-- **The value set for `C ⊗ ε`.** -/
theorem partitionFunction_twin_isGaussValue (four : FourCutsEven) (three : ThreeCutsDivisible)
    (hG : G.IsPlane) : IsGaussValue (partitionFunction G orderEightTwin) := by
  rw [orderEightTwin, partitionFunction_kronecker]
  exact (partitionFunction_isGaussValue G four three hG).mul
    (partitionFunction_twinSign_isGaussValue G)

/-! ### Bipartite doubles -/

/-- The proper two-colourings of the shores: every edge occurrence joins different shores. -/
def properShores : Finset (V → Bool) :=
  Finset.univ.filter fun side => ∀ e, side (G.src e) ≠ side (G.dst e)

/-- The vectors constant along every edge, a subspace. -/
def edgeConstant : Submodule (ZMod 2) (V → ZMod 2) where
  carrier := {t | ∀ e, t (G.src e) = t (G.dst e)}
  add_mem' := fun ha hb e => by simp [ha e, hb e]
  zero_mem' := fun e => rfl
  smul_mem' := fun c t ht e => by simp [ht e]

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem mem_edgeConstant (t : V → ZMod 2) :
    t ∈ edgeConstant G ↔ ∀ e, t (G.src e) = t (G.dst e) := Iff.rfl

/-- A bit read from a shore. -/
def boolBit (b : Bool) : ZMod 2 := if b then 1 else 0

/-- A shore read from a bit. -/
def bitBool (z : ZMod 2) : Bool := decide (z = 1)

theorem bitBool_boolBit (b : Bool) : bitBool (boolBit b) = b := by revert b; decide

theorem boolBit_bitBool (z : ZMod 2) : boolBit (bitBool z) = z := by revert z; decide

theorem boolBit_proper (p q p' q' : Bool) (h : p ≠ q) (h' : p' ≠ q') :
    boolBit p + boolBit p' = boolBit q + boolBit q' := by
  revert p q p' q'; decide

theorem bitBool_proper (z p' q' : ZMod 2) (b b' : Bool) (h' : b ≠ b') (hp : boolBit b = p')
    (hq : boolBit b' = q') : bitBool (z + p') ≠ bitBool (z + q') := by
  subst hp hq; revert z b b'; decide

/-- The number of proper two-colourings of the shores is `0` or a power of two. -/
theorem card_properShores_isGaussValue :
    IsGaussValue ((properShores G).card : GaussianRat) := by
  by_cases h : (properShores G).Nonempty
  · obtain ⟨side₀, hside₀⟩ := h
    have hs₀ : ∀ e, side₀ (G.src e) ≠ side₀ (G.dst e) := (Finset.mem_filter.mp hside₀).2
    have hc : (properShores G).card = Fintype.card (edgeConstant G) := by
      rw [Fintype.card_subtype]
      refine Finset.card_bij' (fun side _ => fun v => boolBit (side v) + boolBit (side₀ v))
        (fun t _ => fun v => bitBool (t v + boolBit (side₀ v))) ?_ ?_ ?_ ?_
      · intro side hside
        have hs : ∀ e, side (G.src e) ≠ side (G.dst e) := (Finset.mem_filter.mp hside).2
        rw [Finset.mem_filter, mem_edgeConstant]
        exact ⟨Finset.mem_univ _, fun e => boolBit_proper _ _ _ _ (hs e) (hs₀ e)⟩
      · intro t ht
        have ht' : ∀ e, t (G.src e) = t (G.dst e) :=
          (mem_edgeConstant G t).mp (Finset.mem_filter.mp ht).2
        rw [properShores, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun e => ?_⟩
        show bitBool (t (G.src e) + boolBit (side₀ (G.src e))) ≠
          bitBool (t (G.dst e) + boolBit (side₀ (G.dst e)))
        rw [ht' e]
        exact bitBool_proper _ _ _ _ _ (hs₀ e) rfl rfl
      · intro side _
        funext v
        rw [add_assoc, self_add_self, add_zero, bitBool_boolBit]
      · intro t _
        funext v
        rw [boolBit_bitBool, add_assoc, self_add_self, add_zero]
    rw [hc, Module.card_eq_pow_finrank (K := ZMod 2) (V := edgeConstant G), ZMod.card]
    exact IsGaussValue.natCast_pow_two _
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, Nat.cast_zero]
    exact IsGaussValue.zero

/-- The value of the bipartite double of a symmetric matrix `B` is the number of proper
two-colourings of the shores times the value of `B`. -/
theorem partitionFunction_double {m : ℕ} (B : Matrix (Fin m) (Fin m) GaussianRat)
    (hB : ∀ a b, B a b = B b a) :
    partitionFunction G (Matrix.of fun i j : Fin (m + m) =>
        SymPlGH.Paper.blockTable (Matrix.of B) (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)) =
      ((properShores G).card : GaussianRat) * partitionFunction G B := by
  let c : Fin (m + m) ≃ Bool × Fin m := finSumFinEquiv.symm.trans (Equiv.boolProdEquivSum _).symm
  let e : (V → Fin (m + m)) ≃ (V → Bool) × (V → Fin m) :=
    { toFun := fun σ => (fun v => (c (σ v)).1, fun v => (c (σ v)).2)
      invFun := fun t v => c.symm (t.1 v, t.2 v)
      left_inv := fun σ => by funext v; simp
      right_inv := fun t => by simp }
  have he : ∀ (side : V → Bool) (σ : V → Fin m) (v : V), e.symm (side, σ) v =
    c.symm (side v, σ v) :=
    fun _ _ _ => rfl
  have hentry : ∀ (p q : Bool) (a b : Fin m),
      SymPlGH.Paper.blockTable (Matrix.of B) (finSumFinEquiv.symm (c.symm (p, a)))
        (finSumFinEquiv.symm (c.symm (q, b))) = if p ≠ q then B a b else 0 := by
    have hc : ∀ (p : Bool) (a : Fin m),
        finSumFinEquiv.symm (c.symm (p, a)) = if p then Sum.inr a else Sum.inl a := by
      intro p a
      show finSumFinEquiv.symm (finSumFinEquiv (Equiv.boolProdEquivSum (Fin m) (p, a))) = _
      rw [Equiv.symm_apply_apply]
      cases p <;> rfl
    intro p q a b
    rw [hc, hc]
    cases p <;> cases q <;> simp [SymPlGH.Paper.blockTable] <;> first | rfl | exact hB b a
  simp only [partitionFunction]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, properShores, Finset.card_eq_sum_ones,
    Nat.cast_sum, Finset.sum_filter, Finset.sum_mul]
  refine Finset.sum_congr rfl fun side _ => ?_
  split_ifs with hside
  · simp only [Nat.cast_one, one_mul]
    refine Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun ed _ => ?_
    rw [Matrix.of_apply, he, he, hentry, ite_eq_left (hside ed)]
  · simp only [zero_mul]
    push Not at hside
    obtain ⟨ed, hed⟩ := hside
    refine Finset.sum_eq_zero fun σ _ => Finset.prod_eq_zero (Finset.mem_univ ed) ?_
    rw [Matrix.of_apply, he, he, hentry, ite_eq_right (not_not.mpr hed)]

end Graph

/-! ### In `ℂ` -/

theorem toComplex_gaussI : toComplex gaussI = Complex.I := by
  simp [toComplex]

/-- The value set `{0} ∪ {u (1 + i)^k : u⁴ = 1}` of `ℚ(i)` lies in
`{0} ∪ {u 2^(k/2) : u⁸ = 1}` in `ℂ`. -/
theorem IsGaussValue.complex {z : GaussianRat} (hz : IsGaussValue z) :
    IsEighthRootValue (toComplex z) := by
  rcases hz with rfl | ⟨u, k, hu, rfl⟩
  · exact Or.inl (map_zero _)
  right
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by
    have : Real.sqrt 2 ≠ 0 := by positivity
    exact_mod_cast this
  have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  let ζ : ℂ := (1 + Complex.I) / (Real.sqrt 2 : ℂ)
  have hζ2 : ζ ^ 2 = Complex.I := by
    simp only [ζ, div_pow, hs2]
    rw [add_sq, Complex.I_sq]
    ring
  refine ⟨toComplex u * ζ ^ k, k, ?_, ?_⟩
  · rw [mul_pow, ← pow_mul, show k * 8 = (2 * 4) * k by ring, pow_mul, pow_mul, hζ2,
      Complex.I_pow_four, one_pow, mul_one, show 8 = 4 * 2 from rfl, pow_mul, ← map_pow, hu,
      map_one, one_pow]
  · rw [map_mul, map_pow, map_add, map_one, toComplex_gaussI, mul_assoc, ← mul_pow]
    congr 2
    simp only [ζ]
    field_simp

end SymPlGH.Paper.OrderEight
