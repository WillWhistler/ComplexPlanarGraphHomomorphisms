module

public import SymPlGH.Paper.Section15BundlesLabelsActUnit
public import SymPlGH.Paper.Section15BundlesLabelsActGram

/-!
# Lemma 15.68: the action on the doubled wire from a map carried past a leg, for either leg

The action `υ_J` of the bundle of `J` on the doubled wire is read from the lift carried past the leg `Vᵛ` and cut at
the place; the action `υ_{J′}` of Lemma 15.17(a) is read in the same way from the lift carried past the leg `V`. Both
are instances of the following frame. Let `F : (𝒪 ⊗ T) ⊗ X → L ⊗ T` be a map, `T` a string of one leg, with Gram
`F F^* = Q ⊗ 1` for a cut `Q` of `𝒪 ⊗ T` whose entries add up over the lists to the identity of `T`, the coordinates
of `T` read through `e : Fin q ≃ T`. Then:

* `junctionBlockOf`: the blocks `N_(l, x)(c, i) = Σ_g F((g, c), x; l, i)` of `F` read by `𝟙^*` on the lists, and
  `sum_junctionBlockOf_gram`: `Σ_l N_(l, x) N_(l, x')^* = [x = x'] 1`;
* `pairActOf`: the action `υ(l)(c ⊗ m) = Σ_{g, c', x} F((g, c'), x; l, c) a(x)(c' ⊗ m)` of `F` on the doubled wire,
  `placeSlice_pairActOf_junction`: `υ_l = Σ_x a(x) (N_(l, x) ⊗ 1)`, and `pairActOf_gram`:
  `Σ_l υ_l υ_l^* = Σ_x a(x) a(x)^*`; `pairActOf_coisometry`: with `Σ_x a(x) a(x)^* = c` the action scaled by
  `c^{-1/2}` is a coisometry;
* `pairActOf_liftedVector`: if `F (u ⊗ 1) = (1 ⊗ v) Q`, then `Σ_l (u 𝟙)_l υ_l = Σ_x v_x a(x)`;
* `sum_adjRight_place`: the entries of the right action `r(p_c)` of a place on `𝒪 ⊗ T`, `T` either leg of the shore,
  add up over the lists to the identity of `T`.

Paper: Lemma 15.68; Lemma 15.17(a).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open SymPlGH.Evaluation.Odd.Codes (placeSlice)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Frame

variable {q : ℕ} {G : Type} [Fintype G] [DecidableEq G] {T : Type} [Fintype T] [DecidableEq T] (e : Fin q ≃ T)
  {Xo L : Type} [Fintype Xo] [DecidableEq Xo] [Fintype L] [DecidableEq L]

/-- **The blocks of a map carried past a leg, read by `𝟙^*` on the lists**: `N_(l, x)(c, i) = Σ_g F((g, c), x; l, i)`. -/
def junctionBlockOf (F : Matrix ((G × T) × Xo) (L × T) ℂ) (l : L) (x : Xo) :
    Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun c i => ∑ g : G, F ((g, (e c)), x) (l, (e i))

/-- **The action of a map carried past a leg on the doubled wire**: the object acts at the junction by `a` and the
lists are read by `𝟙^*`, `υ(l)(c ⊗ m) = Σ_{g, c', x} F((g, c'), x; l, c) a(x)(c' ⊗ m)`. -/
def pairActOf (F : Matrix ((G × T) × Xo) (L × T) ℂ)
    (a : Xo → Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) : Matrix (Fin q × Fin q) (L × (Fin q × Fin q)) ℂ :=
  Matrix.of fun o p => ∑ g, ∑ c : Fin q, ∑ x, F ((g, (e c)), x) (p.1, (e p.2.1)) * a x o (c, p.2.2)

variable (F : Matrix ((G × T) × Xo) (L × T) ℂ)
  {Q : Matrix (G × T) (G × T) ℂ}

/-- **The blocks are orthonormal over `L`** when `F F^* = Q ⊗ 1` and the entries of `Q` add up over the lists to the
identity: `Σ_l N_(l, x) N_(l, x')^* = [x = x'] 1`. -/
theorem sum_junctionBlockOf_gram (hF : F * Fᴴ = Q ⊗ₖ (1 : Matrix Xo Xo ℂ))
    (hQ : ∀ c h : Fin q, ∑ g : G, ∑ g₀ : G, Q (g, (e c)) (g₀, (e h)) = if h = c then 1 else 0) (x x' : Xo) :
    ∑ l, junctionBlockOf e F l x * (junctionBlockOf e F l x')ᴴ = if x = x' then 1 else 0 := by
  have hE : ∀ (g g' : G) (c c' : Fin q), ∑ l, ∑ i : Fin q, F ((g, (e c)), x) (l, (e i)) *
      star (F ((g', (e c')), x') (l, (e i))) =
      Q (g, (e c)) (g', (e c')) * (if x = x' then 1 else 0) := by
    intro g g' c c'
    have k := congrFun (congrFun hF ((g, (e c)), x)) ((g', (e c')), x')
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at k
    simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply] at k
    rw [← k]
    exact Finset.sum_congr rfl fun l _ => e.sum_comp fun p =>
      F ((g, (e c)), x) (l, p) * star (F ((g', (e c')), x') (l, p))
  ext c c'
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, junctionBlockOf, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum,
    Finset.sum_mul, Finset.mul_sum]
  calc ∑ l, ∑ i : Fin q, ∑ g' : G, ∑ g : G, F ((g, (e c)), x) (l, (e i)) *
        star (F ((g', (e c')), x') (l, (e i)))
      = ∑ g' : G, ∑ g : G, ∑ l, ∑ i : Fin q, F ((g, (e c)), x) (l, (e i)) *
        star (F ((g', (e c')), x') (l, (e i))) :=
        SymPlGH.Evaluation.Odd.Codes.sum_comm₄ _
    _ = ∑ g : G, ∑ g' : G, ∑ l, ∑ i : Fin q, F ((g, (e c)), x) (l, (e i)) *
        star (F ((g', (e c')), x') (l, (e i))) := Finset.sum_comm
    _ = (∑ g : G, ∑ g' : G, Q (g, (e c)) (g', (e c'))) * (if x = x' then 1 else 0) := by
        simp only [hE, Finset.sum_mul]
    _ = _ := by
        rw [hQ c c']
        by_cases hx : x = x'
        · rw [if_pos hx, if_pos hx, mul_one]
          by_cases hc : c = c'
          · subst hc
            rw [if_pos rfl, Matrix.one_apply_eq]
          · rw [if_neg (Ne.symm hc), Matrix.one_apply_ne hc]
        · rw [if_neg hx, if_neg hx, mul_zero, Matrix.zero_apply]

/-- **The slice of the action**: `υ_l = Σ_x a(x) (N_(l, x) ⊗ 1)`. -/
theorem placeSlice_pairActOf_junction (a : Xo → Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (l : L) :
    placeSlice (pairActOf e F a) l = ∑ x, a x * (junctionBlockOf e F l x ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) := by
  ext o i
  simp only [placeSlice, Matrix.submatrix_apply, id, pairActOf, Matrix.of_apply, Matrix.sum_apply,
    Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, junctionBlockOf,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
  calc ∑ g : G, ∑ c : Fin q, ∑ x, F ((g, (e c)), x) (l, (e i.1)) * a x o (c, i.2)
      = ∑ c : Fin q, ∑ x, ∑ g : G, F ((g, (e c)), x) (l, (e i.1)) * a x o (c, i.2) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ x, ∑ c : Fin q, ∑ g : G, a x o (c, i.2) * F ((g, (e c)), x) (l, (e i.1)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun c _ =>
          Finset.sum_congr rfl fun g _ => mul_comm _ _

/-- **The slices of the action have the Gram of the action of the object**: `Σ_l υ_l υ_l^* = Σ_x a(x) a(x)^*`. -/
theorem pairActOf_gram (hF : F * Fᴴ = Q ⊗ₖ (1 : Matrix Xo Xo ℂ))
    (hQ : ∀ c h : Fin q, ∑ g : G, ∑ g₀ : G, Q (g, (e c)) (g₀, (e h)) = if h = c then 1 else 0)
    (a : Xo → Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    ∑ l, placeSlice (pairActOf e F a) l * (placeSlice (pairActOf e F a) l)ᴴ = ∑ x, a x * (a x)ᴴ := by
  set N := junctionBlockOf e F with hN
  have hG := sum_junctionBlockOf_gram e F hF hQ
  calc ∑ l, placeSlice (pairActOf e F a) l * (placeSlice (pairActOf e F a) l)ᴴ
      = ∑ l, ∑ x, ∑ x', a x * ((N l x * (N l x')ᴴ) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) * (a x')ᴴ := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [placeSlice_pairActOf_junction, Matrix.conjTranspose_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          Matrix.mul_assoc, ← Matrix.mul_assoc (N l x ⊗ₖ _), ← Matrix.mul_kronecker_mul, Matrix.mul_one,
          ← Matrix.mul_assoc]
    _ = ∑ x, ∑ x', a x * ((∑ l, N l x * (N l x')ᴴ) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) * (a x')ᴴ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [SymPlGH.Evaluation.Odd.Codes.sum_kronecker_place, Matrix.mul_sum, Matrix.sum_mul]
    _ = ∑ x, a x * (a x)ᴴ := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single x]
        · rw [hG, if_pos rfl, Matrix.one_kronecker_one, Matrix.mul_one]
        · intro x' _ hx
          rw [hG, if_neg (Ne.symm hx), Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul]
        · simp

/-- **The scaled action is a coisometry** when the pairs have the Gram `c`: for `s` with `s⁻¹ s̄⁻¹ c = 1`,
`Σ_l (s⁻¹ υ)_l (s⁻¹ υ)_l^* = 1`. -/
theorem pairActOf_coisometry (hF : F * Fᴴ = Q ⊗ₖ (1 : Matrix Xo Xo ℂ))
    (hQ : ∀ c h : Fin q, ∑ g : G, ∑ g₀ : G, Q (g, (e c)) (g₀, (e h)) = if h = c then 1 else 0)
    (a : Xo → Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (c : ℂ) (hG : ∑ x, a x * (a x)ᴴ = c • 1) (s : ℂ)
    (hs : s⁻¹ * star s⁻¹ * c = 1) :
    ∑ l, placeSlice (s⁻¹ • pairActOf e F a) l * (placeSlice (s⁻¹ • pairActOf e F a) l)ᴴ = 1 := by
  calc ∑ l, placeSlice (s⁻¹ • pairActOf e F a) l * (placeSlice (s⁻¹ • pairActOf e F a) l)ᴴ
      = (s⁻¹ * star s⁻¹) • ∑ l, placeSlice (pairActOf e F a) l * (placeSlice (pairActOf e F a) l)ᴴ := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [placeSlice_smul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = 1 := by rw [pairActOf_gram e F hF hQ a, hG, smul_smul, hs, one_smul]

/-- **A lifted vector acts through the object**: if `F (u ⊗ 1) = (1 ⊗ v) Q`, with the entries of `Q` adding up over
the lists to the identity, then `Σ_l (u 𝟙)_l υ_l = Σ_x v_x a(x)`. -/
theorem pairActOf_liftedVector
    (hQ : ∀ c h : Fin q, ∑ g : G, ∑ g₀ : G, Q (g, (e c)) (g₀, (e h)) = if h = c then 1 else 0)
    {v : Xo → ℂ} {u : Matrix L G ℂ}
    (hL : F * (u ⊗ₖ (1 : Matrix (T) (T) ℂ)) =
      (Matrix.of fun (p : (G × T) × Xo) (h : G × T) =>
        (if p.1 = h then (1 : ℂ) else 0) * v p.2) * Q)
    (a : Xo → Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    ∑ l, (u *ᵥ fun _ => (1 : ℂ)) l • placeSlice (pairActOf e F a) l = ∑ x, v x • a x := by
  ext o i
  have e1 : ∀ (g : G) (c : Fin q) (x : Xo), ∑ l, (u *ᵥ fun _ => (1 : ℂ)) l *
      F ((g, (e c)), x) (l, (e i.1)) = ∑ g₀ : G, v x * Q (g, (e c)) (g₀, (e i.1)) := by
    intro g c x
    have k : ∀ g₀ : G, ∑ l, F ((g, (e c)), x) (l, (e i.1)) * u l g₀ =
        v x * Q (g, (e c)) (g₀, (e i.1)) := fun g₀ => by
      have k1 := congrFun (congrFun hL ((g, (e c)), x)) (g₀, (e i.1))
      rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type] at k1
      simp only [Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at k1
      rw [← k1]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
      exact ((Finset.sum_eq_single_of_mem (f := fun y : T =>
        if y = (e i.1) then F ((g, (e c)), x) (l, y) * u l g₀ else 0)
        (e i.1) (Finset.mem_univ _) (fun y _ hy => if_neg hy)).trans (if_pos rfl)).symm
    simp only [← k, Matrix.mulVec, dotProduct, mul_one, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun g₀ _ => Finset.sum_congr rfl fun l _ => by ring
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, placeSlice, Matrix.submatrix_apply, id,
    pairActOf, Matrix.of_apply, Finset.mul_sum]
  calc ∑ l, ∑ g, ∑ c, ∑ x, (u *ᵥ fun _ => (1 : ℂ)) l * (F ((g, (e c)), x) (l, (e i.1)) * a x o (c, i.2))
      = ∑ g, ∑ c, ∑ x, (∑ l, (u *ᵥ fun _ => (1 : ℂ)) l * F ((g, (e c)), x) (l, (e i.1))) *
          a x o (c, i.2) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ c : Fin q, ∑ g : G, ∑ x, ∑ g₀ : G, v x * Q (g, (e c)) (g₀, (e i.1)) * a x o (c, i.2) := by
        rw [Finset.sum_comm]
        simp only [e1, Finset.sum_mul]
    _ = ∑ c : Fin q, (∑ g : G, ∑ g₀ : G, Q (g, (e c)) (g₀, (e i.1))) * ∑ x, v x * a x o (c, i.2) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_mul, Finset.sum_comm]
        refine Finset.sum_congr rfl fun g₀ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ x, v x * a x o i := by
        simp only [hQ]
        rw [Finset.sum_eq_single i.1]
        · simp
        · intro c _ hc
          rw [if_neg (Ne.symm hc), zero_mul]
        · simp

end Frame

section Legs

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  {M : pair.ShoreMatrices C finite S.charts} {pc : CodeFamily.Tup (shoreFamily M) bundleSort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort

/-- **Cutting the junction by the place and reading the lists by `𝟙^*` is the identity of either leg**: the entries of
the right action `r(p_c)` of the place on `𝒪 ⊗ T`, `T = V` or `Vᵛ`, add up over the lists on both sides to the
identity of `T`, the passage of the lists through the leg being magic. -/
theorem sum_adjRight_place (hpc : IsPlace M bundleSort pc) (b : Bool) (c h : strType q [b]) :
    ∑ g : G, ∑ g₀ : G, adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [b]) pc (g, c) (g₀, h) =
      if h = c then 1 else 0 := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have e : ∀ g g₀ : G, adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [b]) pc (g, c) (g₀, h) =
      if g₀ = g then ∑ z, star ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier [b]) bundleSort
        (h, z) (g, c)) * pc z else 0 := fun g g₀ =>
    adjRight_bundle_apply hM _ pc g c g₀ h
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  have hrow : ∀ z, ∑ g : G, star ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier [b]) bundleSort
      (h, z) (g, c)) = if h = c then 1 else 0 := fun z => by
    rw [← star_sum, SymPlGH.Evaluation.Odd.Record.framePassage_rowSum]
    split_ifs <;> simp
  simp only [← Finset.sum_mul, hrow, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    sum_place_bundle hpc]

/-- The same, read on the coordinates of the leg. -/
theorem sum_adjRight_place_coords (hpc : IsPlace M bundleSort pc) (b : Bool) (c h : Fin q) :
    ∑ g : G, ∑ g₀ : G, adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [b]) pc
      (g, ((c, ()) : strType q [b])) (g₀, ((h, ()) : strType q [b])) = if h = c then 1 else 0 := by
  refine (sum_adjRight_place hpc b _ _).trans ?_
  by_cases hch : h = c
  · subst hch; rw [if_pos rfl]; exact if_pos rfl
  · rw [if_neg hch]
    exact if_neg (fun e => hch (congrArg Prod.fst e))

end Legs

end SymPlGH.Paper.Section15Steps
