module

public import SymPlGH.Hardness.Sorted.CyclesUndo
public import SymPlGH.Hardness.Sorted.CyclesSlices

/-!
# The function of four bit vectors of the crossing test (Lemma 32.5)

For couplings `κ₁, …, κ_e` let `T` be the Ising product on `𝔽₂ᵉ` and `T²` its matrix square, and
let `f(s₁, s₂, s₃, s₄) = T²(s₁, s₃) T²(s₂, s₄) T(s₁, s₂) T(s₂, s₃) T(s₃, s₄) T(s₄, s₁)`
(equation (32.f)). The function `f` is a product over the bits of the function `f_ι` of four bits
built from `Ising(κ_ι)` (`fCube_eq_prod`), so its Walsh transform is the product of the Walsh
transforms `ψ_ι` of the `f_ι` (`walshL_fTensor`). The four-leg expression of `ψ_ι` is
`32 κ⁴ (1 - κ²)⁴` (equation (32.fourleg), `fourLeg_psi`), which is not zero for `0 < κ < 1`.
Hence `f` is not a tied product of transformed matchgates over any partition of the bits
(`not_prodMG_fTensor`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.CrossingTestPrinted

open PlanarHom.Boolean (Cube W tensor)
open SymPlGH.Hardness.Sorted.Cycles
open SymPlGH.Bridge (CaiFuMatchgateIdentities)
open scoped BigOperators symmDiff

set_option backward.isDefEq.respectTransparency false

/-! ### The functions -/

/-- The matrix square of the Ising matrix of one bit. -/
def W2 (κ : ℝ) (x y : Bool) : ℝ := ∑ z : Bool, W κ x z * W κ z y

theorem W2_eq (κ : ℝ) (x y : Bool) : W2 κ x y = if x = y then 1 + κ ^ 2 else 2 * κ := by
  cases x <;> cases y <;> simp [W2, W] <;> ring

/-- The function of four bits of one coupling (equation (32.f) with `Ising(κ)`). -/
def fOneBit (κ : ℝ) (x : Fin 4 → Bool) : ℝ :=
  W2 κ (x 0) (x 2) * W2 κ (x 1) (x 3) * W κ (x 0) (x 1) * W κ (x 1) (x 2) * W κ (x 2) (x 3) *
    W κ (x 3) (x 0)

/-- The matrix square of the Ising product. -/
def T2 {e : ℕ} (κ : Fin e → ℝ) (x y : Cube e) : ℝ := ∑ z : Cube e, tensor κ x z * tensor κ z y

/-- **The function of four bit vectors** (equation (32.f)). -/
def fCube {e : ℕ} (κ : Fin e → ℝ) (s : Fin 4 → Cube e) : ℝ :=
  T2 κ (s 0) (s 2) * T2 κ (s 1) (s 3) * tensor κ (s 0) (s 1) * tensor κ (s 1) (s 2) *
    tensor κ (s 2) (s 3) * tensor κ (s 3) (s 0)

/-- The function `f` as a tensor on lists of bit vectors. -/
def fTensor {e : ℕ} (κ : Fin e → ℝ) : SymPlGH.Hardness.Sorted.Cycles.Tensor e := fun l =>
  if l.length = 4 then ((fCube κ fun j => l.getD j cube0 : ℝ) : ℂ) else 0

/-- The matrix square of an Ising product is the product of the squares of its factors. -/
theorem T2_eq_prod {e : ℕ} (κ : Fin e → ℝ) (x y : Cube e) :
    T2 κ x y = ∏ i, W2 (κ i) (x i) (y i) := by
  unfold T2 W2 tensor
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.prod_mul_distrib]

/-- **`f` is a product over the bits** of the functions `f_ι`. -/
theorem fCube_eq_prod {e : ℕ} (κ : Fin e → ℝ) (s : Fin 4 → Cube e) :
    fCube κ s = ∏ i, fOneBit (κ i) (fun j => s j i) := by
  unfold fCube fOneBit
  simp only [T2_eq_prod, tensor, Finset.prod_mul_distrib]

/-! ### The Walsh transform -/

/-- The Walsh transform of `f_ι` at the set `A` of legs. -/
def psiOneBit (κ : ℝ) (A : Finset (Fin 4)) : ℝ :=
  ∑ y : Fin 4 → Bool, fOneBit κ y * ∏ j, (if y j = true ∧ j ∈ A then -1 else 1)

theorem booleanCharacter_eq {e : ℕ} (a x : Cube e) :
    (SymPlGH.Core.booleanCharacter a x : ℂ) =
      ∏ i, (if x i = true then (if a i = true then -1 else 1) else 1) := rfl

/-- **The Walsh transform of `f` is the product of the `ψ_ι`** at the sets of legs whose label has
the bit `ι`. -/
theorem walsh_fTensor {e : ℕ} (κ : Fin e → ℝ) (a : Fin 4 → Cube e) :
    walsh 4 (fTensor κ) a =
      ∏ i, ((psiOneBit (κ i) (Finset.univ.filter fun j => a j i = true) : ℝ) : ℂ) := by
  unfold walsh
  have hval : ∀ x : Fin 4 → Cube e, fTensor κ (List.ofFn x) = ((fCube κ x : ℝ) : ℂ) := by
    intro x
    unfold fTensor
    rw [if_pos (List.length_ofFn)]
    congr 3
    funext j
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp
  have hterm : ∀ x : Fin 4 → Cube e,
      fTensor κ (List.ofFn x) * ∏ j, (SymPlGH.Core.booleanCharacter (a j) (x j) : ℂ) =
        ∏ i, ((((fOneBit (κ i) (fun j => x j i)) : ℝ) : ℂ) *
          ∏ j, (if x j i = true then (if a j i = true then (-1 : ℂ) else 1) else 1)) := by
    intro x
    rw [hval x, fCube_eq_prod]
    simp only [booleanCharacter_eq]
    rw [Complex.ofReal_prod, Finset.prod_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j i => (if x j i = true then (if a j i = true then (-1 : ℂ) else 1) else 1)),
      ← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl (fun x _ => hterm x)]
  have hpsi : ∀ i, ((psiOneBit (κ i) (Finset.univ.filter fun j => a j i = true) : ℝ) : ℂ) =
      ∑ z : Fin 4 → Bool, ((((fOneBit (κ i) z)) : ℝ) : ℂ) *
        ∏ j, (if z j = true then (if a j i = true then (-1 : ℂ) else 1) else 1) := by
    intro i
    unfold psiOneBit
    push_cast
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hz : z j = true <;> by_cases ha : a j i = true <;> simp [hz, ha]
  simp only [hpsi]
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.piComm fun (_ : Fin 4) (_ : Fin e) => Bool) _ _ (fun x => rfl)

/-- The sets of legs of a list of labels. -/
theorem colSet_ofFn_four {e : ℕ} (a : Fin 4 → Cube e) (i : Fin e) :
    colSet 4 (List.ofFn a) i = Finset.univ.filter fun j => a j i = true := by
  ext j
  simp only [colSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp

/-- The list form of `walsh_fTensor`, with the sets of legs `colSet`. -/
theorem walshL_fTensor {e : ℕ} (κ : Fin e → ℝ) (a : Fin 4 → Cube e) :
    walshL (List.ofFn a) (fTensor κ) =
      ∏ i, ((psiOneBit (κ i) (colSet 4 (List.ofFn a) i) : ℝ) : ℂ) := by
  rw [walshL_ofFn, walsh_fTensor]
  simp only [colSet_ofFn_four]

/-! ### The four-leg expression -/

/-- The four-leg expression of a function on the subsets of four legs (the left side of
equation (27.four)). -/
def fourLeg {K : Type} [Field K] (t : Finset (Fin 4) → K) : K :=
  t ∅ * t Finset.univ - t {0, 1} * t {2, 3} + t {0, 2} * t {1, 3} - t {0, 3} * t {1, 2}

/-- The matchgate identities give the vanishing of the four-leg expression. -/
theorem fourLeg_eq_zero {K : Type} [Field K] (t : Finset (Fin 4) → K)
    (h : CaiFuMatchgateIdentities t) : fourLeg t = 0 := by
  have hh := h {0} {1, 2, 3}
  have hΔ : ({0} : Finset (Fin 4)) ∆ {1, 2, 3} = Finset.univ := by decide
  rw [hΔ, Fin.sum_univ_four] at hh
  have e0 : ({0} : Finset (Fin 4)) ∆ {0} = ∅ := by decide
  have e1 : ({0} : Finset (Fin 4)) ∆ {1} = {0, 1} := by decide
  have e2 : ({0} : Finset (Fin 4)) ∆ {2} = {0, 2} := by decide
  have e3 : ({0} : Finset (Fin 4)) ∆ {3} = {0, 3} := by decide
  have g0 : ({1, 2, 3} : Finset (Fin 4)) ∆ {0} = Finset.univ := by decide
  have g1 : ({1, 2, 3} : Finset (Fin 4)) ∆ {1} = {2, 3} := by decide
  have g2 : ({1, 2, 3} : Finset (Fin 4)) ∆ {2} = {1, 3} := by decide
  have g3 : ({1, 2, 3} : Finset (Fin 4)) ∆ {3} = {1, 2} := by decide
  have c0 : ((Finset.univ : Finset (Fin 4)).filter (· < 0)).card = 0 := by decide
  have c1 : ((Finset.univ : Finset (Fin 4)).filter (· < 1)).card = 1 := by decide
  have c2 : ((Finset.univ : Finset (Fin 4)).filter (· < 2)).card = 2 := by decide
  have c3 : ((Finset.univ : Finset (Fin 4)).filter (· < 3)).card = 3 := by decide
  rw [e0, e1, e2, e3, g0, g1, g2, g3, c0, c1, c2, c3] at hh
  unfold fourLeg
  linear_combination hh

/-- A sum over the functions on four points, as four sums. -/
theorem sum_fin4 {β : Type} [AddCommMonoid β] (g : (Fin 4 → Bool) → β) :
    ∑ y, g y = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, g ![a, b, c, d] := by
  have step : ∀ {n : ℕ} (F : (Fin (n + 1) → Bool) → β),
      ∑ z, F z = ∑ w : Bool, ∑ t : Fin n → Bool, F (Fin.cons w t) := by
    intro n F
    rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
    rfl
  rw [step]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [step]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [step]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [step]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_unique]
  exact congrArg g (by funext i; fin_cases i <;> rfl)

/-- **Equation (32.fourleg)**: the four-leg expression of `ψ` is `32 κ⁴ (1 - κ²)⁴`. -/
theorem fourLeg_psi (κ : ℝ) : fourLeg (psiOneBit κ) = 32 * κ ^ 4 * (1 - κ ^ 2) ^ 4 := by
  unfold fourLeg psiOneBit
  simp only [sum_fin4, Fintype.sum_bool, fOneBit, W2_eq, W, Fin.prod_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
    Finset.mem_univ]
  norm_num
  ring

/-- The four-leg expression of `ψ` is not zero for `0 < κ < 1`. -/
theorem fourLeg_psi_ne_zero {κ : ℝ} (h0 : 0 < κ) (h1 : κ < 1) : fourLeg (psiOneBit κ) ≠ 0 := by
  rw [fourLeg_psi]
  have : 0 < 1 - κ ^ 2 := by nlinarith
  positivity

/-- The values of `f_ι` are positive for `κ > 0`. -/
theorem fOneBit_pos {κ : ℝ} (h0 : 0 < κ) (x : Fin 4 → Bool) : 0 < fOneBit κ x := by
  unfold fOneBit
  have hW : ∀ a b, 0 < W κ a b := fun a b => by unfold W; split_ifs <;> linarith
  have hW2 : ∀ a b, 0 < W2 κ a b := fun a b => by rw [W2_eq]; split_ifs <;> positivity
  have := hW2 (x 0) (x 2); have := hW2 (x 1) (x 3)
  have := hW (x 0) (x 1); have := hW (x 1) (x 2); have := hW (x 2) (x 3); have := hW (x 3) (x 0)
  positivity

/-- `ψ(∅)`, the sum of the values of `f_ι`, is positive. -/
theorem psiOneBit_empty_pos {κ : ℝ} (h0 : 0 < κ) : 0 < psiOneBit κ ∅ := by
  unfold psiOneBit
  simp only [Finset.notMem_empty, and_false, ite_false, Finset.prod_const_one, mul_one]
  exact Finset.sum_pos (fun x _ => fOneBit_pos h0 x) Finset.univ_nonempty

/-! ### `f` is not a tied product of transformed matchgates -/

/-- The labels with the bit `i₀` exactly at the legs of `A`. -/
def labelsAt {e : ℕ} (i₀ : Fin e) (A : Finset (Fin 4)) : Fin 4 → Cube e :=
  fun j i => decide (i = i₀ ∧ j ∈ A)

theorem colSet_labelsAt {e : ℕ} (i₀ : Fin e) (A : Finset (Fin 4)) (i : Fin e) :
    colSet 4 (List.ofFn (labelsAt i₀ A)) i = if i = i₀ then A else ∅ := by
  ext j
  simp only [colSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  by_cases h : i = i₀ <;> simp [labelsAt, h]

/-- **`f` is not a tied product of transformed matchgates** (Lemma 32.5): for `e ≥ 1` and couplings
strictly between `0` and `1`, for no grouping of the bits is the Walsh transform of `f` a product
of functions satisfying the matchgate identities. -/
theorem not_prodMG_fTensor {e : ℕ} {G : Type} (he : 0 < e) (κ : Fin e → ℝ)
    (hκ : ∀ i, 0 < κ i ∧ κ i < 1) (grp : Fin e → G) :
    ¬ ProdMG grp 4 (fun as => walshL as (fTensor κ)) := by
  rintro ⟨c, ψ', hmg, hc⟩
  classical
  let i₀ : Fin e := ⟨0, he⟩
  let R : ℂ := ∏ i ∈ Finset.univ.erase i₀, ((psiOneBit (κ i) ∅ : ℝ) : ℂ)
  let R' : ℂ := c * ∏ i ∈ Finset.univ.erase i₀, ψ' (grp i) ∅
  have hR : R ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    exact_mod_cast (psiOneBit_empty_pos (hκ i).1).ne'
  have key : ∀ A : Finset (Fin 4), ((psiOneBit (κ i₀) A : ℝ) : ℂ) * R = ψ' (grp i₀) A * R' := by
    intro A
    have h1 := hc (List.ofFn (labelsAt i₀ A)) (List.length_ofFn)
    dsimp only at h1
    rw [walshL_fTensor] at h1
    simp only [colSet_labelsAt] at h1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)] at h1
    simp only [if_pos rfl, ↓reduceIte] at h1
    have e1 : ∏ i ∈ Finset.univ.erase i₀, ((psiOneBit (κ i) (if i = i₀ then A else ∅) : ℝ) : ℂ) = R :=
      Finset.prod_congr rfl fun i hi => by rw [if_neg (Finset.ne_of_mem_erase hi)]
    have e2 : ∏ i ∈ Finset.univ.erase i₀, ψ' (grp i) (if i = i₀ then A else ∅) =
        ∏ i ∈ Finset.univ.erase i₀, ψ' (grp i) ∅ :=
      Finset.prod_congr rfl fun i hi => by rw [if_neg (Finset.ne_of_mem_erase hi)]
    rw [e1, e2] at h1
    rw [h1]
    ring
  have hscale : ∀ A, ((psiOneBit (κ i₀) A : ℝ) : ℂ) = R' / R * ψ' (grp i₀) A := by
    intro A
    have := key A
    field_simp
    linear_combination this
  have h0 := fourLeg_eq_zero (ψ' (grp i₀)) (hmg (grp i₀))
  have hreal : ((fourLeg (psiOneBit (κ i₀)) : ℝ) : ℂ) = (R' / R) ^ 2 * fourLeg (ψ' (grp i₀)) := by
    unfold fourLeg
    push_cast
    simp only [hscale]
    ring
  rw [h0, mul_zero] at hreal
  exact fourLeg_psi_ne_zero (hκ i₀).1 (hκ i₀).2 (by exact_mod_cast hreal)

end SymPlGH.Paper.CrossingTestPrinted
