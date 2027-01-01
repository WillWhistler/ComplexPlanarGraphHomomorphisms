module

public import SymPlGH.Bridge.Boolean.BooleanFullPhaseEliminationValue
public import SymPlGH.Paper.RealHadamard.ZModTwo

@[expose] public section

noncomputable section

/-!
# Quadratic sums over `𝔽₂` by pair completion

A function `φ` on an affine space `s₀ + W` over `𝔽₂` whose third differences
vanish at `s₀` has degree at most two there. Its polar form
`C(x, y) = φ(s₀+x+y) + φ(s₀+x) + φ(s₀+y) + φ(s₀)` is bilinear on `W`, and
`x ↦ 2(φ(s₀+x) - φ(s₀))` is a mod-four quadratic phase with polar form `2C`. The
sum of `(-1)^φ` over `s₀ + W` is then evaluated by the library's elimination of
Boolean quadratic sums (the pair completion of Section 49:
replace a mixed pair `uv + uL + vM + P` by `(u+M)(v+L) + P + LM`), from the table of
`C` and of the unary phases on a basis of `W`.
-/

namespace SymPlGH.Paper.RealHadamard

open SymPlGH.Core SymPlGH.Complexity.Structured SymPlGH.Bridge
open LinearMap (BilinForm)

/-- The sign `(-1)^z` of a bit, in any ring. -/
def bitSign (K : Type) [CommRing K] (z : ZMod 2) : K := if z = 0 then 1 else -1

theorem bitSign_zero (K : Type) [CommRing K] : bitSign K 0 = 1 := by simp [bitSign]

theorem bitSign_one (K : Type) [CommRing K] : bitSign K 1 = -1 := by simp [bitSign]

theorem bitSign_add (K : Type) [CommRing K] (a b : ZMod 2) :
    bitSign K (a + b) = bitSign K a * bitSign K b := by
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
    simp [bitSign_zero, bitSign_one, zmod_two_one_add_one]

theorem bitSign_mul_self (K : Type) [CommRing K] (a : ZMod 2) : bitSign K a * bitSign K a = 1 := by
  rw [← bitSign_add]
  rcases zmod_two_cases a with rfl | rfl
  · simp [bitSign_zero]
  · rw [zmod_two_one_add_one, bitSign_zero]

theorem fourthPhase_evenLift {K : Type} [CommRing K] (ι : K) (hι : ι ^ 2 = -1) (z : ZMod 2) :
    fourthPhase ι (evenLift z) = bitSign K z := by
  rcases zmod_two_cases z with rfl | rfl
  · simp [fourthPhase, bitSign_zero]
  · rw [evenLift_one, bitSign_one, fourthPhase, show (2 : ZMod 4).val = 2 from rfl, hι]

theorem sum_zmod_two {R : Type} [AddCommMonoid R] (g : ZMod 2 → R) : ∑ a, g a = g 0 + g 1 :=
  Fin.sum_univ_two g

variable {M : Type} [AddCommGroup M] [Module (ZMod 2) M]

/-- The polar form of `φ` at the base point `s₀`. -/
def polarForm (φ : M → ZMod 2) (s₀ x y : M) : ZMod 2 :=
  φ (s₀ + x + y) + φ (s₀ + x) + φ (s₀ + y) + φ s₀

/-- The third differences of `φ` at `s₀` in directions from `W` vanish. -/
def ThirdDifferencesVanish (φ : M → ZMod 2) (s₀ : M) (W : Submodule (ZMod 2) M) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W,
    ∑ a : ZMod 2, ∑ b : ZMod 2, ∑ c : ZMod 2, φ (s₀ + a • x + b • y + c • z) = 0

theorem polar_aux : ∀ p₀ py px' px'y px pxy pxx' pxx'y : ZMod 2,
    p₀ + py + (px' + px'y) + (px + pxy + (pxx' + pxx'y)) = 0 →
      pxx'y + pxx' + py + p₀ = (pxy + px + py + p₀) + (px'y + px' + py + p₀) := by
  decide

theorem polarForm_add_left {φ : M → ZMod 2} {s₀ : M} {W : Submodule (ZMod 2) M}
    (h : ThirdDifferencesVanish φ s₀ W) {x x' y : M} (hx : x ∈ W) (hx' : x' ∈ W) (hy : y ∈ W) :
    polarForm φ s₀ (x + x') y = polarForm φ s₀ x y + polarForm φ s₀ x' y := by
  have key := h x hx x' hx' y hy
  simp only [sum_zmod_two, zero_smul, one_smul, add_zero] at key
  unfold polarForm
  rw [show s₀ + (x + x') = s₀ + x + x' from (add_assoc _ _ _).symm]
  exact polar_aux (φ s₀) (φ (s₀ + y)) (φ (s₀ + x')) (φ (s₀ + x' + y)) (φ (s₀ + x))
    (φ (s₀ + x + y)) (φ (s₀ + x + x')) (φ (s₀ + x + x' + y)) key

omit [Module (ZMod 2) M] in
theorem polarForm_comm (φ : M → ZMod 2) (s₀ x y : M) :
    polarForm φ s₀ x y = polarForm φ s₀ y x := by
  unfold polarForm
  rw [add_right_comm s₀ x y]
  ring

omit [Module (ZMod 2) M] in
theorem polarForm_zero_left (φ : M → ZMod 2) (s₀ y : M) : polarForm φ s₀ 0 y = 0 := by
  unfold polarForm
  simp only [add_zero]
  generalize φ (s₀ + y) = a
  generalize φ s₀ = b
  revert a b; decide

theorem polarForm_smul_left {φ : M → ZMod 2} {s₀ : M} (c : ZMod 2) (x y : M) :
    polarForm φ s₀ (c • x) y = c * polarForm φ s₀ x y := by
  rcases zmod_two_cases c with rfl | rfl
  · rw [zero_smul, polarForm_zero_left, zero_mul]
  · rw [one_smul, one_mul]

/-- The polar form as a bilinear form on the direction space. -/
def polarBilin {φ : M → ZMod 2} {s₀ : M} {W : Submodule (ZMod 2) M}
    (h : ThirdDifferencesVanish φ s₀ W) : BilinForm (ZMod 2) W :=
  AddMonoidHom.toZModLinearMap 2
    { toFun := fun x => AddMonoidHom.toZModLinearMap 2
        { toFun := fun y => polarForm φ s₀ x y
          map_zero' := by
            show polarForm φ s₀ x ((0 : W) : M) = 0
            rw [Submodule.coe_zero, polarForm_comm, polarForm_zero_left]
          map_add' := fun y y' => by
            show polarForm φ s₀ x ((y + y' : W) : M) = polarForm φ s₀ x y + polarForm φ s₀ x y'
            rw [Submodule.coe_add, polarForm_comm, polarForm_add_left h y.2 y'.2 x.2,
              polarForm_comm φ s₀ y, polarForm_comm φ s₀ y'] }
      map_zero' := LinearMap.ext fun y => by
        show polarForm φ s₀ ((0 : W) : M) y = 0
        rw [Submodule.coe_zero, polarForm_zero_left]
      map_add' := fun x x' => LinearMap.ext fun y => by
        show polarForm φ s₀ ((x + x' : W) : M) y = polarForm φ s₀ x y + polarForm φ s₀ x' y
        rw [Submodule.coe_add]
        exact polarForm_add_left h x.2 x'.2 y.2 }

/-- The mod-four quadratic phase `x ↦ 2(φ(s₀+x) - φ(s₀))` on the direction space. -/
def phaseQuadratic {φ : M → ZMod 2} {s₀ : M} {W : Submodule (ZMod 2) M}
    (h : ThirdDifferencesVanish φ s₀ W) : BooleanModFourQuadratic (polarBilin h) where
  toFun x := evenLift (φ (s₀ + x) + φ s₀)
  polar x y := by
    rw [← evenLift_add, ← evenLift_add]
    congr 1
    change _ = _ + _ + (φ (s₀ + x + y) + φ (s₀ + x) + φ (s₀ + y) + φ s₀)
    simp only [Submodule.coe_add, ← add_assoc]
    generalize φ (s₀ + x + y) = a
    generalize φ (s₀ + x) = b
    generalize φ (s₀ + y) = c
    generalize φ s₀ = d
    revert a b c d; decide

/-- The table of the polar form on a family of directions. -/
def polarMatrix (φ : M → ZMod 2) (s₀ : M) {n : ℕ} (b : Fin n → M) : Fin n → Fin n → Bool :=
  fun i j => decide (polarForm φ s₀ (b i) (b j) = 1)

/-- The unary phases `2(φ(s₀+bᵢ) - φ(s₀))` on a family of directions. -/
def phaseRow (φ : M → ZMod 2) (s₀ : M) {n : ℕ} (b : Fin n → M) : Fin n → Fin 4 :=
  fun i => ⟨(evenLift (φ (s₀ + b i) + φ s₀)).val, ZMod.val_lt _⟩

theorem boolToF2_decide (p : ZMod 2) : boolToF2 (decide (p = 1)) = p := by
  fin_cases p <;> rfl

/-- **Quadratic sums over `𝔽₂`.** If the third differences of `φ` vanish at `s₀`
in directions from `W`, then for any basis `b` of `W` the sum of `(-1)^φ` over
`s₀ + W` is `(-1)^φ(s₀)` times the value of the pair-completion elimination of the
table of the polar form and the unary phases on `b`. -/
theorem sum_bitSign_eq_gaussianPair {K : Type} [CommRing K] (ι : K) (hι : ι ^ 2 = -1)
    {W : Submodule (ZMod 2) M} [Fintype W] {φ : M → ZMod 2} {s₀ : M}
    (h : ThirdDifferencesVanish φ s₀ W) {n : ℕ} (b : Module.Basis (Fin n) (ZMod 2) W) :
    ∑ x : W, bitSign K (φ (s₀ + x)) =
      bitSign K (φ s₀) * gaussianPairValue ι (booleanFullPhaseGaussianPair
        (booleanMatrixOfFn (polarMatrix φ s₀ fun i => (b i : M)),
          List.ofFn (phaseRow φ s₀ fun i => (b i : M)))) := by
  classical
  have hval := BooleanModFourQuadratic.gaussianPair_value_ofFn (phaseQuadratic h) ι hι
    (fun i => b i) (polarMatrix φ s₀ fun i => (b i : M)) (phaseRow φ s₀ fun i => (b i : M))
    (fun i j => by exact boolToF2_decide _) (fun i => by
      show (((evenLift (φ (s₀ + (b i : M)) + φ s₀)).val : ℕ) : ZMod 4) = _
      exact ZMod.natCast_zmod_val _)
  rw [← hval]
  unfold BooleanModFourQuadratic.coordinateValue
  rw [Finset.mul_sum]
  let e : (Fin n → Bool) ≃ W :=
    (Equiv.arrowCongr (Equiv.refl _)
      { toFun := boolToF2, invFun := fun z => decide (z = 1),
        left_inv := fun x => by cases x <;> rfl,
        right_inv := fun z => boolToF2_decide z }).trans b.equivFun.symm
  refine (Fintype.sum_equiv e _ _ fun bits => ?_).symm
  have he : (e bits : M) = ((∑ i, boolToF2 (bits i) • b i : W) : M) := by
    simp [e, Module.Basis.equivFun_symm_apply]
  change _ * fourthPhase ι (evenLift (φ (s₀ + _) + φ s₀)) = _
  rw [fourthPhase_evenLift ι hι, bitSign_add, ← mul_assoc, mul_comm (bitSign K (φ s₀)),
    mul_assoc, bitSign_mul_self, mul_one, he]
