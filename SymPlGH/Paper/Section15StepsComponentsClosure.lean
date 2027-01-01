module

public import SymPlGH.Paper.Section15StepsComponentsUnit

/-!
# Lemma 15.28(v): closures are scalars on the components of the unit

Let `D` be a wire that the list wire passes, whose cup the passage of `N` through `D ⊗ D` carries
across (`CupPassesNum`), and `T` a map of `N ⊗ D` that commutes with both actions.

* `closure_central`: **the closure** `cl(T) = (1 ⊗ Ω^*)(T ⊗ 1)(1 ⊗ Ω)` (`clo`) is the
  multiplication by a central element `z = cl(T) 1` of `N`, and **(15.closure)**
  `tr(T l(k)) = τ(k cl(T))` for every central `k` (Lemma 13.24 over an algebra of numberings).
* `closure_balanced`: if a further wire `X` is carried across the closed diagram, that is, the
  passage of `N ⊗ D` through `X` (the passage `c` of `D` through `X` followed by that of `N`) carries
  `T` across, and the passage of `D ⊗ D` through `X` (`c` and the passage `c₂` through the second
  copy) carries the cup and its adjoint across, then `l(cl T) = r(cl T)` on `N ⊗ X`.
* `closure_scalar`: **Lemma 15.28(v)**: if every wire of the family is carried across in this way,
  the closure of `T` is a scalar on every component of the unit:
  `cl(T) o = a o` and `tr(T l(o)) = a τ(o)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.StepsNumberedAlgebra
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {K : Type} [Fintype K] [DecidableEq K] (A : NumAlg K)
  {ι : Type} {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] {W : NumWires A ι X J}
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-! ### The closure of a map of `N ⊗ D` -/

/-- **The closure** `cl(T) = (1 ⊗ Ω^*)(T ⊗ 1)(1 ⊗ Ω)` of a map `T` of `N ⊗ D`, `Ω = ∑_b e_b ⊗ e_b` the
cup of `D`: `cl(T) = ∑_b (1 ⊗ e_b^*) T (1 ⊗ e_b)`. -/
def clo (T : Matrix (K × Y) (K × Y) ℂ) : Matrix K K ℂ := Matrix.of fun a b => ∑ y, T (a, y) (b, y)

/-- **The passage of `N` through `D ⊗ D` carries the cup of `D` and its adjoint across**: the inverse
passage through `D ⊗ D`, one factor after the other, carries `Ω ⊗ η` to `η ⊗ Ω` and
`(1 ⊗ Ω^*) P^{-1} = Ω^* ⊗ 1`, for `η ∈ N`. -/
def CupPassesNum (Pn : Matrix (Y × K) (K × Y) ℂ) : Prop :=
  (∀ t b y₁ y₂, ∑ y, ∑ h, Pnᴴ (t, y₁) (y, h) * Pnᴴ (h, y₂) (y, b) = if y₁ = y₂ then A.O t b else 0) ∧
  (∀ t b y₁ y₂, ∑ y, ∑ h, Pnᴴ (t, y) (y₁, h) * Pnᴴ (h, y) (y₂, b) = if y₁ = y₂ then A.O t b else 0)

theorem clo_mul_kron (T : Matrix (K × Y) (K × Y) ℂ) (V : Matrix K K ℂ) :
    clo (T * (V ⊗ₖ (1 : Matrix Y Y ℂ))) = clo T * V ∧ clo ((V ⊗ₖ (1 : Matrix Y Y ℂ)) * T) = V * clo T := by
  constructor
  · ext a b
    simp only [clo, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.sum_mul]
    rw [Finset.sum_comm]
  · ext a b
    simp only [clo, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.mul_sum]
    rw [Finset.sum_comm]

theorem trace_clo (T : Matrix (K × Y) (K × Y) ℂ) : (clo T).trace = T.trace := by
  simp [clo, Matrix.trace, Fintype.sum_prod_type]

theorem clo_eq_sum_blk (T : Matrix (K × Y) (K × Y) ℂ) :
    clo T = ∑ a, Matrix.of fun p q => T (p, a) (q, a) := by
  ext k' k
  simp [clo, Matrix.sum_apply]

theorem numRightMulM_add (w w' : K → ℂ) : rightMulM A.m (w + w') = rightMulM A.m w + rightMulM A.m w' := by
  ext a b; simp [rightMulM, mul_add, Finset.sum_add_distrib]

theorem numRightMulM_zero : rightMulM A.m (0 : K → ℂ) = 0 := by
  ext a b; simp [rightMulM]

theorem numRightMulM_sum {κ : Type} (s : Finset κ) (f : κ → K → ℂ) :
    rightMulM A.m (∑ i ∈ s, f i) = ∑ i ∈ s, rightMulM A.m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [numRightMulM_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, numRightMulM_add, ih]

theorem numRightMulM_ite (p : Prop) [Decidable p] (w : K → ℂ) :
    rightMulM A.m (if p then w else 0) = if p then rightMulM A.m w else 0 := by
  split_ifs
  · rfl
  · exact numRightMulM_zero A

theorem listPv_inN (Pn : Matrix (Y × K) (K × Y) ℂ) (reg : Pn * (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) = Pn)
    (a y : Y) (w : K → ℂ) : A.InNum (listPv Pn a y w) := by
  have regH : (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) * Pnᴴ = Pnᴴ := by
    have h := congrArg Matrix.conjTranspose reg
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, A.O_adj,
      Matrix.conjTranspose_one] at h
  funext t
  simp only [Matrix.mulVec, dotProduct, listPv, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  have e := congrFun (congrFun regH (t, a)) (y, h)
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
  rw [← e, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single a]
  · simp only [kroneckerMap_apply, Matrix.one_apply, ite_true, mul_one]; ring
  · intro c _ hc; simp [Ne.symm hc]
  · simp

/-- The cup relations, read on vectors of `N`. -/
theorem cup_listPv {Pn : Matrix (Y × K) (K × Y) ℂ} (hcup : CupPassesNum A Pn) {w : K → ℂ} (hw : A.InNum w)
    (y₁ y₂ : Y) :
    ∑ y, listPv Pn y₁ y (listPv Pn y₂ y w) = (if y₁ = y₂ then w else 0) ∧
      ∑ y, listPv Pn y y₁ (listPv Pn y y₂ w) = (if y₁ = y₂ then w else 0) := by
  have hw' := fun b => congrFun hw b
  simp only [Matrix.mulVec, dotProduct] at hw'
  constructor
  · funext t
    rw [Finset.sum_apply]
    simp only [listPv, Finset.mul_sum]
    have e : ∀ y, ∑ h, ∑ b, Pnᴴ (t, y₁) (y, h) * (Pnᴴ (h, y₂) (y, b) * w b) =
        ∑ b, (∑ h, Pnᴴ (t, y₁) (y, h) * Pnᴴ (h, y₂) (y, b)) * w b := by
      intro y; rw [Finset.sum_comm]; simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [e]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hcup.1]
    by_cases h : y₁ = y₂
    · simp [h, ← hw' t]
    · simp [h]
  · funext t
    rw [Finset.sum_apply]
    simp only [listPv, Finset.mul_sum]
    have e : ∀ y, ∑ h, ∑ b, Pnᴴ (t, y) (y₁, h) * (Pnᴴ (h, y) (y₂, b) * w b) =
        ∑ b, (∑ h, Pnᴴ (t, y) (y₁, h) * Pnᴴ (h, y) (y₂, b)) * w b := by
      intro y; rw [Finset.sum_comm]; simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [e]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hcup.2]
    by_cases h : y₁ = y₂
    · simp [h, ← hw' t]
    · simp [h]

/-- **The closure commutes with the right multiplications**: the cup of `D` and its adjoint are carried
across by the passage of `N`. -/
theorem clo_rightMulM {Pn : Matrix (Y × K) (K × Y) ℂ} (reg : Pn * (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) = Pn)
    (hcup : CupPassesNum A Pn) (T : Matrix (K × Y) (K × Y) ℂ) (hT : A.Commutes Pn Pn T)
    {w : K → ℂ} (hw : A.InNum w) :
    clo T * rightMulM A.m w = rightMulM A.m w * clo T := by
  have star : ∀ v, A.InNum v → ∀ a b, ∑ c, (Matrix.of fun p q => T (p, a) (q, c)) *
      rightMulM A.m (listPv Pn c b v) =
      ∑ c, rightMulM A.m (listPv Pn a c v) * Matrix.of fun p q => T (p, c) (q, b) := by
    intro v hv a b
    have e := congrArg (fun M => Matrix.of fun p q => M (p, a) (q, b)) (hT.2 v hv).2
    simp only [StepsNumbering.numBlk_mul, blk_ract A] at e
    exact e
  rw [clo_eq_sum_blk]
  calc (∑ a, Matrix.of fun p q => T (p, a) (q, a)) * rightMulM A.m w
      = ∑ a, ∑ y₁, (Matrix.of fun p q => T (p, a) (q, y₁)) * rightMulM A.m (∑ y, listPv Pn y₁ y
          (listPv Pn a y w)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [(cup_listPv A hcup hw _ a).1, numRightMulM_ite, mul_ite, Matrix.mul_zero]
        simp
    _ = ∑ a, ∑ y, ∑ y₁, (Matrix.of fun p q => T (p, a) (q, y₁)) * rightMulM A.m (listPv Pn y₁ y
          (listPv Pn a y w)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [numRightMulM_sum, Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ a, ∑ y, ∑ c, rightMulM A.m (listPv Pn a c (listPv Pn a y w)) *
          Matrix.of fun p q => T (p, c) (q, y) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => ?_
        exact star _ (listPv_inN A Pn reg a y w) a y
    _ = ∑ c, ∑ y, rightMulM A.m (∑ a, listPv Pn a c (listPv Pn a y w)) *
          Matrix.of fun p q => T (p, c) (q, y) := by
        simp only [numRightMulM_sum, Finset.sum_mul]
        exact StepsNumbering.sum3_swap13_gen _
    _ = rightMulM A.m w * ∑ c, Matrix.of fun p q => T (p, c) (q, c) := by
        simp only [(cup_listPv A hcup hw _ _).2, numRightMulM_ite, ite_mul, Matrix.zero_mul]
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp

theorem leftMulM_mulVec_eq' (x y : K → ℂ) : leftMulM A.m x *ᵥ y = rightMulM A.m y *ᵥ x := by
  funext k
  simp only [Matrix.mulVec, dotProduct, leftMulM, rightMulM, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A map of `N` that commutes with the left multiplications is the right multiplication by the image
of the unit. -/
theorem eq_rightMulM_of_commute' {V : Matrix K K ℂ} (hV : V * A.O = V)
    (comm : ∀ x, A.InNum x → V * leftMulM A.m x = leftMulM A.m x * V) :
    V = rightMulM A.m (V *ᵥ A.u) := by
  refine eq_of_mulVec_inN A hV (A.rightMulM_O _) fun x hx => ?_
  calc V *ᵥ x = V *ᵥ (leftMulM A.m x *ᵥ A.u) := by rw [A.leftMulM_unit_vec hx]
    _ = (leftMulM A.m x * V) *ᵥ A.u := by rw [Matrix.mulVec_mulVec, comm x hx]
    _ = leftMulM A.m x *ᵥ (V *ᵥ A.u) := by rw [Matrix.mulVec_mulVec]
    _ = _ := leftMulM_mulVec_eq' A x _

/-- **Closure and trace (Lemma 13.24, (15.closure))**: for a map `T` of `N ⊗ D` that commutes with
both actions, on a wire `D` whose cup the passage of `N` carries across, the closure `cl(T)` is the
left multiplication by the central element `z = cl(T) 1`, and `tr(T l(k)) = τ(k z)` for every central
`k`, `τ` the trace of the left regular representation of `N`. -/
theorem closure_central {σ : ι → ι} {eX : ∀ i, X i ≃ X (σ i)} {eJ : ∀ i, J i → J (σ i)}
    (L : ListPass A W σ eX eJ Y) (hcup : CupPassesNum A L.Pn) (T : Matrix (K × Y) (K × Y) ℂ)
    (hT : A.Commutes L.Pn L.Pn T) :
    A.IsCentralNum (clo T *ᵥ A.u) ∧ clo T = leftMulM A.m (clo T *ᵥ A.u) ∧
      ∀ k, A.IsCentralNum k → (T * A.lact k).trace = (leftMulM A.m (A.mul k (clo T *ᵥ A.u))).trace := by
  set V := clo T with hVdef
  set z := V *ᵥ A.u with hz
  have hVO : V * A.O = V := by rw [hVdef, ← (clo_mul_kron T A.O).1, hT.1.2]
  have hOV : A.O * V = V := by rw [hVdef, ← (clo_mul_kron T A.O).2, hT.1.1]
  have hVl : ∀ x, A.InNum x → V * leftMulM A.m x = leftMulM A.m x * V := by
    intro x hx
    rw [hVdef, ← (clo_mul_kron T _).1, ← (clo_mul_kron T _).2]
    exact congrArg clo (hT.2 x hx).1
  have hVρ : V = rightMulM A.m z := eq_rightMulM_of_commute' A hVO hVl
  have hzN : A.InNum z := by
    change A.O *ᵥ (V *ᵥ A.u) = V *ᵥ A.u
    rw [Matrix.mulVec_mulVec, hOV]
  have hcent : A.IsCentralNum z := by
    refine ⟨hzN, fun w hw => ?_⟩
    have c := clo_rightMulM A L.reg hcup T hT hw
    rw [← hVdef, hVρ] at c
    have e := congrArg (fun M => M *ᵥ A.u) c
    simp only [← Matrix.mulVec_mulVec, A.rightMulM_unit_vec hw, A.rightMulM_unit_vec hzN] at e
    rw [← leftMulM_mulVec_eq', ← leftMulM_mulVec_eq', ← mul_eq_mulVec, ← mul_eq_mulVec] at e
    exact e.symm
  have hVl' : V = leftMulM A.m z := hVρ.trans (rightMulM_eq_leftMulM A hcent)
  refine ⟨hcent, hVl', fun k hk => ?_⟩
  rw [← trace_clo, NumAlg.lact, (clo_mul_kron T _).1, ← hVdef, hVl', ← numLmul_mul, hcent.2 k hk.1]

/-! ### A wire carried across the closed diagram -/

variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- **The passage of `N ⊗ D` through a wire `X`**: the passage `c : D ⊗ X → X ⊗ D` of `D` through `X`
followed by the passage `P : N ⊗ X → X ⊗ N` of `N`. -/
def pairPassage (Pn : Matrix (Z × K) (K × Z) ℂ) (c : Matrix (Z × Y) (Y × Z) ℂ) :
    Matrix (Z × (K × Y)) ((K × Y) × Z) ℂ :=
  Matrix.of fun p q => ∑ z₁, Pn (p.1, p.2.1) (q.1.1, z₁) * c (z₁, p.2.2) (q.1.2, q.2)

/-- **A map carried across by a wire `X`**: the passage of `N ⊗ Y₂` through `X` (the passage `c₂` of
`Y₂` followed by that of `N`) composed with `T ⊗ 1` is `1 ⊗ T` composed with the passage of `N ⊗ Y₁`
through `X`: the strand `X` is carried past `T`. -/
def Carried {Y₁ Y₂ : Type} [Fintype Y₁] [Fintype Y₂] [DecidableEq Y₂]
    (Pn : Matrix (Z × K) (K × Z) ℂ) (c₁ : Matrix (Z × Y₁) (Y₁ × Z) ℂ)
    (c₂ : Matrix (Z × Y₂) (Y₂ × Z) ℂ) (T : Matrix (K × Y₂) (K × Y₁) ℂ) : Prop :=
  pairPassage Pn c₂ * (T ⊗ₖ (1 : Matrix Z Z ℂ)) = ((1 : Matrix Z Z ℂ) ⊗ₖ T) * pairPassage Pn c₁

section CarriedMaps

variable {Y₁ Y₂ Y₃ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
  [Fintype Y₃] [DecidableEq Y₃] (Pn : Matrix (Z × K) (K × Z) ℂ) (c₁ : Matrix (Z × Y₁) (Y₁ × Z) ℂ)
  (c₂ : Matrix (Z × Y₂) (Y₂ × Z) ℂ) (c₃ : Matrix (Z × Y₃) (Y₃ × Z) ℂ)

/-- Carried maps compose. -/
theorem carried_comp {U : Matrix (K × Y₃) (K × Y₂) ℂ} {T : Matrix (K × Y₂) (K × Y₁) ℂ}
    (hU : Carried Pn c₂ c₃ U) (hT : Carried Pn c₁ c₂ T) : Carried Pn c₁ c₃ (U * T) := by
  unfold Carried at *
  have e1 : (U * T) ⊗ₖ (1 : Matrix Z Z ℂ) = (U ⊗ₖ (1 : Matrix Z Z ℂ)) * (T ⊗ₖ (1 : Matrix Z Z ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have e2 : (1 : Matrix Z Z ℂ) ⊗ₖ (U * T) = ((1 : Matrix Z Z ℂ) ⊗ₖ U) * ((1 : Matrix Z Z ℂ) ⊗ₖ T) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [e1, e2, ← Matrix.mul_assoc, hU, Matrix.mul_assoc, hT, ← Matrix.mul_assoc]

theorem carried_add {T T' : Matrix (K × Y₂) (K × Y₁) ℂ} (hT : Carried Pn c₁ c₂ T)
    (hT' : Carried Pn c₁ c₂ T') : Carried Pn c₁ c₂ (T + T') := by
  unfold Carried at *
  rw [Matrix.add_kronecker, Matrix.mul_add, hT, hT', Matrix.kronecker_add, Matrix.add_mul]

theorem carried_smul (a : ℂ) {T : Matrix (K × Y₂) (K × Y₁) ℂ} (hT : Carried Pn c₁ c₂ T) :
    Carried Pn c₁ c₂ (a • T) := by
  unfold Carried at *
  rw [Matrix.smul_kronecker, Matrix.mul_smul, hT, Matrix.kronecker_smul, Matrix.smul_mul]

/-- A map `1 ⊗ f` of `N ⊗ Y₁` to `N ⊗ Y₂` is carried across when `f` commutes with the passages
of `X`: `c₂ (f ⊗ 1) = (1 ⊗ f) c₁`. -/
theorem carried_idTensor (f : Matrix Y₂ Y₁ ℂ)
    (hf : c₂ * (f ⊗ₖ (1 : Matrix Z Z ℂ)) = ((1 : Matrix Z Z ℂ) ⊗ₖ f) * c₁) :
    Carried Pn c₁ c₂ ((1 : Matrix K K ℂ) ⊗ₖ f) := by
  have H : ∀ z₁ y' y z, ∑ y₁, c₂ (z₁, y') (y₁, z) * f y₁ y = ∑ y₁, f y' y₁ * c₁ (z₁, y₁) (y, z) := by
    intro z₁ y' y z
    have h := congrFun (congrFun hf (z₁, y')) (y, z)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite,
      mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    exact h
  unfold Carried
  ext ⟨z', k', y'⟩ ⟨⟨k, y⟩, z⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, pairPassage, Matrix.of_apply]
  calc ∑ y₁, (∑ z₁, Pn (z', k') (k, z₁) * c₂ (z₁, y') (y₁, z)) * f y₁ y
      = ∑ z₁, Pn (z', k') (k, z₁) * ∑ y₁, c₂ (z₁, y') (y₁, z) * f y₁ y := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ z₁, Pn (z', k') (k, z₁) * ∑ y₁, f y' y₁ * c₁ (z₁, y₁) (y, z) := by simp only [H]
    _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end CarriedMaps

/-- **The passage of `D ⊗ D` through `X` carries the cup of `D` and its adjoint across**: with the
passage `c` through the first copy and `c₂` through the second, `Q (Ω ⊗ 1) = 1 ⊗ Ω` and
`(1 ⊗ Ω^*) Q = Ω^* ⊗ 1`, in entries. -/
def CupCarried (c c₂ : Matrix (Z × Y) (Y × Z) ℂ) : Prop :=
  (∀ z' y₁ y₂ z, ∑ y, ∑ z₁, c (z', y₁) (y, z₁) * c₂ (z₁, y₂) (y, z) = if y₁ = y₂ ∧ z' = z then 1 else 0) ∧
  (∀ z' y₁ y₂ z, ∑ y, ∑ z₁, c (z', y) (y₁, z₁) * c₂ (z₁, y) (y₂, z) = if y₁ = y₂ ∧ z' = z then 1 else 0)

/-- **The closure of a map carried across by `X` passes `X`**: if the passage of `N ⊗ D` through `X`
carries `T` across and the passage of `D ⊗ D` through `X` carries the cup across, then the passage of
`N` through `X` carries `cl(T)` across: `P (cl(T) ⊗ 1) = (1 ⊗ cl(T)) P`. -/
theorem clo_passes (Pn : Matrix (Z × K) (K × Z) ℂ) (c c₂ : Matrix (Z × Y) (Y × Z) ℂ)
    (T : Matrix (K × Y) (K × Y) ℂ)
    (carried : Carried Pn c c T) (cup : CupCarried c c₂) :
    Pn * (clo T ⊗ₖ (1 : Matrix Z Z ℂ)) = ((1 : Matrix Z Z ℂ) ⊗ₖ clo T) * Pn := by
  -- the carried law in entries
  have H : ∀ z' k' a k yc z, ∑ k₁, ∑ y₁, pairPassage Pn c (z', (k', a)) ((k₁, y₁), z) * T (k₁, y₁) (k, yc) =
      ∑ k₁, ∑ y₁, T (k', a) (k₁, y₁) * pairPassage Pn c (z', (k₁, y₁)) ((k, yc), z) := by
    intro z' k' a k yc z
    have h := congrFun (congrFun (show pairPassage Pn c * (T ⊗ₖ (1 : Matrix Z Z ℂ)) =
      ((1 : Matrix Z Z ℂ) ⊗ₖ T) * pairPassage Pn c from carried) (z', (k', a))) ((k, yc), z)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite,
      mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    exact h
  ext ⟨z', k'⟩ ⟨k, z⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, clo, Matrix.of_apply]
  -- LHS: ∑ k₁, Pn (z',k') (k₁,z) * ∑ y, T (k₁,y) (k,y)
  calc ∑ k₁, Pn (z', k') (k₁, z) * ∑ y, T (k₁, y) (k, y)
      = ∑ y, ∑ y₂, ∑ z₂, (∑ k₁, ∑ y₁, pairPassage Pn c (z', (k', y)) ((k₁, y₁), z₂) * T (k₁, y₁) (k, y₂)) *
          c₂ (z₂, y) (y₂, z) := by
        -- insert the adjoint of the cup
        have e : ∀ k₁ y₁ y₂, Pn (z', k') (k₁, z) * (if y₁ = y₂ then 1 else 0) =
            ∑ y, ∑ z₂, pairPassage Pn c (z', (k', y)) ((k₁, y₁), z₂) * c₂ (z₂, y) (y₂, z) := by
          intro k₁ y₁ y₂
          simp only [pairPassage, Matrix.of_apply, Finset.sum_mul]
          have := fun z₁ => cup.2 z₁ y₁ y₂ z
          calc Pn (z', k') (k₁, z) * (if y₁ = y₂ then 1 else 0)
              = ∑ z₁, Pn (z', k') (k₁, z₁) * (if y₁ = y₂ ∧ z₁ = z then 1 else 0) := by
                by_cases h : y₁ = y₂
                · simp [h]
                · simp [h]
            _ = ∑ z₁, Pn (z', k') (k₁, z₁) * ∑ y, ∑ z₂, c (z₁, y) (y₁, z₂) * c₂ (z₂, y) (y₂, z) := by
                simp only [this]
            _ = _ := by
                simp only [Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
                exact Fintype.sum_equiv ⟨fun p => (p.2.1, p.2.2, p.1), fun p => (p.2.2, p.1, p.2.1),
                  fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
        calc ∑ k₁, Pn (z', k') (k₁, z) * ∑ y, T (k₁, y) (k, y)
            = ∑ k₁, ∑ y₁, ∑ y₂, (Pn (z', k') (k₁, z) * (if y₁ = y₂ then 1 else 0)) * T (k₁, y₁) (k, y₂) := by
              refine Finset.sum_congr rfl fun k₁ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y₁ _ => ?_
              rw [Finset.sum_eq_single y₁]
              · simp
              · intro b _ hb; simp [Ne.symm hb]
              · simp
          _ = _ := by
              simp only [e, Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
              exact Fintype.sum_equiv ⟨fun p => (p.2.2.2.1, p.2.2.1, p.2.2.2.2, p.1, p.2.1),
                fun p => (p.2.2.2.1, p.2.2.2.2, p.2.1, p.1, p.2.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
                (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
    _ = ∑ y, ∑ y₂, ∑ z₂, (∑ k₁, ∑ y₁, T (k', y) (k₁, y₁) * pairPassage Pn c (z', (k₁, y₁)) ((k, y₂), z₂)) *
          c₂ (z₂, y) (y₂, z) := by simp only [H]
    _ = ∑ k₁, ∑ y, T (k', y) (k₁, y) * Pn (z', k₁) (k, z) := by
        -- remove the cup
        have e : ∀ k₁ y₁ y, ∑ y₂, ∑ z₂, pairPassage Pn c (z', (k₁, y₁)) ((k, y₂), z₂) * c₂ (z₂, y) (y₂, z) =
            if y₁ = y then Pn (z', k₁) (k, z) else 0 := by
          intro k₁ y₁ y
          simp only [pairPassage, Matrix.of_apply, Finset.sum_mul]
          have := fun z₁ => cup.1 z₁ y₁ y z
          calc ∑ y₂, ∑ z₂, ∑ z₁, Pn (z', k₁) (k, z₁) * c (z₁, y₁) (y₂, z₂) * c₂ (z₂, y) (y₂, z)
              = ∑ z₁, Pn (z', k₁) (k, z₁) * ∑ y₂, ∑ z₂, c (z₁, y₁) (y₂, z₂) * c₂ (z₂, y) (y₂, z) := by
                simp only [Finset.mul_sum, ← Fintype.sum_prod_type']
                exact Fintype.sum_equiv ⟨fun p => (p.2.2, p.1, p.2.1), fun p => (p.2.1, p.2.2, p.1),
                  fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
            _ = ∑ z₁, Pn (z', k₁) (k, z₁) * (if y₁ = y ∧ z₁ = z then 1 else 0) := by simp only [this]
            _ = _ := by
                by_cases h : y₁ = y
                · simp [h]
                · simp [h]
        calc ∑ y, ∑ y₂, ∑ z₂, (∑ k₁, ∑ y₁, T (k', y) (k₁, y₁) * pairPassage Pn c (z', (k₁, y₁)) ((k, y₂), z₂)) *
              c₂ (z₂, y) (y₂, z)
            = ∑ y, ∑ k₁, ∑ y₁, T (k', y) (k₁, y₁) *
                ∑ y₂, ∑ z₂, pairPassage Pn c (z', (k₁, y₁)) ((k, y₂), z₂) * c₂ (z₂, y) (y₂, z) := by
              simp only [Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
              exact Fintype.sum_equiv ⟨fun p => (p.1, p.2.2.2.1, p.2.2.2.2, p.2.1, p.2.2.1),
                fun p => (p.1, p.2.2.2.1, p.2.2.2.2, p.2.1, p.2.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
                (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
          _ = ∑ y, ∑ k₁, T (k', y) (k₁, y) * Pn (z', k₁) (k, z) := by
              simp only [e, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          _ = _ := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.sum_mul]

/-- **The closure is balanced on a carried wire**: for `T` as in `closure_central`, and a wire `X`
passed by the list wire (`LX`) and carried across the closed diagram (the passage of `N ⊗ D` through
`X` carries `T` across, the passage of `D ⊗ D` through `X` carries the cup across), the closure
`z = cl(T) 1` satisfies `l(z) = r(z)` on `N ⊗ X`. -/
theorem closure_balanced {σ : ι → ι} {eX : ∀ i, X i ≃ X (σ i)} {eJ : ∀ i, J i → J (σ i)}
    (L : ListPass A W σ eX eJ Y) (hcup : CupPassesNum A L.Pn) (T : Matrix (K × Y) (K × Y) ℂ)
    (hT : A.Commutes L.Pn L.Pn T)
    {σ' : ι → ι} {eX' : ∀ i, X i ≃ X (σ' i)} {eJ' : ∀ i, J i → J (σ' i)} (LX : ListPass A W σ' eX' eJ' Z)
    (c c₂ : Matrix (Z × Y) (Y × Z) ℂ)
    (carried : Carried LX.Pn c c T) (cup : CupCarried c c₂) :
    A.lact (clo T *ᵥ A.u) = A.ract LX.Pn (clo T *ᵥ A.u) := by
  obtain ⟨hcent, hV, -⟩ := closure_central A L hcup T hT
  rw [balanced_iff_passes A LX hcent, ← hV]
  exact clo_passes LX.Pn c c₂ T carried cup

/-! ### Closures on the components of the unit -/

section Scalar

variable {ω : Type} {Yw : ω → Type} [∀ w, Fintype (Yw w)] [∀ w, DecidableEq (Yw w)]
  {σw : ω → ι → ι} {eXw : ∀ w i, X i ≃ X (σw w i)} {eJw : ∀ w i, J i → J (σw w i)}
  (Lw : ∀ w, ListPass A W (σw w) (eXw w) (eJw w) (Yw w)) (S : Summands A)

/-- **The closure is balanced**: if every wire of the family is carried across the closed diagram of
`T`, the closure `cl(T) 1` is a central element with `l = r` on every `N ⊗ X`. -/
theorem closure_balanced_all {σ : ι → ι} {eX : ∀ i, X i ≃ X (σ i)} {eJ : ∀ i, J i → J (σ i)}
    (L : ListPass A W σ eX eJ Y) (hcup : CupPassesNum A L.Pn) (T : Matrix (K × Y) (K × Y) ℂ)
    (hT : A.Commutes L.Pn L.Pn T) (c c₂ : ∀ w, Matrix (Yw w × Y) (Y × Yw w) ℂ)
    (carried : ∀ w, Carried (Lw w).Pn (c w) (c w) T)
    (cup : ∀ w, CupCarried (c w) (c₂ w)) :
    Balanced A Lw (clo T *ᵥ A.u) :=
  ⟨(closure_central A L hcup T hT).1, fun w =>
    closure_balanced A L hcup T hT (Lw w) (c w) (c₂ w) (carried w) (cup w)⟩

/-- **Lemma 15.28(v)**: let `T` be a map of `N ⊗ D` that commutes with both actions, on a wire `D`
whose cup the passage of `N` carries across, and let every wire `X` of the family be carried across
the closed diagram of `T` (a further strand is carried past `T` and past the cup). Then on each
component `o` of the unit the closure of `T` is a scalar `a`: `cl(T) o = a o`, and by (15.closure)
`tr(T l(o)) = a τ(o)`. -/
theorem closure_scalar {σ : ι → ι} {eX : ∀ i, X i ≃ X (σ i)} {eJ : ∀ i, J i → J (σ i)}
    (L : ListPass A W σ eX eJ Y) (hcup : CupPassesNum A L.Pn) (T : Matrix (K × Y) (K × Y) ℂ)
    (hT : A.Commutes L.Pn L.Pn T) (c c₂ : ∀ w, Matrix (Yw w × Y) (Y × Yw w) ℂ)
    (carried : ∀ w, Carried (Lw w).Pn (c w) (c w) T)
    (cup : ∀ w, CupCarried (c w) (c₂ w)) {o : K → ℂ} (ho : IsComponent A Lw S o) :
    ∃ a : ℂ, A.mul (clo T *ᵥ A.u) o = a • o ∧ (T * A.lact o).trace = a * (leftMulM A.m o).trace := by
  have hb := closure_balanced_all A Lw L hcup T hT c c₂ carried cup
  obtain ⟨a, ha⟩ := (components A Lw S).2.2.2.2 _ o hb ho
  refine ⟨a, ha, ?_⟩
  have hoc : A.IsCentralNum o := ((components A Lw S).1 o ho).1.1
  rw [(closure_central A L hcup T hT).2.2 o hoc, ← hb.1.2 o hoc.1, ha, numLeftMulM_smul, Matrix.trace_smul,
    smul_eq_mul]

end Scalar

end SymPlGH.Paper.Section15Steps
