module

public import SymPlGH.Paper.Section17StepsClosures
public import SymPlGH.Paper.Section17StepsSlidingTensor
public import SymPlGH.Paper.Section14StepsNumbers
public import SymPlGH.Evaluation.Odd.Fine.LiftBentReader

/-!
# Lemma 17.12: closures on strings of colour wires

The closure of a map `X` of `𝒩 ⊗ Y` that commutes with both actions is `clos(X) = ∑_y (1 ⊗ y^*) X (· ⊗ y)`.
Its proof (Lemma 13.23) carries the cup of `Y` and its adjoint across the passage of `𝒩`. On a string of colour
wires the cup is carried across by the passage of `𝒩` through the first copy of the string and the reversed
passage `q` through the second: `q_{A ⊗ B}((a, b), (i, j)) w = q_B(b, j)(q_A(a, i) w)`, and on a single wire `q` is
the passage itself (`CupVec`).

* `cupVec_wire`: on a wire whose COPY cup is a map of carriers, the cup and its adjoint are carried across.
* `cupVec_tensor`, `cupVec_unit`, `cupVec_str`: the cup relations on every string `X_1 ⋯ X_k` of such wires.
* `closures_of_cupVec`: Lemma 17.12 for every carrier with the cup relations.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.StepsNumbering
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) (n : ℕ)

local notation "H" => (Fin (n + 2) → F.X s)
local notation "O" => F.regularProjection s n
local notation "m" => F.regularMul s n

/-- **The cup relations of a carrier** with a reversed passage `q`: `q` keeps `𝒩`,
`∑_y P⁻¹(y₁, y)(q(a, y) w) = [y₁ = a] w` and `∑_a P⁻¹(a, c)(q(a, y) w) = [c = y] w` for `w ∈ 𝒩`. -/
def CupVec {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (q : Y → Y → (H → ℂ) → H → ℂ) : Prop :=
  (∀ a y w, InN F s n w → InN F s n (q a y w)) ∧
  (∀ w, InN F s n w → ∀ y₁ a, ∑ y, passVec F s n (P.pass s) y₁ y (q a y w) = if y₁ = a then w else 0) ∧
  (∀ w, InN F s n w → ∀ c y, ∑ a, passVec F s n (P.pass s) a c (q a y w) = if c = y then w else 0)

theorem passVec_sum_fn {Y : Type} [Fintype Y] [DecidableEq Y] (pass : Matrix (Y × F.X s) (F.X s × Y) ℂ) (a y : Y)
    {ι : Type} [Fintype ι] (x : ι → H → ℂ) :
    passVec F s n pass a y (∑ j, x j) = ∑ j, passVec F s n pass a y (x j) := by
  funext t
  simp only [passVec, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem passVec_ite {Y : Type} [Fintype Y] [DecidableEq Y] (pass : Matrix (Y × F.X s) (F.X s × Y) ℂ) (a y : Y)
    (p : Prop) [Decidable p] (w : H → ℂ) :
    passVec F s n pass a y (if p then w else 0) = if p then passVec F s n pass a y w else 0 := by
  split_ifs
  · rfl
  · funext t; simp [passVec]

/-- **The cup of a wire whose COPY cup is a map of carriers** is carried across, with `q` the passage. -/
theorem cupVec_wire {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)
    (hcup : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) (P.tensor P)
      (SymPlGH.Evaluation.Odd.Fine.copyCupMat Y)) :
    CupVec F s n P (fun a y w => passVec F s n (P.pass s) a y w) := by
  let A : Wire F := ⟨Y, P⟩
  have h1 := (good_lift F s n (Wire.unit F) (A.tensor A) _ hcup).2.1
  have h2 := (good_lift F s n (A.tensor A) (Wire.unit F) _ hcup.adjoint).2.1
  refine ⟨fun a y w _ => passVec_inN F s n P a y w, fun w hw y₁ a => ?_, fun w hw c y => ?_⟩
  · have e := h1 w hw (y₁, a) ()
    simp only [Fintype.univ_unit, Finset.sum_singleton, pv_unit F s n hw, liftT, prod_smul_r, prod_smul_l,
      prod_unit F s n w hw, prod_unit_l F s n (passVec_inN F s n _ _ _ _)] at e
    simp only [Fintype.sum_prod_type, SymPlGH.Evaluation.Odd.Fine.copyCupMat_apply, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
    have e' : ∀ y, (A.tensor A).pv s n (y₁, a) (y, y) w = passVec F s n (P.pass s) y₁ y
        (passVec F s n (P.pass s) a y w) := fun y => pv_tensor F s n A A y₁ y a y hw
    simp only [e'] at e
    rw [← e]

  · have e := h2 w hw () (c, y)
    simp only [Fintype.univ_unit, Finset.sum_singleton, pv_unit F s n hw, liftT, prod_smul_r, prod_smul_l,
      prod_unit F s n _ (passVec_inN F s n _ _ _ _), prod_unit_l F s n hw] at e
    simp only [Fintype.sum_prod_type, Matrix.conjTranspose_apply, SymPlGH.Evaluation.Odd.Fine.copyCupMat_apply,
      apply_ite star, star_one, star_zero, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at e
    have e' : ∀ a, (A.tensor A).pv s n (a, a) (c, y) w = passVec F s n (P.pass s) a c
        (passVec F s n (P.pass s) a y w) := fun a => pv_tensor F s n A A a c a y hw
    simp only [e'] at e
    rw [e]


/-- The cup relations of the empty string. -/
theorem cupVec_unit : CupVec F s n (CodeFamily.Carrier.unitC F) (fun _ _ w => w) := by
  refine ⟨fun _ _ _ hw => hw, fun w hw _ _ => ?_, fun w hw _ _ => ?_⟩ <;>
  · simp only [Fintype.univ_unit, Finset.sum_singleton]
    have := pv_unit F s n hw () ()
    simp only [Wire.pv] at this
    rw [this]
    simp

/-- **The cup relations of a string `S X`**, with `q_{S X}((a, b), (i, j)) w = q_X(b, j)(q_S(a, i) w)`. -/
theorem cupVec_tensor {S Y : Type} [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y] (PS : F.Carrier S)
    (P : F.Carrier Y) {qS : S → S → (H → ℂ) → H → ℂ} {qY : Y → Y → (H → ℂ) → H → ℂ} (hS : CupVec F s n PS qS)
    (hY : CupVec F s n P qY) :
    CupVec F s n (PS.tensor P) (fun a y w => qY a.2 y.2 (qS a.1 y.1 w)) := by
  obtain ⟨hSN, hS1, hS2⟩ := hS
  obtain ⟨hYN, hY1, hY2⟩ := hY
  let A : Wire F := ⟨S, PS⟩
  let B : Wire F := ⟨Y, P⟩
  have pvT : ∀ (a₁ y₁ : S) (a₂ y₂ : Y) (w : H → ℂ), InN F s n w →
      passVec F s n ((PS.tensor P).pass s) (a₁, a₂) (y₁, y₂) w =
        passVec F s n (PS.pass s) a₁ y₁ (passVec F s n (P.pass s) a₂ y₂ w) :=
    fun a₁ y₁ a₂ y₂ w hw => pv_tensor F s n A B a₁ y₁ a₂ y₂ hw
  refine ⟨fun a y w hw => hYN _ _ _ (hSN _ _ _ hw), fun w hw y₁ a => ?_, fun w hw c y => ?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [pvT _ _ _ _ _ (hYN _ _ _ (hSN _ _ _ hw))]
    simp only [← passVec_sum_fn]
    simp only [hY1 _ (hSN _ _ _ hw), passVec_ite]
    by_cases h2 : y₁.2 = a.2
    · simp only [h2, ite_true, hS1 w hw]
      by_cases h1 : y₁.1 = a.1
      · simp [h1, h2, Prod.ext_iff]
      · simp [h1, Prod.ext_iff]
    · simp [h2, Prod.ext_iff, passVec]
  · rw [Fintype.sum_prod_type]
    simp only [pvT _ _ _ _ _ (hYN _ _ _ (hSN _ _ _ hw))]
    rw [Finset.sum_congr rfl fun a₁ _ => (passVec_sum_fn F s n (PS.pass s) a₁ c.1 _).symm]
    simp only [hY2 _ (hSN _ _ _ hw), passVec_ite]
    by_cases h2 : c.2 = y.2
    · simp only [h2, ite_true, hS2 w hw]
      by_cases h1 : c.1 = y.1
      · simp [h1, h2, Prod.ext_iff]
      · simp [h1, Prod.ext_iff]
    · simp [h2, Prod.ext_iff, passVec]

open SymPlGH.Paper.StepsNumbers in
/-- The reversed passage of a string: on the empty string the identity, then
`q_{S X}((a, b), (i, j)) = q_X(b, j) ∘ q_S(a, i)`. -/
def strQ {Y : Type} [Fintype Y] [DecidableEq Y] (P : ℕ → F.Carrier Y) :
    (k : ℕ) → Str Y k → Str Y k → (H → ℂ) → H → ℂ
  | 0 => fun _ _ w => w
  | k + 1 => fun a y w => passVec F s n ((P k).pass s) a.2 y.2 (strQ P k a.1 y.1 w)

open SymPlGH.Paper.StepsNumbers in
/-- **The cup relations on every string** `X_1 ⋯ X_k` of wires whose COPY cups are maps of carriers. -/
theorem cupVec_str {Y : Type} [Fintype Y] [DecidableEq Y] (P : ℕ → F.Carrier Y)
    (hcup : ∀ j, CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) ((P j).tensor (P j))
      (SymPlGH.Evaluation.Odd.Fine.copyCupMat Y)) :
    ∀ k, CupVec F s n (strCarrier F P k) (strQ F s n P k)
  | 0 => cupVec_unit F s n
  | k + 1 => cupVec_tensor F s n (strCarrier F P k) (P k) (cupVec_str P hcup k) (cupVec_wire F s n (P k) (hcup k))

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The closed value commutes with the right multiplications** when the cup relations hold. -/
theorem closedValue_rightMulM_of_cupVec (P : F.Carrier Y) {q : Y → Y → (H → ℂ) → H → ℂ} (hcup : CupVec F s n P q)
    (T : Matrix (H × Y) (H × Y) ℂ) (hT : CommutesBoth F s n (P.pass s) (P.pass s) T)
    {w : H → ℂ} (hw : InN F s n w) :
    closedValue F s n T * rightMulM m w = rightMulM m w * closedValue F s n T := by
  have star : ∀ v, InN F s n v → ∀ a b, ∑ c, numBlock F s n T a c *
      rightMulM m (passVec F s n (P.pass s) c b v) =
      ∑ c, rightMulM m (passVec F s n (P.pass s) a c v) * numBlock F s n T c b := by
    intro v hv a b
    have e := congrArg (fun M => numBlock F s n M a b) (hT.2 v hv).2
    simp only [block_mul, block_rightAct] at e
    exact e
  rw [closedValue_eq_sum_block]
  calc (∑ a, numBlock F s n T a a) * rightMulM m w
      = ∑ a, ∑ y₁, numBlock F s n T a y₁ * rightMulM m (∑ y, passVec F s n (P.pass s) y₁ y (q a y w)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [hcup.2.1 w hw _ a, rightMulM_ite, mul_ite, Matrix.mul_zero]
        simp
    _ = ∑ a, ∑ y, ∑ y₁, numBlock F s n T a y₁ * rightMulM m (passVec F s n (P.pass s) y₁ y (q a y w)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [rightMulM_sum, Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ a, ∑ y, ∑ c, rightMulM m (passVec F s n (P.pass s) a c (q a y w)) * numBlock F s n T c y := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => ?_
        exact star _ (hcup.1 a y w hw) a y
    _ = ∑ c, ∑ y, rightMulM m (∑ a, passVec F s n (P.pass s) a c (q a y w)) * numBlock F s n T c y := by
        simp only [rightMulM_sum, Matrix.sum_mul]
        exact sum3_swap13_gen _
    _ = rightMulM m w * ∑ c, numBlock F s n T c c := by
        simp only [hcup.2.2 w hw, rightMulM_ite, ite_mul, Matrix.zero_mul]
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp

/-- **Closure and trace (Lemma 13.24)** when the cup relations hold. -/
theorem closure_of_cupVec (P : F.Carrier Y) {q : Y → Y → (H → ℂ) → H → ℂ} (hcup : CupVec F s n P q)
    (T : Matrix (H × Y) (H × Y) ℂ) (hT : CommutesBoth F s n (P.pass s) (P.pass s) T) :
    IsCentral F s n (closedValue F s n T *ᵥ F.regularUnit s n) ∧
      closedValue F s n T = leftMulM m (closedValue F s n T *ᵥ F.regularUnit s n) * O ∧
      ∀ k, IsCentral F s n k →
        (T * leftAct F s n k).trace =
          (leftMulM m (prod F s n k (closedValue F s n T *ᵥ F.regularUnit s n)) * O).trace := by
  set V := closedValue F s n T with hVdef
  set z := V *ᵥ F.regularUnit s n with hz
  have hVO : V * O = V := by
    rw [hVdef, ← (closedValue_mul_kron F s n T O).1, hT.1.2]
  have hOV : O * V = V := by
    rw [hVdef, ← (closedValue_mul_kron F s n T O).2, hT.1.1]
  have hVl : ∀ x, InN F s n x → V * leftMulM m x = leftMulM m x * V := by
    intro x hx
    rw [hVdef, ← (closedValue_mul_kron F s n T _).1, ← (closedValue_mul_kron F s n T _).2]
    exact congrArg (closedValue F s n) (hT.2 x hx).1
  have hVρ : V = rightMulM m z := eq_rightMulM_of_commute F s n hVO hVl
  have hzN : InN F s n z := by
    change O *ᵥ (V *ᵥ F.regularUnit s n) = V *ᵥ F.regularUnit s n
    rw [Matrix.mulVec_mulVec, hOV]
  have hcent : IsCentral F s n z := by
    refine ⟨hzN, fun w hw => ?_⟩
    have c := closedValue_rightMulM_of_cupVec F s n P hcup T hT hw
    rw [← hVdef, hVρ] at c
    have e := congrArg (fun M => M *ᵥ F.regularUnit s n) c
    simp only [← Matrix.mulVec_mulVec, rightMulM_unit F s n hw, rightMulM_unit F s n hzN] at e
    rw [← leftMulM_mulVec_eq, ← leftMulM_mulVec_eq, leftMulM_mulVec_eq_prod,
      leftMulM_mulVec_eq_prod] at e
    exact e.symm
  have hVl' : V = leftMulM m z * O := hVρ.trans (rightMulM_eq_leftMulM_of_central F s n hcent)
  refine ⟨hcent, hVl', fun k hk => ?_⟩
  rw [← trace_closedValue F s n, leftAct, (closedValue_mul_kron F s n T _).1, ← hVdef, hVl',
    Matrix.mul_assoc, regularProjection_leftMulM, leftMulM_mul, hcent.2 k hk.1,
    leftMulM_regularProjection]

/-- **Positivity of the closure** when the cup relations hold. -/
theorem closure_nonneg_of_cupVec (P : F.Carrier Y) {q : Y → Y → (H → ℂ) → H → ℂ} (hcup : CupVec F s n P q)
    (T : Matrix (H × Y) (H × Y) ℂ) (hT : CommutesBoth F s n (P.pass s) (P.pass s) T) (hpos : T.PosSemidef)
    (k : H → ℂ) (hk : IsCentralProjection F s n k) :
    0 ≤ (leftMulM m (prod F s n k (closedValue F s n T *ᵥ F.regularUnit s n)) * O).trace ∧
      ((leftMulM m (prod F s n k (closedValue F s n T *ᵥ F.regularUnit s n)) * O).trace = 0 →
        T * leftAct F s n k = 0) := by
  rw [← (closure_of_cupVec F s n P hcup T hT).2.2 k hk.1]
  set Pk := leftAct (Y := Y) F s n k with hPk
  have hPkeq : Pk = (leftMulM m k * O) ⊗ₖ (1 : Matrix Y Y ℂ) := by
    rw [hPk, leftAct, leftMulM_regularProjection]
  have herm : Pkᴴ = Pk := by
    rw [hPkeq, Matrix.conjTranspose_kronecker, hk.2.1, Matrix.conjTranspose_one]
  have idem : Pk * Pk = Pk := by
    rw [hPkeq, ← Matrix.mul_kronecker_mul, hk.2.2, Matrix.one_mul]
  have comm : T * Pk = Pk * T := (hT.2 k hk.1.1).1
  have key : T * Pk = Pkᴴ * T * Pk := by
    rw [herm, ← comm, Matrix.mul_assoc, idem]
  have psd : (Pkᴴ * T * Pk).PosSemidef := hpos.conjTranspose_mul_mul_same Pk
  rw [key]
  exact ⟨psd.trace_nonneg, fun h => (psd.trace_eq_zero_iff).1 h⟩

/-- **Lemma 17.12 (closures)** for a carrier `Y` with the cup relations (a string of colour wires): for a map `X` of
`𝒩 ⊗ Y` that commutes with both actions, `clos(X)` is the multiplication by a central element `ζ = clos(X) 1_𝒩`; at
every base point `e`, `ρ_e(ζ) = s_e⁻² tr(X | e𝒩 ⊗ Y)`; the closure at a base point is a positive functional, and it
vanishes on `X^* X` only if `X` vanishes on `e𝒩 ⊗ Y`. -/
theorem closures_of_cupVec (P : F.Carrier Y) {q : Y → Y → (H → ℂ) → H → ℂ} (hcup : CupVec F s n P q) :
    (∀ X : Matrix ((Fin (n + 2) → F.X s) × Y) ((Fin (n + 2) → F.X s) × Y) ℂ,
      CommutesBoth F s n (P.pass s) (P.pass s) X →
      IsCentral F s n (closedValue F s n X *ᵥ F.regularUnit s n) ∧
      closedValue F s n X =
        leftMulM (F.regularMul s n) (closedValue F s n X *ᵥ F.regularUnit s n) * F.regularProjection s n ∧
      ∀ e, BasePoint F s n e →
        0 < (leftMulM (F.regularMul s n) e * F.regularProjection s n).trace ∧
        ∃ ρ : ℂ, prod F s n e (closedValue F s n X *ᵥ F.regularUnit s n) = ρ • e ∧
          ρ = (X * leftAct F s n e).trace /
            (leftMulM (F.regularMul s n) e * F.regularProjection s n).trace) ∧
    (∀ T : Matrix ((Fin (n + 2) → F.X s) × Y) ((Fin (n + 2) → F.X s) × Y) ℂ,
      CommutesBoth F s n (P.pass s) (P.pass s) T → T.PosSemidef →
      ∀ e, BasePoint F s n e → ∀ ρ : ℂ, prod F s n e (closedValue F s n T *ᵥ F.regularUnit s n) = ρ • e →
        0 ≤ ρ ∧ ∀ X : Matrix ((Fin (n + 2) → F.X s) × Y) ((Fin (n + 2) → F.X s) × Y) ℂ,
          T = Xᴴ * X → ρ = 0 → X * leftAct F s n e = 0) := by
  have trace_lm : ∀ (e : (Fin (n + 2) → F.X s) → ℂ) (ρ : ℂ),
      (leftMulM (F.regularMul s n) (ρ • e) * F.regularProjection s n).trace =
        ρ * (leftMulM (F.regularMul s n) e * F.regularProjection s n).trace := by
    intro e ρ
    rw [leftMulM_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  refine ⟨fun X hX => ?_, fun T hT hpos e he ρ hρ => ?_⟩
  · obtain ⟨hcen, hcl, htr⟩ := closure_of_cupVec F s n P hcup X hX
    refine ⟨hcen, hcl, fun e he => ⟨basePoint_dim_pos F s n e he, ?_⟩⟩
    obtain ⟨r, hr⟩ := he.2.2 _ hcen
    refine ⟨r, hr, ?_⟩
    have hpos := basePoint_dim_pos F s n e he
    rw [htr e he.1.1, hr, trace_lm, mul_div_assoc, div_self (ne_of_gt hpos), mul_one]
  · obtain ⟨hnn, hzero⟩ := closure_nonneg_of_cupVec F s n P hcup T hT hpos e he.1
    have hd := basePoint_dim_pos F s n e he
    rw [hρ, trace_lm] at hnn hzero
    refine ⟨?_, fun X hTX hρ0 => ?_⟩
    · set d := (leftMulM (F.regularMul s n) e * F.regularProjection s n).trace
      have hdre : 0 < d.re := (Complex.pos_iff.mp hd).1
      have hdim : d.im = 0 := (Complex.pos_iff.mp hd).2.symm
      have hn1 : 0 ≤ (ρ * d).re := (Complex.nonneg_iff.mp hnn).1
      have hn2 : (ρ * d).im = 0 := (Complex.nonneg_iff.mp hnn).2.symm
      rw [Complex.mul_re, hdim, mul_zero, sub_zero] at hn1
      rw [Complex.mul_im, hdim, mul_zero, zero_add] at hn2
      refine Complex.nonneg_iff.mpr ⟨?_, ?_⟩
      · exact nonneg_of_mul_nonneg_left hn1 hdre
      · exact ((mul_eq_zero.mp hn2).resolve_right (ne_of_gt hdre)).symm
    · have hT0 := hzero (by rw [hρ0, zero_mul])
      rw [hTX] at hT0
      have h2 : (X * leftAct F s n e)ᴴ * (X * leftAct F s n e) = 0 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ, hT0, Matrix.mul_zero]
      exact Matrix.conjTranspose_mul_self_eq_zero.mp h2

end SymPlGH.Paper.Section17Steps
