module

public import SymPlGH.Evaluation.Odd.Fine.OpenedPosition
public import SymPlGH.Evaluation.Odd.Fine.OpenedTensor
public import SymPlGH.Evaluation.Odd.Chains.KronCol
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedTensorUnit

/-!
# The trace of a passing position against a natural action on an opened carrier
(Lemma 15.16(iii), Lemma 15.17)

The proof of Lemma 15.16 (`Tr_M(r_n^* r_(n')) = h_R^(-1) ⟨n, n'⟩_N`),
Lemma 15.17 (in every simple block of `N` the projections `z^R_r`, `r ∈ [h_R]`, have the same rank `n / h_R`).

Coordinates: a reference `m` with unit `η` on `X`, a carrier `Y` passed through `c`, a carrier `A`
passed through `c_A`, and a map `ρ : Y ⊗ A → Y`, read as the family `ρ_a = ρ(· ⊗ e_a)`. The
naturality of `ρ` for the passages, in the form `c (1 ⊗ ρ_a) c^* = ∑_(a') ρ_(a') ⊗ C_(a' a)` with
`C_(a' a)` the blocks of `c_A`, together with the passage of a point `z` through `Y` by blocks `B_b`
(`c (z ⊗ e) = ∑_b B_b e ⊗ z_b`), gives
`Tr((L_z ⊗ 1)(1 ⊗ ρ_a) r(T)) = ∑_(b, a') Tr(B_b ρ_(a')) Tr(L_(z_b) C_(a' a) R_(T η))`
(`trace_leftAction_act`). When `Tr(B_b ρ_(a')) = h^{-1} ε(a')` for every `b`, `a'`, the counit `ε`
of `A` passes the reference (`∑_(a') ε(a') C_(a' a) = ε(a) 1`) and the `z_b` sum to the unit, this
is `h^{-1} ε(a) Tr T` (`trace_leftAction_act_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {Y : Type} [Fintype Y] [DecidableEq Y] {c : Matrix (Y × X) (X × Y) ℂ}
  {A : Type} [Fintype A] [DecidableEq A] {ι : Type} [Fintype ι]

/-- The action of `e_a` by a map `ρ : Y ⊗ A → Y`. -/
def actAt (ρ : Matrix Y (Y × A) ℂ) (a : A) : Matrix Y Y ℂ := Matrix.of fun v₀ v => ρ v₀ (v, a)

/-- The block `C_(a' a)` of a passage `c_A : X ⊗ A → A ⊗ X`, an operator on `X`. -/
def passBlock (cA : Matrix (A × X) (X × A) ℂ) (a' a : A) : Matrix X X ℂ :=
  Matrix.of fun x' x => cA (a', x') (x, a)

variable (passMul : ∀ y' v x y'' y, ∑ t, c (y', v) (t, y) * m t (x, y'') =
    ∑ y₁, ∑ s, ∑ t, c (y₁, s) (y'', y) * c (y', t) (x, y₁) * m v (t, s))
  {z : Matrix X Unit ℂ} {B : ι → Matrix Y Y ℂ} {zb : ι → Matrix X Unit ℂ}
  (hz : ∀ e : Matrix Y Unit ℂ, c * (z ⊗ₖ e) = ∑ b, (B b * e) ⊗ₖ zb b)
  {ρ : Matrix Y (Y × A) ℂ} {cA : Matrix (A × X) (X × A) ℂ}
  (hρ : ∀ a, c * ((1 : Matrix X X ℂ) ⊗ₖ actAt ρ a) * cᴴ =
    ∑ a', actAt ρ a' ⊗ₖ passBlock cA a' a)

include passMul hz hρ in
/-- **The trace of a passing position against the action of `e_a`.** -/
theorem trace_leftAction_act (cu : cᴴ * c = 1) (cu' : c * cᴴ = 1) (a : A) (R : Matrix X X ℂ) :
    ((frobeniusLeftAction m z ⊗ₖ (1 : Matrix Y Y ℂ)) * (((1 : Matrix X X ℂ) ⊗ₖ actAt ρ a) *
      (cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ R) * c))).trace =
      ∑ b, ∑ a', (B b * actAt ρ a').trace *
        (frobeniusLeftAction m (zb b) * passBlock cA a' a * R).trace := by
  have hpl := pass_leftAction passMul hz
  set Lz := frobeniusLeftAction m z ⊗ₖ (1 : Matrix Y Y ℂ)
  set Ya := (1 : Matrix X X ℂ) ⊗ₖ actAt ρ a
  set R' := (1 : Matrix Y Y ℂ) ⊗ₖ R
  have k : c * (Lz * Ya * cᴴ * R') = (c * Lz * cᴴ) * (c * Ya * cᴴ) * R' := by
    calc c * (Lz * Ya * cᴴ * R') = c * Lz * (cᴴ * c) * Ya * cᴴ * R' := by
          rw [cu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hz' : c * Lz * cᴴ = ∑ b, B b ⊗ₖ frobeniusLeftAction m (zb b) := by
    rw [hpl, Matrix.mul_assoc, cu', Matrix.mul_one]
  rw [show Lz * (Ya * (cᴴ * R' * c)) = (Lz * Ya * cᴴ * R') * c by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm, k, hz', hρ, Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.trace_kronecker]

variable (laws : SpecialDaggerFrobeniusMatrix m η 1)

include passMul hz hρ laws in
/-- **The rank fraction against the action**: `Tr((L_z ⊗ 1)(1 ⊗ ρ_a) r(T)) = h^{-1} ε(a) Tr T`. -/
theorem trace_leftAction_act_eq (cu : cᴴ * c = 1) (cu' : c * cᴴ = 1) {h : ℂ} {ε : A → ℂ}
    (hd : ∀ b a', (B b * actAt ρ a').trace = h⁻¹ * ε a')
    (hcounit : ∀ a, ∑ a', ε a' • passBlock cA a' a = ε a • (1 : Matrix X X ℂ))
    (hsum : ∑ b, zb b = η) (a : A) {T : Matrix X X ℂ} (hT : T ∈ regularAlg m laws) :
    ((frobeniusLeftAction m z ⊗ₖ (1 : Matrix Y Y ℂ)) * (((1 : Matrix X X ℂ) ⊗ₖ actAt ρ a) *
      openedRight m η c T)).trace = h⁻¹ * ε a * T.trace := by
  unfold openedRight
  rw [trace_leftAction_act passMul hz hρ cu cu']
  have inner : ∀ b, ∑ a', (B b * actAt ρ a').trace *
      (frobeniusLeftAction m (zb b) * passBlock cA a' a * frobRight m (T * η)).trace =
      h⁻¹ * ε a * (frobeniusLeftAction m (zb b) * frobRight m (T * η)).trace := by
    intro b
    have e : ∑ a', ε a' • (frobeniusLeftAction m (zb b) * passBlock cA a' a * frobRight m (T * η)) =
        ε a • (frobeniusLeftAction m (zb b) * frobRight m (T * η)) := by
      calc ∑ a', ε a' • (frobeniusLeftAction m (zb b) * passBlock cA a' a * frobRight m (T * η))
          = frobeniusLeftAction m (zb b) * ((∑ a', ε a' • passBlock cA a' a) * frobRight m (T * η)) := by
            simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
        _ = _ := by rw [hcounit, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
    calc ∑ a', (B b * actAt ρ a').trace *
          (frobeniusLeftAction m (zb b) * passBlock cA a' a * frobRight m (T * η)).trace
        = h⁻¹ * (∑ a', ε a' • (frobeniusLeftAction m (zb b) * passBlock cA a' a *
            frobRight m (T * η))).trace := by
          rw [Matrix.trace_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [hd, Matrix.trace_smul, smul_eq_mul]
          ring
      _ = _ := by rw [e, Matrix.trace_smul, smul_eq_mul]; ring
  rw [Finset.sum_congr rfl fun b _ => inner b]
  rw [← Finset.mul_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, ← frobeniusLeftAction_sum m Finset.univ,
    hsum, show frobeniusLeftAction m η = 1 from laws.leftUnit, Matrix.one_mul, frobRight_eq_rightAction,
    trace_rightAction laws, ← IntertwinesRightProduct.eq_leftAction laws.leftUnit (Matrix.mul_one T) hT]

/-- **The naturality of an action in block form**: if `c₁ (1 ⊗ ρ) = (ρ ⊗ 1) c₁₂` for the successive
passage `c₁₂` (first `Y₁`, then `Y₂`), then `c₁ (1 ⊗ ρ_a) c₁^* = ∑_(a') ρ_(a') ⊗ C_(a' a)`. -/
theorem act_conj_of_natural {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
    {c₁ : Matrix (Y₁ × X) (X × Y₁) ℂ} {c₂ : Matrix (Y₂ × X) (X × Y₂) ℂ} (cu' : c₁ * c₁ᴴ = 1)
    {ρ : Matrix Y₁ (Y₁ × Y₂) ℂ}
    (nat : c₁ * ((1 : Matrix X X ℂ) ⊗ₖ ρ) = (ρ ⊗ₖ (1 : Matrix X X ℂ)) * successiveCarrierPassage c₁ c₂)
    (a : Y₂) :
    c₁ * ((1 : Matrix X X ℂ) ⊗ₖ actAt ρ a) * c₁ᴴ = ∑ a', actAt ρ a' ⊗ₖ passBlock c₂ a' a := by
  have key : c₁ * ((1 : Matrix X X ℂ) ⊗ₖ actAt ρ a) = (∑ a', actAt ρ a' ⊗ₖ passBlock c₂ a' a) * c₁ := by
    ext ⟨v₀, x₀⟩ ⟨x, v⟩
    have h := congrFun (congrFun nat (v₀, x₀)) (x, (v, a))
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, successiveCarrierPassage_apply] at h
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, mul_ite, mul_zero, actAt, passBlock, Matrix.of_apply, Matrix.sum_apply]
    rw [h]
    refine Finset.sum_congr rfl fun v'' _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun a' _ => by ring
  rw [key, Matrix.mul_assoc, cu', Matrix.mul_one]

/-- **The counit of a carrier passes the reference**: from the unit passing `cᴴ`,
`∑_(a') C_(a' a) = 1` for the blocks of `c`. -/
theorem sum_passBlock_of_unit {Y₂ : Type} [Fintype Y₂] [DecidableEq Y₂] {c : Matrix (Y₂ × X) (X × Y₂) ℂ}
    (hε : ∀ s y' b, ∑ y, (1 : ℂ) * cᴴ (s, y') (y, b) = if s = b then (1 : ℂ) else 0) (a : Y₂) :
    ∑ a', (1 : ℂ) • passBlock c a' a = (1 : ℂ) • (1 : Matrix X X ℂ) := by
  ext x' x
  have h := congrArg star (hε x a x')
  simp only [one_mul, Matrix.conjTranspose_apply, star_sum, star_star, apply_ite star, star_one,
    star_zero] at h
  simp only [one_smul, Matrix.sum_apply, passBlock, Matrix.of_apply, Matrix.one_apply]
  rw [h]
  by_cases e : x = x' <;> simp [e, Ne.symm]

end SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

namespace SymPlGH.Evaluation.Odd.Record

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The right action is linear in the acting element. -/
alias passRightAct_expand := SymPlGH.Evaluation.Odd.Record.passRightAct_eq_sum

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd.Fine

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V}
  {hp : V * Vᴴ ∈ regularAlg m laws}

namespace OpenedCarrierData

/-- The `a`-th column of a vector of `K ⊗ A`, a vector of `K`. -/
def colAt {Z : Type} (n : Matrix (X × Z) Unit ℂ) (a : Z) : Matrix X Unit ℂ := Matrix.of fun x _ => n (x, a) ()

/-- **The opened action `F(ρ)` evaluated at `n`**: `(1 ⊗ ρ) j (· ⊗ n) = ∑_a (1 ⊗ ρ_a) r(L_(n_a))`, with
`j` the multiplication map of the openings and `n_a` the `a`-th column of `n`. -/
theorem act_jMat_kronCol (D₁ D₂ : OpenedCarrierData laws std hV hp) (ρ : Matrix D₁.Y (D₁.Y × D₂.Y) ℂ)
    (n : Matrix (X × D₂.Y) Unit ℂ) :
    ((1 : Matrix X X ℂ) ⊗ₖ ρ) * jMat D₁ D₂ * kronCol (X × D₁.Y) n =
      ∑ a, ((1 : Matrix X X ℂ) ⊗ₖ actAt ρ a) *
        openedRight m η D₁.c (frobeniusLeftAction m (colAt n a)) := by
  have hR : ∀ a, openedRight m η D₁.c (frobeniusLeftAction m (colAt n a)) =
      ∑ x, n (x, a) () • Record.passRightAct (refRegAlgebra laws) D₁.recPass (Pi.single x 1) := by
    intro a
    rw [openedRight_eq_passRight D₁.c D₁.cu D₁.cu', leftAction_unit laws,
      Record.passRightAct_expand]
    rfl
  simp_rw [hR]
  ext ⟨x₀, v₀⟩ ⟨x₁, v₁⟩
  rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.sum_apply]
  simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    jMat, Record.jt, Matrix.of_apply, actAt, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, kronCol,
    Prod.mk.injEq, ite_and]
  simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
    congr 1; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end OpenedCarrierData

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V}
  {hp : V * Vᴴ ∈ regularAlg m laws}

namespace OpenedCarrierData

variable (D₁ D₂ : OpenedCarrierData laws std hV hp) (ρ : Matrix D₁.Y (D₁.Y × D₂.Y) ℂ)
  {ι : Type} [Fintype ι] {z : Matrix X Unit ℂ} {B : ι → Matrix D₁.Y D₁.Y ℂ} {zb : ι → Matrix X Unit ℂ}

/-- The tensor of the two isometries `W` applied to a Kronecker column is the Kronecker column of
    `D₂.W * n` composed with `D₁.W`. -/
theorem W_kron_kronCol (n : Matrix (Fin r × D₂.Y) Unit ℂ) :
    (D₁.W ⊗ₖ D₂.W) * kronCol (Fin r × D₁.Y) n = kronCol (X × D₁.Y) (D₂.W * n) * D₁.W := by
  rw [show D₁.W ⊗ₖ D₂.W = (D₁.W ⊗ₖ (1 : Matrix (X × D₂.Y) (X × D₂.Y) ℂ)) *
      ((1 : Matrix (Fin r × D₁.Y) (Fin r × D₁.Y) ℂ) ⊗ₖ D₂.W) by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
    Matrix.mul_assoc, kron_one_mul_kronCol, kron_mul_kronCol]

/-- Taking the column at `a` commutes with `D₂.W`, which acts on it as `V`. -/
theorem colAt_W (n : Matrix (Fin r × D₂.Y) Unit ℂ) (a : D₂.Y) : colAt (D₂.W * n) a = V * colAt n a := by
  ext x u
  simp only [colAt, Matrix.of_apply, Matrix.mul_apply, W, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

include laws in
/-- **Lemma 15.17 against an action, at a component**: for a point `z` passing `Y₁` with blocks
`B_b`, a natural action `ρ : Y₁ ⊗ Y₂ → Y₁` with `Tr(B_b ρ_(a')) = h^{-1} ε(a')`, a counit `ε` of `Y₂`
passing the reference, and the corner image `x` of `L_z`,
`Tr(l(x) F(ρ)(· ⊗ n)) = h^{-1} ∑_a ε(a) ⟨η, V n_a⟩` for every `n` of the opening of `Y₂`. -/
theorem trace_tensorMap_act
    (hz : ∀ e : Matrix D₁.Y Unit ℂ, D₁.c * (z ⊗ₖ e) = ∑ b, (B b * e) ⊗ₖ zb b)
    (hρ : ∀ a, D₁.c * ((1 : Matrix X X ℂ) ⊗ₖ actAt ρ a) * D₁.cᴴ =
      ∑ a', actAt ρ a' ⊗ₖ passBlock D₂.c a' a)
    {h : ℂ} {ε : D₂.Y → ℂ} (hd : ∀ b a', (B b * actAt ρ a').trace = h⁻¹ * ε a')
    (hcounit : ∀ a, ∑ a', ε a' • passBlock D₂.c a' a = ε a • (1 : Matrix X X ℂ))
    (hsum : ∑ b, zb b = η) (x : cornerAlg hV)
    (hx : (x : Matrix (Fin r) (Fin r) ℂ) = Vᴴ * frobeniusLeftAction m z * V)
    (n : Matrix (Fin r × D₂.Y) Unit ℂ) :
    (((x : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) *
      (((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ ρ) * tensorMap D₁ D₂ * kronCol (Fin r × D₁.Y) n)).trace =
      h⁻¹ * ∑ a, ε a * (ηᴴ * (V * colAt n a)) () () := by
  set Z := frobeniusLeftAction m z
  have hZ : Z ∈ regularAlg m laws := frobeniusLeftAction_intertwines m z laws.assoc
  have hpp : V * Vᴴ * (V * Vᴴ) = V * Vᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV.iso, Matrix.one_mul]
  have hVx : V * (x : Matrix (Fin r) (Fin r) ℂ) * Vᴴ = Z * (V * Vᴴ) := by
    rw [hx]
    calc V * (Vᴴ * Z * V) * Vᴴ = V * Vᴴ * Z * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
      _ = Z * (V * Vᴴ) * (V * Vᴴ) := by rw [hV.central Z hZ]
      _ = Z * (V * Vᴴ) := by rw [Matrix.mul_assoc, hpp]
  have hcomm : ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ ρ) * (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) =
      (Vᴴ ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) * ((1 : Matrix X X ℂ) ⊗ₖ ρ) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one,
      Matrix.one_mul]
  have e1 : (((x : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) *
      (((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ ρ) * tensorMap D₁ D₂ * kronCol (Fin r × D₁.Y) n)).trace =
      (((Z * (V * Vᴴ)) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) * (((1 : Matrix X X ℂ) ⊗ₖ ρ) * jMat D₁ D₂ *
        kronCol (X × D₁.Y) (D₂.W * n))).trace := by
    have h1 : ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ ρ) * tensorMap D₁ D₂ * kronCol (Fin r × D₁.Y) n =
        (Vᴴ ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) * (((1 : Matrix X X ℂ) ⊗ₖ ρ) * jMat D₁ D₂ *
          kronCol (X × D₁.Y) (D₂.W * n)) * D₁.W := by
      unfold tensorMap
      calc ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ ρ) *
            ((Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * jMat D₁ D₂ * (D₁.W ⊗ₖ D₂.W)) *
            kronCol (Fin r × D₁.Y) n
          = (((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ ρ) *
              (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ))) * jMat D₁ D₂ *
              ((D₁.W ⊗ₖ D₂.W) * kronCol (Fin r × D₁.Y) n) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hcomm, W_kron_kronCol]; simp only [Matrix.mul_assoc]
    have h2 : D₁.W * ((x : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) *
        (Vᴴ ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) = (Z * (V * Vᴴ)) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ) := by
      rw [W, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, hVx]
    rw [h1, ← h2]
    rw [show ((x : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) *
        ((Vᴴ ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) * (((1 : Matrix X X ℂ) ⊗ₖ ρ) * jMat D₁ D₂ *
          kronCol (X × D₁.Y) (D₂.W * n)) * D₁.W) =
        (((x : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) *
          (Vᴴ ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) * (((1 : Matrix X X ℂ) ⊗ₖ ρ) * jMat D₁ D₂ *
          kronCol (X × D₁.Y) (D₂.W * n))) * D₁.W by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [e1, act_jMat_kronCol, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  set w := colAt (D₂.W * n) a
  set T := frobeniusLeftAction m w
  have hT : T ∈ regularAlg m laws := frobeniusLeftAction_intertwines m w laws.assoc
  have hTp : T * (V * Vᴴ) ∈ regularAlg m laws := (regularAlg m laws).mul_mem hT hp
  have e2 : ((Z * (V * Vᴴ)) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) * (((1 : Matrix X X ℂ) ⊗ₖ actAt ρ a) *
      openedRight m η D₁.c T) = (Z ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) * (((1 : Matrix X X ℂ) ⊗ₖ actAt ρ a) *
      openedRight m η D₁.c (T * (V * Vᴴ))) := by
    rw [openedRight_mul laws D₁.cu' hT, D₁.pass, mul_kron_one Z (V * Vᴴ)]
    simp only [Matrix.mul_assoc]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
  have hw' : w = V * colAt n a := by simp only [w, colAt_W]
  have hw : V * Vᴴ * w = w := by
    rw [hw', ← Matrix.mul_assoc, Matrix.mul_assoc V, hV.iso, Matrix.mul_one]
  have htr : (T * (V * Vᴴ)).trace = (ηᴴ * w) () () := by
    have hpT : V * Vᴴ = frobeniusLeftAction m (V * Vᴴ * η) :=
      IntertwinesRightProduct.eq_leftAction laws.leftUnit (Matrix.mul_one _) hp
    rw [Matrix.trace_mul_comm, hpT, ← leftAction_leftAction laws, ← hpT, hw, std]
  rw [e2, trace_leftAction_act_eq D₁.passMul hz hρ laws D₁.cu D₁.cu' hd hcounit hsum a hTp, htr, hw']
  ring

end OpenedCarrierData

end SymPlGH.Evaluation.Odd.Fine
