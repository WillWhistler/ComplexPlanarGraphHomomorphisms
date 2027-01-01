module

public import SymPlGH.Evaluation.Odd.Structure.FrobeniusRanks
public import SymPlGH.Evaluation.Odd.Fine.RegularStandard
public import SymPlGH.Core.FrobeniusUnitRegularTrace

@[expose] public section

attribute [local simp] Function.swap

/-!
# An algebra in standard form (step 15.standard) and an idempotent of full rank (Lemma 15.37)

An algebra `ℳ` is given in coordinates: the space `X → ℂ` with its standard inner product, a product
`m : X ⊗ X → X` and a unit `u`, associative and unital. For `a ∈ ℳ`, `L_a` and `R_a` are the left and
the right multiplication (`frobeniusLeftAction`, `frobeniusRightAction`).

* `IsStandardForm m u`: the three hypotheses of step 15.standard: (i) `m m^* = 1`; (ii) the adjoint of
  every `L_x` is some `L_{x'}`; (iii) `‖1‖² = dim ℳ`.
* `IsStandardForm.sdf`: then `ℳ` is a special dagger Frobenius algebra (the adjoint `m^*` commutes with
  the left multiplications on the first factor).
* `IsStandardForm.unitValue`: the form `⟨1, a⟩` is the trace of `L_a`; `inner_eq_trace`: `⟨x, y⟩` is the
  trace of `L_x^* L_y`.
* `IsStandardForm.S2`: **(S2)** `Tr(m (A ⊗ 1) m^*) = Tr A`.
* `IsStandardForm.S3`: **(S3)**, for a central projection `f`: if `m (R_z ⊗ 1) m^* = c · 1` with
  `c ≠ 0`, then `Tr(L_f L_z) = c Tr(L_f)`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

variable {X : Type} [Fintype X] [DecidableEq X]

/-- **The three hypotheses of step 15.standard**, for an associative algebra with a unit on the
coordinates `X` with the standard inner product: (i) `m m^* = 1`; (ii) the adjoint of every left
multiplication is a left multiplication; (iii) `‖1‖² = dim ℳ`. -/
structure IsStandardForm (m : Matrix X (X × X) ℂ) (u : Matrix X Unit ℂ) : Prop where
  assoc : m * multiplyFirstPair m = m * ((1 : Matrix X X ℂ) ⊗ₖ m)
  leftUnit : m * insertLeftUnit u = 1
  rightUnit : m * insertRightUnit u = 1
  special : m * mᴴ = 1
  adjoint : ∀ a : Matrix X Unit ℂ, ∃ a' : Matrix X Unit ℂ,
    (frobeniusLeftAction m a)ᴴ = frobeniusLeftAction m a'
  norm : (uᴴ * u) () () = Fintype.card X

namespace IsStandardForm

variable {m : Matrix X (X × X) ℂ} {u : Matrix X Unit ℂ} (h : IsStandardForm m u)

/-- The basis column `e_s`. -/
abbrev stdBasisCol (s : X) : Matrix X Unit ℂ := Matrix.single s () 1

theorem leftAction_basis_apply (s i j : X) : frobeniusLeftAction m (stdBasisCol s) i j = m i (s, j) := by
  rw [frobeniusLeftAction_apply]
  simp [Matrix.single_apply]

include h in
/-- The adjoint of the product commutes with every left multiplication on the first factor:
`(L_y ⊗ 1) m^* = m^* L_y`. -/
theorem leftAction_comul (y : Matrix X Unit ℂ) :
    (frobeniusLeftAction m y ⊗ₖ (1 : Matrix X X ℂ)) * mᴴ = mᴴ * frobeniusLeftAction m y := by
  obtain ⟨y', hy'⟩ := h.adjoint y
  have hint := frobeniusLeftAction_intertwines m y' h.assoc
  change frobeniusLeftAction m y' * m = m * (frobeniusLeftAction m y' ⊗ₖ (1 : Matrix X X ℂ)) at hint
  have e := congrArg conjTranspose hint
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, ← hy',
    conjTranspose_conjTranspose] at e
  · exact e.symm

include h in
/-- **The Frobenius law** follows from the hypotheses. -/
theorem frobenius : mᴴ * m = multiplyFirstPair m * ((1 : Matrix X X ℂ) ⊗ₖ m)ᴴ := by
  ext ⟨p, q⟩ ⟨a, b⟩
  have e := congrFun (congrFun (h.leftAction_comul (stdBasisCol a)) (p, q)) b
  have lhs_e : ((frobeniusLeftAction m (stdBasisCol a) ⊗ₖ (1 : Matrix X X ℂ)) * mᴴ) (p, q) b =
      ∑ s, m p (a, s) * star (m b (s, q)) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single q]
    · simp [Matrix.kroneckerMap_apply, leftAction_basis_apply, Matrix.conjTranspose_apply]
    · intro t _ ht; simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm ht]
    · simp
  have rhs_e : (mᴴ * frobeniusLeftAction m (stdBasisCol a)) (p, q) b =
      ∑ i, star (m i (p, q)) * m i (a, b) := by
    rw [Matrix.mul_apply]
    simp [leftAction_basis_apply, Matrix.conjTranspose_apply]
  have goal_r : (multiplyFirstPair m * ((1 : Matrix X X ℂ) ⊗ₖ m)ᴴ) (p, q) (a, b) =
      ∑ s, m p (a, s) * star (m b (s, q)) := by
    rw [Matrix.mul_apply]
    rw [show (Finset.univ : Finset (X × (X × X))) = Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ) from rfl]
    rw [Finset.sum_product, Finset.sum_eq_single a]
    · rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single q]
      · simp [multiplyFirstPair, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]
      · intro t _ ht; simp [multiplyFirstPair, Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm ht]
      · simp
    · intro x _ hx
      refine Finset.sum_eq_zero fun w _ => ?_
      simp [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Ne.symm hx]
    · simp
  rw [Matrix.mul_apply, goal_r, ← lhs_e, e, rhs_e]
  simp [Matrix.conjTranspose_apply]

include h in
/-- **An algebra in standard form is a special dagger Frobenius algebra.** -/
theorem toSdf : SpecialDaggerFrobeniusMatrix m u 1 :=
  ⟨h.leftUnit, h.rightUnit, h.assoc, h.special, h.frobenius⟩

include h in
/-- **The form `⟨1, a⟩` is the trace of the left multiplication by `a`.** -/
theorem unitValue_eq_trace (a : Matrix X Unit ℂ) : (uᴴ * a) () () = (frobeniusLeftAction m a).trace :=
  frobeniusUnitValue_eq_leftTrace h.toSdf conjTranspose_one (Matrix.one_mul m)
    (by rw [one_kronecker_one, Matrix.mul_one]) (by rw [one_kronecker_one, Matrix.mul_one])
    (Matrix.one_mul u) (by rw [h.norm, Matrix.trace_one]) a (Matrix.one_mul a)

include h in
/-- **The inner product is the trace of `L_x^* L_y`**: `⟨x, y⟩ = Tr(L_x^* L_y)`. -/
theorem inner_eq_trace (x y : Matrix X Unit ℂ) :
    (xᴴ * y) () () = ((frobeniusLeftAction m x)ᴴ * frobeniusLeftAction m y).trace := by
  calc (xᴴ * y) () () = ((frobeniusLeftAction m x * u)ᴴ * y) () () := by rw [leftAction_unit h.toSdf]
    _ = (uᴴ * ((frobeniusLeftAction m x)ᴴ * y)) () () := by rw [conjTranspose_mul, Matrix.mul_assoc]
    _ = (uᴴ * (frobeniusLeftAction m (frobeniusPointAdjoint m u x) * y)) () () := by
        rw [leftAction_conjTranspose h.toSdf]
    _ = (frobeniusLeftAction m (frobeniusLeftAction m (frobeniusPointAdjoint m u x) * y)).trace :=
        h.unitValue_eq_trace _
    _ = _ := by rw [leftAction_leftAction h.toSdf, ← leftAction_conjTranspose h.toSdf]

include h in
/-- **(S2)** `Tr(m (A ⊗ 1) m^*) = Tr A` for every linear map `A` of `ℳ`. -/
theorem S2 (A : Matrix X X ℂ) : (m * (A ⊗ₖ (1 : Matrix X X ℂ)) * mᴴ).trace = A.trace :=
  trace_conj_left h.toSdf h.unitValue_eq_trace A

include h in
/-- **(S3)**, in the form that does not name the summands: if `m (R_z ⊗ 1) m^* = c · 1` with `c ≠ 0`,
then `Tr(L_f L_z) = c Tr(L_f)` for every central `f`; for `f` the unit of a simple summand of size
`n_β` this reads `n_β tr(z_β) = c n_β²`. -/
theorem S3 (z f : Matrix X Unit ℂ) (c : ℂ) (hc : c ≠ 0)
    (central : frobeniusLeftAction m f = frobeniusRightAction m f)
    (oneLeg : m * (frobeniusRightAction m z ⊗ₖ (1 : Matrix X X ℂ)) * mᴴ = c • 1) :
    (frobeniusLeftAction m f * frobeniusLeftAction m z).trace = c * (frobeniusLeftAction m f).trace := by
  have e := trace_leftAction_central_mul h.toSdf h.unitValue_eq_trace z f c⁻¹ (inv_ne_zero hc) central
    (by rw [inv_inv]; exact oneLeg)
  rw [← e, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

include h in
/-- **The adjoint of a right multiplication is the right multiplication by the point adjoint.** -/
theorem rightAction_conjTranspose (b : Matrix X Unit ℂ) :
    (frobRight m b)ᴴ = frobRight m (frobeniusPointAdjoint m u b) :=
  frobRight_conjTranspose h.toSdf h.unitValue_eq_trace b

include h in
/-- **The coproduct of the unit**: `m^*(1) = ∑_g e_g^♯ ⊗ e_g`, the sum over the basis. -/
theorem comul_unit :
    mᴴ * u = ∑ g, columnTensor (frobeniusPointAdjoint m u (stdBasisCol g)) (stdBasisCol g) := by
  ext ⟨a, b⟩ i
  have L : (mᴴ * u) (a, b) i = ∑ k, star (m k (a, b)) * u k () := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  have R : (∑ g, columnTensor (frobeniusPointAdjoint m u (stdBasisCol g)) (stdBasisCol g)) (a, b) i =
      ∑ k, star (m k (b, a)) * u k () := by
    rw [Matrix.sum_apply, Finset.sum_eq_single b]
    · simp [columnTensor, frobeniusPointAdjoint, Matrix.mul_apply, Matrix.conjTranspose_apply,
        leftAction_basis_apply]
    · intro g _ hg; simp [columnTensor, Matrix.single_apply, hg]
    · simp
  rw [L, R]
  have hc := unitValue_comm h.toSdf h.unitValue_eq_trace (stdBasisCol a) (stdBasisCol b)
  have e1 : ∀ x y : X, (uᴴ * (frobeniusLeftAction m (stdBasisCol x) * stdBasisCol y)) () () =
      ∑ k, star (u k ()) * m k (x, y) := by
    intro x y
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, leftAction_basis_apply, Matrix.single_apply]
  rw [e1, e1] at hc
  have := congrArg star hc
  simp only [star_sum, star_mul', star_star] at this
  calc ∑ k, star (m k (a, b)) * u k () = ∑ k, u k () * star (m k (a, b)) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = ∑ k, u k () * star (m k (b, a)) := this
    _ = _ := Finset.sum_congr rfl fun _ _ => mul_comm _ _

end IsStandardForm

/-! ### Lemma 15.37 (7f): an idempotent of full rank -/

section FullRank

variable {m : Matrix X (X × X) ℂ} {u : Matrix X Unit ℂ} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **A right module of `ℳ`** on a wire `Y`, `h ↦ h·a = act a h`, with an inner product for which
`⟨h a, h'⟩ = ⟨h, h' a^♯⟩`. -/
structure RightModule (m : Matrix X (X × X) ℂ) (u : Matrix X Unit ℂ) (Y : Type) [Fintype Y]
    [DecidableEq Y] where
  act : Matrix X Unit ℂ →ₗ[ℂ] Matrix Y Y ℂ
  mul : ∀ a b, act (frobeniusLeftAction m a * b) = act b * act a
  unit : act u = 1
  adj : ∀ a, (act a)ᴴ = act (frobeniusPointAdjoint m u a)

/-- **The multiplication `m_H : H ⊗ ℳ → H`**, `h ⊗ x ↦ h x`. -/
def RightModule.mulMat (H : RightModule m u Y) : Matrix Y (Y × X) ℂ :=
  Matrix.of fun y p => H.act (IsStandardForm.stdBasisCol p.2) y p.1

theorem basisCol_expand (x : Matrix X Unit ℂ) : x = ∑ g, x g () • IsStandardForm.stdBasisCol g := by
  ext i j
  simp [Matrix.sum_apply, Matrix.single_apply]

theorem RightModule.act_expand (H : RightModule m u Y) (x : Matrix X Unit ℂ) :
    H.act x = ∑ g, x g () • H.act (IsStandardForm.stdBasisCol g) := by
  conv_lhs => rw [basisCol_expand x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun g _ => map_smul _ _ _

/-- `m_H (v ⊗ x) = v x`. -/
theorem RightModule.mulMat_columnTensor (H : RightModule m u Y) (v : Matrix Y Unit ℂ)
    (x : Matrix X Unit ℂ) : H.mulMat * columnTensor v x = H.act x * v := by
  rw [H.act_expand x]
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, RightModule.mulMat, Matrix.of_apply,
    columnTensor_apply, Matrix.sum_mul, Matrix.sum_apply, Matrix.smul_mul, Matrix.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun (z : Y) (_ : z ∈ Finset.univ) => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun (g : X) (_ : g ∈ Finset.univ) => ?_
  cases j; ring

/-- `m_H^* v = ∑_g v e_g^♯ ⊗ e_g`. -/
theorem RightModule.mulMat_adjoint_mul (H : RightModule m u Y) (v : Matrix Y Unit ℂ) :
    H.mulMatᴴ * v = ∑ g, columnTensor (H.act (frobeniusPointAdjoint m u (IsStandardForm.stdBasisCol g)) * v)
      (IsStandardForm.stdBasisCol g) := by
  ext ⟨y, g⟩ i
  rw [Matrix.sum_apply, Finset.sum_eq_single g]
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RightModule.mulMat, Matrix.of_apply,
      columnTensor_apply, Matrix.single_apply, and_true, if_true, mul_one]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← H.adj, Matrix.conjTranspose_apply]
  · intro g' _ hg; simp [columnTensor_apply, Matrix.single_apply, hg]
  · simp

theorem ext_columnTensor {A B : Matrix (Y × X) (Y × X) ℂ}
    (h : ∀ y g, @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid A
      (columnTensor (IsStandardForm.stdBasisCol y) (IsStandardForm.stdBasisCol g)) =
      @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid B
      (columnTensor (IsStandardForm.stdBasisCol y) (IsStandardForm.stdBasisCol g))) :
    A = B := by
  refine Matrix.ext fun i p => ?_
  obtain ⟨y, g⟩ := p
  have e : ∀ M : Matrix (Y × X) (Y × X) ℂ,
      (M * columnTensor (IsStandardForm.stdBasisCol y) (IsStandardForm.stdBasisCol g)) i () = M i (y, g) := by
    intro M
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single g]
      · simp [columnTensor_apply]
      · intro b _ hb; simp [columnTensor_apply, Matrix.single_apply, Ne.symm hb]
      · simp
    · intro b _ hb
      exact Finset.sum_eq_zero fun c _ => by simp [columnTensor_apply, Matrix.single_apply, Ne.symm hb]
    · simp
  have hh := congrArg (fun M : Matrix (Y × X) Unit ℂ => M i ()) (h y g)
  exact (e A).symm.trans (hh.trans (e B))

end FullRank

/-! #### The two identities of (15.fullrank) -/

section Identities

variable {m : Matrix X (X × X) ℂ} {u : Matrix X Unit ℂ} {Y : Type} [Fintype Y] [DecidableEq Y]
  (h : IsStandardForm m u) (H : RightModule m u Y)

local notation "L" => frobeniusLeftAction m
local notation "e" => IsStandardForm.stdBasisCol
local notation "pa" => frobeniusPointAdjoint m u

include h in
theorem elem_assoc (x y z : Matrix X Unit ℂ) : L (L x * y) * z = L x * (L y * z) := by
  rw [leftAction_leftAction h.toSdf, Matrix.mul_assoc]

theorem frobeniusRightAction_mul_eq (q a : Matrix X Unit ℂ) : frobeniusRightAction m q * a = L a * q := by
  ext i j
  simp only [Matrix.mul_apply, frobeniusRightAction_apply, frobeniusLeftAction_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The selection `Y ⊗ ℳ → Y` of the coefficient at `e_g`. -/
def selMat (Y : Type) [DecidableEq Y] (g : X) : Matrix Y (Y × X) ℂ :=
  Matrix.of fun y p => if p.1 = y ∧ p.2 = g then 1 else 0

theorem RightModule.mulMat_eq_sum (H : RightModule m u Y) :
    H.mulMat = ∑ g, H.act (e g) * selMat Y g := by
  ext y ⟨z, g⟩
  rw [Matrix.sum_apply, Finset.sum_eq_single g]
  · rw [Matrix.mul_apply, Finset.sum_eq_single z]
    · simp [selMat, RightModule.mulMat]
    · intro b _ hb; simp [selMat, Ne.symm hb]
    · simp
  · intro b _ hb
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun c _ => by simp [selMat, Ne.symm hb]
  · simp

theorem selMat_kron_selMat (A : Matrix Y Y ℂ) (B : Matrix X X ℂ) (g g' : X) :
    selMat Y g * (A ⊗ₖ B) * (selMat Y g')ᴴ = B g g' • A := by
  ext y z
  rw [Matrix.mul_apply]
  rw [show (Finset.univ : Finset (Y × X)) = Finset.univ ×ˢ Finset.univ from rfl, Finset.sum_product,
    Finset.sum_eq_single z, Finset.sum_eq_single g']
  · rw [Matrix.mul_apply, show (Finset.univ : Finset (Y × X)) = Finset.univ ×ˢ Finset.univ from rfl,
      Finset.sum_product, Finset.sum_eq_single y, Finset.sum_eq_single g]
    · simp [selMat, Matrix.kroneckerMap_apply, mul_comm]
    · intro b _ hb; simp [selMat, hb, Ne.symm hb]
    · simp
    · intro b _ hb; exact Finset.sum_eq_zero fun c _ => by simp [selMat, hb, Ne.symm hb]
    · simp
  · intro b _ hb; simp [selMat, Matrix.conjTranspose_apply, hb, Ne.symm hb]
  · simp
  · intro b _ hb; exact Finset.sum_eq_zero fun c _ => by simp [selMat, Matrix.conjTranspose_apply, hb, Ne.symm hb]
  · simp

/-- `m_H (A ⊗ B) m_H^*`, expanded: `∑_{g,g'} B_{g g'} act(e_g) A act(e_{g'})^*`. -/
theorem RightModule.mulMat_kron_adjoint (H : RightModule m u Y) (A : Matrix Y Y ℂ) (B : Matrix X X ℂ) :
    H.mulMat * (A ⊗ₖ B) * H.mulMatᴴ =
      ∑ g, ∑ g', B g g' • (H.act (e g) * A * (H.act (e g'))ᴴ) := by
  rw [H.mulMat_eq_sum, conjTranspose_sum, Matrix.sum_mul, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun g' _ => ?_
  rw [conjTranspose_mul]
  calc H.act (e g) * selMat Y g * (A ⊗ₖ B) * ((selMat Y g')ᴴ * (H.act (e g'))ᴴ)
      = H.act (e g) * (selMat Y g * (A ⊗ₖ B) * (selMat Y g')ᴴ) * (H.act (e g'))ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [selMat_kron_selMat, Matrix.mul_smul, Matrix.smul_mul]

include h in
theorem leftAction_injective {a b : Matrix X Unit ℂ} (hab : L a = L b) : a = b := by
  rw [← leftAction_unit h.toSdf a, ← leftAction_unit h.toSdf b, hab]

include h in
theorem leftAction_rightAction (q w : Matrix X Unit ℂ) :
    L (frobeniusRightAction m q * w) = L w * L q := by
  rw [frobeniusRightAction_mul_eq, leftAction_leftAction h.toSdf]

theorem leftAction_mul_eq_column (x y : Matrix X Unit ℂ) : L x * y = m * columnTensor x y := by
  rw [frobeniusLeftAction, Matrix.mul_assoc, insertLeftUnit_mul_column]

theorem frobeniusRightAction_eq_frobRight (q : Matrix X Unit ℂ) :
    frobeniusRightAction m q = frobRight m q := by
  ext i j
  rw [frobeniusRightAction_apply]
  rfl

include h in
/-- `m^* z = ∑_c z e_c^♯ ⊗ e_c`. -/
theorem comul_eq (z : Matrix X Unit ℂ) :
    mᴴ * z = ∑ c, columnTensor (L z * pa (e c)) (e c) := by
  conv_lhs => rw [← leftAction_unit h.toSdf z, ← Matrix.mul_assoc, ← h.leftAction_comul z,
    Matrix.mul_assoc, h.comul_unit, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [kronecker_mul_columnTensor, Matrix.one_mul]

theorem RightModule.act_sum_basis (H : RightModule m u Y) (B : Matrix X X ℂ) (g' : X) :
    ∑ g, B g g' • H.act (e g) = H.act (B * e g') := by
  rw [H.act_expand (B * e g')]
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1
  simp [Matrix.mul_apply, Matrix.single_apply]

/-- **The multiplication restricted to `Hq ⊗ qℳ`**, `m_H (act q ⊗ L_q)`. -/
def RightModule.mulCut (H : RightModule m u Y) (q : Matrix X Unit ℂ) : Matrix Y (Y × X) ℂ :=
  H.mulMat * (H.act q ⊗ₖ L q)

include h in
theorem act_proj {q : Matrix X Unit ℂ} (hq : pa q = q) (hqq : L q * q = q) :
    (H.act q)ᴴ = H.act q ∧ H.act q * H.act q = H.act q ∧ (L q)ᴴ = L q ∧ L q * L q = L q := by
  refine ⟨by rw [H.adj, hq], by rw [← H.mul, hqq], by rw [leftAction_conjTranspose h.toSdf, hq], ?_⟩
  rw [← leftAction_leftAction h.toSdf, hqq]

include h in
/-- **The first identity of (15.fullrank)**: if `m (R_q ⊗ 1) m^* = c · 1` (for `c = 1/n_q`), then
`m_H m_H^* = c` on `H`, `m_H` restricted to `Hq ⊗ qℳ`. -/
theorem fullRank_left {q : Matrix X Unit ℂ} (hq : pa q = q) (hqq : L q * q = q) {c : ℂ}
    (oneLeg : m * (frobeniusRightAction m q ⊗ₖ (1 : Matrix X X ℂ)) * mᴴ = c • 1) :
    H.mulCut q * (H.mulCut q)ᴴ = c • 1 := by
  obtain ⟨hP, hPP, hL, hLL⟩ := act_proj h H hq hqq
  have step : H.mulCut q * (H.mulCut q)ᴴ = H.mulMat * (H.act q ⊗ₖ L q) * H.mulMatᴴ := by
    rw [RightModule.mulCut, conjTranspose_mul, conjTranspose_kronecker, hP, hL]
    rw [show H.mulMat * (H.act q ⊗ₖ L q) * ((H.act q ⊗ₖ L q) * H.mulMatᴴ) =
      H.mulMat * ((H.act q ⊗ₖ L q) * (H.act q ⊗ₖ L q)) * H.mulMatᴴ by simp only [Matrix.mul_assoc]]
    rw [← mul_kronecker_mul, hPP, hLL]
  rw [step, H.mulMat_kron_adjoint, Finset.sum_comm]
  have inner : ∀ g', ∑ g, (L q) g g' • (H.act (e g) * H.act q * (H.act (e g'))ᴴ) =
      H.act (L (pa (e g')) * (L q * e g')) := by
    intro g'
    rw [show (∑ g, (L q) g g' • (H.act (e g) * H.act q * (H.act (e g'))ᴴ)) =
        (∑ g, (L q) g g' • H.act (e g)) * H.act q * (H.act (e g'))ᴴ by
      rw [Matrix.sum_mul, Matrix.sum_mul]; simp only [Matrix.smul_mul]]
    rw [H.act_sum_basis, ← H.mul, ← Matrix.mul_assoc, hLL, H.adj, ← H.mul]
  simp only [inner]
  rw [← map_sum]
  have key : ∑ g', L (pa (e g')) * (L q * e g') = c • u := by
    have e1 : ∀ g', L (pa (e g')) * (L q * e g') =
        m * (frobeniusRightAction m q ⊗ₖ (1 : Matrix X X ℂ)) * columnTensor (pa (e g')) (e g') := by
      intro g'
      rw [Matrix.mul_assoc, kronecker_mul_columnTensor, Matrix.one_mul, ← leftAction_mul_eq_column,
        frobeniusRightAction_mul_eq, elem_assoc h]
    simp only [e1]
    rw [← Matrix.mul_sum, ← h.comul_unit, ← Matrix.mul_assoc, oneLeg, Matrix.smul_mul, Matrix.one_mul]
  rw [key, map_smul, H.unit]

/-- **The right action `ρ : Hq ⊗ qℳq → Hq`**, `h ⊗ x ↦ h x`. -/
def RightModule.rhoMat (H : RightModule m u Y) (q : Matrix X Unit ℂ) : Matrix Y (Y × X) ℂ :=
  H.mulMat * (H.act q ⊗ₖ (L q * frobeniusRightAction m q))

/-- **The left multiplication `λ : qℳq ⊗ qℳ → qℳ`**. -/
def lamMat (m : Matrix X (X × X) ℂ) (q : Matrix X Unit ℂ) : Matrix X (X × X) ℂ :=
  frobeniusLeftAction m q * m * ((frobeniusLeftAction m q * frobeniusRightAction m q) ⊗ₖ frobeniusLeftAction m q)

/-- The reassociation `(H ⊗ ℳ) ⊗ ℳ ← H ⊗ (ℳ ⊗ ℳ)`. -/
def reassocMat (Y X : Type) [DecidableEq Y] [DecidableEq X] : Matrix ((Y × X) × X) (Y × (X × X)) ℂ :=
  Matrix.of fun a b => if a.1.1 = b.1 ∧ a.1.2 = b.2.1 ∧ a.2 = b.2.2 then 1 else 0

theorem reassocMat_columnTensor (v : Matrix Y Unit ℂ) (a b : Matrix X Unit ℂ) :
    reassocMat Y X * columnTensor v (columnTensor a b) = columnTensor (columnTensor v a) b := by
  ext ⟨⟨y, x⟩, z⟩ i
  rw [Matrix.mul_apply, Finset.sum_eq_single (y, (x, z))]
  · simp [reassocMat, columnTensor_apply, mul_assoc]
  · rintro ⟨y', x', z'⟩ _ hb
    simp only [reassocMat, Matrix.of_apply]
    rw [ite_cond_eq_false _ _ (by simp only [eq_iff_iff, iff_false]; rintro ⟨rfl, rfl, rfl⟩; exact hb rfl), zero_mul]
  · simp

include h in
/-- **The second identity of (15.fullrank)**: on `Hq ⊗ qℳ`, `m_H^* m_H = (ρ ⊗ 1)(1 ⊗ λ^*)`. -/
theorem fullRank_right {q : Matrix X Unit ℂ} (hq : pa q = q) (hqq : L q * q = q) :
    (H.mulCut q)ᴴ * H.mulCut q =
      (H.rhoMat q ⊗ₖ (1 : Matrix X X ℂ)) * reassocMat Y X * ((1 : Matrix Y Y ℂ) ⊗ₖ (lamMat m q)ᴴ) *
        (H.act q ⊗ₖ L q) := by
  obtain ⟨hP, hPP, hL, hLL⟩ := act_proj h H hq hqq
  have hR : (frobeniusRightAction m q)ᴴ = frobeniusRightAction m q := by
    rw [frobeniusRightAction_eq_frobRight, h.rightAction_conjTranspose, hq]
  refine ext_columnTensor fun y g => ?_
  -- the left side
  have lhs : (H.mulCut q)ᴴ * H.mulCut q * columnTensor (e y) (e g) =
      ∑ c, columnTensor (H.act (L (L q * e g) * (L (pa (e c)) * q)) * e y) (L q * e c) := by
    rw [Matrix.mul_assoc, RightModule.mulCut, Matrix.mul_assoc, kronecker_mul_columnTensor,
      H.mulMat_columnTensor, conjTranspose_mul, conjTranspose_kronecker, hP, hL, Matrix.mul_assoc,
      H.mulMat_adjoint_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [kronecker_mul_columnTensor]
    congr 1
    have hz : L q * (L q * e g) = L q * e g := by rw [← Matrix.mul_assoc, hLL]
    rw [← Matrix.mul_assoc (H.act (L q * e g)), ← H.mul, ← Matrix.mul_assoc, ← H.mul, hz, ← Matrix.mul_assoc, ← H.mul]
  -- the right side
  have lam : (lamMat m q)ᴴ * (L q * e g) =
      ∑ c, columnTensor (frobeniusRightAction m q * (L q * (L (L q * e g) * pa (e c)))) (L q * e c) := by
    rw [lamMat, conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_mul, hL, hR,
      Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (L q) (L q), hLL, comul_eq h,
      Matrix.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [kronecker_mul_columnTensor, Matrix.mul_assoc]
  have hLL' : ∀ M : Matrix X X ℂ, L q * (L q * M) = L q * M := fun M => by
    rw [← Matrix.mul_assoc, hLL]
  have colsum : ∀ (v : Matrix Y Unit ℂ) (w : X → Matrix (X × X) Unit ℂ),
      columnTensor v (∑ c, w c) = ∑ c, columnTensor v (w c) := by
    intro v w
    ext ⟨a, b⟩ i
    simp [columnTensor_apply, Matrix.sum_apply, Finset.mul_sum]
  rw [lhs, Matrix.mul_assoc, kronecker_mul_columnTensor, Matrix.mul_assoc, kronecker_mul_columnTensor,
    Matrix.one_mul, lam, colsum, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.mul_assoc, reassocMat_columnTensor, kronecker_mul_columnTensor, Matrix.one_mul, RightModule.rhoMat,
    Matrix.mul_assoc, kronecker_mul_columnTensor, H.mulMat_columnTensor]
  congr 1
  conv_rhs => rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← H.mul, ← H.mul]
  refine congrArg (fun T => T * e y) (congrArg H.act ?_)
  apply leftAction_injective h
  simp only [leftAction_leftAction h.toSdf, leftAction_rightAction h, Matrix.mul_assoc, hLL, hLL']

include h in
/-- **Lemma 15.37 (7f)**, in the form with the one-leg identity `m (R_q ⊗ 1) m^* = n_q⁻¹ · 1`: the
multiplication `m_H : Hq ⊗ qℳ → H` satisfies (15.fullrank), `m_H m_H^* = 1/n_q` and
`m_H^* m_H = (ρ ⊗ 1)(1 ⊗ λ^*)`; in particular `n_q m_H^* m_H` is an orthogonal projection. -/
theorem idempotent_fullRank {q : Matrix X Unit ℂ} (hq : pa q = q) (hqq : L q * q = q) {nq : ℂ}
    (hn : nq ≠ 0)
    (oneLeg : m * (frobeniusRightAction m q ⊗ₖ (1 : Matrix X X ℂ)) * mᴴ = nq⁻¹ • 1) :
    H.mulCut q * (H.mulCut q)ᴴ = nq⁻¹ • 1 ∧
      (H.mulCut q)ᴴ * H.mulCut q =
        (H.rhoMat q ⊗ₖ (1 : Matrix X X ℂ)) * reassocMat Y X * ((1 : Matrix Y Y ℂ) ⊗ₖ (lamMat m q)ᴴ) *
          (H.act q ⊗ₖ L q) ∧
      (nq • ((H.mulCut q)ᴴ * H.mulCut q)) * (nq • ((H.mulCut q)ᴴ * H.mulCut q)) =
        nq • ((H.mulCut q)ᴴ * H.mulCut q) ∧
      (nq • ((H.mulCut q)ᴴ * H.mulCut q))ᴴ = star nq • ((H.mulCut q)ᴴ * H.mulCut q) := by
  have hl := fullRank_left h H hq hqq oneLeg
  refine ⟨hl, fullRank_right h H hq hqq, ?_, ?_⟩
  · rw [smul_mul_smul, show (H.mulCut q)ᴴ * H.mulCut q * ((H.mulCut q)ᴴ * H.mulCut q) =
        (H.mulCut q)ᴴ * (H.mulCut q * (H.mulCut q)ᴴ) * H.mulCut q by simp only [Matrix.mul_assoc],
      hl, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, smul_smul, mul_assoc, mul_inv_cancel₀ hn,
      mul_one]
  · rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose]

end Identities

end SymPlGH.Paper.Section15Steps
