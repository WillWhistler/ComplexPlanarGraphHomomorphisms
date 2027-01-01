module

public import SymPlGH.Paper.Section15StepsBundlesLongerJoin
public import SymPlGH.Paper.Section15StepsBundlesObject
public import SymPlGH.Paper.Section15StepsBundlesLiftTauLaws

/-!
# Section 15.11, Lemma 15.56 (vi): the wires that the further lists do not touch, and the passages beside `ℛ`

A wire `W` that is the same over `𝒩` and over `𝒩' = 𝒩 ⊗ ℛ` (a string of fine classes, an object of grade zero) is read
through the insertion `w ↦ w ⊗ 𝟙` of the unit of `ℛ`; `ℛ` passes it by `Φ_W`. With the unit laws of `ℛ` and the unit
carried across the passages:

* `joinProd_unit_left`: `g_{WA} = α (1_W ⊗ g_A)`; `joinProd_unit_right`: `g_{AW}` through `Φ_W`;
* `joinProd_unit_unit`: two such wires together are again such a wire;
* `JoinRule.unlifted`: a map between two such wires is beside `ℛ`;
* `JoinRule.of_passBeside`: a wire `U` that the further lists do not touch passes a string over `𝒩'` as over `𝒩`
  followed by its passage through `ℛ` (`PassBeside`); then its passage is beside `ℛ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Units

variable {R : Type} [Fintype R] [DecidableEq R] {m : Matrix R (R × R) ℂ}
  {A A' B B' V W U E E' : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype B]
  [DecidableEq B] [Fintype B'] [DecidableEq B'] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype U] [DecidableEq U] [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']

variable (m) in
/-- The unit law of `m` on the left, in entries. -/
def LeftUnitLaw : Prop := ∀ z y : R, ∑ x, m z (x, y) = if z = y then 1 else 0

variable (m) in
/-- The unit law of `m` on the right, in entries. -/
def RightUnitLaw : Prop := ∀ z x : R, ∑ y, m z (x, y) = if z = x then 1 else 0

variable (R) in
/-- **The insertion of the unit of `ℛ`**, `w ↦ w ⊗ 𝟙`. -/
abbrev unitJoin (W : Type) [DecidableEq W] : Matrix (W × R) W ℂ := vecInsR (X := W) (fun _ : R => (1 : ℂ))

theorem unitJoin_apply (w w' : W) (r : R) : unitJoin R W (w, r) w' = if w = w' then 1 else 0 := by
  simp [vecInsR]

/-- **A wire that the lists do not touch, on the left of a product**: `g_{WA} = α (1_W ⊗ g_A)`. -/
theorem joinProd_unit_left (hl : LeftUnitLaw m) (gA : Matrix (A × R) A' ℂ) (ΦA : Matrix (A × R) (R × A) ℂ)
    (hu : UnitAcross ΦA) :
    joinProd m (unitJoin R W) gA ΦA = Carrier.assocMat W A R * ((1 : Matrix W W ℂ) ⊗ₖ gA) := by
  ext ⟨⟨w, a⟩, r⟩ ⟨w', a'⟩
  rw [Carrier.assocMat_mul_apply]
  simp only [joinProd, Matrix.mul_apply, Fintype.sum_prod_type, longMul_apply, kroneckerMap_apply, unitJoin_apply,
    Matrix.one_apply, ite_mul, zero_mul, mul_ite, mul_zero, one_mul, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  split_ifs with hw
  · calc ∑ ra, ∑ a₁, ∑ rb, (∑ x, ΦA (a, x) (ra, a₁) * m r (x, rb)) * gA (a₁, rb) a'
        = ∑ ra, ∑ a₁, ∑ rb, ∑ x, ΦA (a, x) (ra, a₁) * m r (x, rb) * gA (a₁, rb) a' :=
          Finset.sum_congr rfl fun ra _ => Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun rb _ =>
            Finset.sum_mul _ _ _
      _ = ∑ a₁, ∑ rb, ∑ x, ∑ ra, ΦA (a, x) (ra, a₁) * m r (x, rb) * gA (a₁, rb) a' := join_sum4_first _
      _ = ∑ a₁, ∑ rb, ∑ x, (∑ ra, ΦA (a, x) (ra, a₁)) * m r (x, rb) * gA (a₁, rb) a' :=
          Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun rb _ => Finset.sum_congr rfl fun x _ => by
            rw [Finset.sum_mul, Finset.sum_mul]
      _ = ∑ a₁, ∑ rb, ∑ x, (if a = a₁ then (1 : ℂ) else 0) * m r (x, rb) * gA (a₁, rb) a' :=
          Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun rb _ => Finset.sum_congr rfl fun x _ => by
            rw [hu a x a₁]
      _ = ∑ rb, (∑ x, m r (x, rb)) * gA (a, rb) a' := by
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
            Finset.mem_univ, ite_true, Finset.sum_mul]
      _ = gA (a, r) a' := by
          simp only [hl r, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · rfl

/-- **A wire that the lists do not touch, on the right of a product**: `g_{AW} = (1 ⊗ Φ_W)(g_A ⊗ 1)`, in entries. -/
theorem joinProd_unit_right (hr : RightUnitLaw m) (gA : Matrix (A × R) A' ℂ) (ΦW : Matrix (W × R) (R × W) ℂ)
    (a : A) (w : W) (r : R) (a' : A') (w' : W) :
    joinProd m gA (unitJoin R W) ΦW ((a, w), r) (a', w') = ∑ ra, ΦW (w, r) (ra, w') * gA (a, ra) a' := by
  simp only [joinProd, Matrix.mul_apply, Fintype.sum_prod_type, longMul_apply, kroneckerMap_apply, unitJoin_apply,
    Matrix.one_apply, ite_mul, zero_mul, mul_ite, mul_zero, one_mul, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  refine Finset.sum_congr rfl fun ra _ => ?_
  calc ∑ rb, (∑ x, ΦW (w, x) (ra, w') * m r (x, rb)) * gA (a, ra) a'
      = ∑ x, ΦW (w, x) (ra, w') * (∑ rb, m r (x, rb)) * gA (a, ra) a' := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
    _ = ΦW (w, r) (ra, w') * gA (a, ra) a' := by
        simp only [hr r, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **Two wires that the lists do not touch** are one: `g_{WV} = 𝟙`-insertion. -/
theorem joinProd_unit_unit (hl : LeftUnitLaw m) (ΦV : Matrix (V × R) (R × V) ℂ) (hu : UnitAcross ΦV) :
    joinProd m (unitJoin R W) (unitJoin R V) ΦV = unitJoin R (W × V) := by
  rw [joinProd_unit_left hl _ _ hu]
  ext ⟨⟨w, v⟩, r⟩ ⟨w', v'⟩
  rw [Carrier.assocMat_mul_apply]
  simp only [kroneckerMap_apply, unitJoin_apply, Matrix.one_apply, Prod.mk.injEq, ite_and]
  by_cases hv : v = v' <;> by_cases hw : w = w' <;> simp [hv, hw]

/-- **A map between wires that the lists do not touch is beside `ℛ`.** -/
theorem JoinRule.unlifted (f : Matrix V W ℂ) : JoinRule (unitJoin R W) (unitJoin R V) f f := by
  unfold JoinRule
  ext ⟨v, r⟩ w
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, unitJoin_apply, Matrix.one_apply]

/-- **A wire passing a string, over the longer lists as over `𝒩` followed by `ℛ`, passes it beside `ℛ`**: if
`(Γ ⊗ 1) c' = (c then B)(1 ⊗ Γ)` with `B = Φ_U^*`, `Φ_U` unitary, then `g_{EU} c' = (c ⊗ 1) g_{UE}`. -/
theorem JoinRule.of_passBeside (hl : LeftUnitLaw m) (hr : RightUnitLaw m) (Γ : Matrix (E × R) E' ℂ)
    (ΦE : Matrix (E × R) (R × E) ℂ) (huE : UnitAcross ΦE) (ΦU : Matrix (U × R) (R × U) ℂ) (hΦU : ΦU * ΦUᴴ = 1)
    {c' : Matrix (E' × U) (U × E') ℂ} {c : Matrix (E × U) (U × E) ℂ} (h : PassBeside Γ c' c ΦUᴴ) :
    JoinRule (joinProd m (unitJoin R U) Γ ΦE) (joinProd m Γ (unitJoin R U) ΦU) c c' := by
  unfold JoinRule
  rw [joinProd_unit_left hl Γ ΦE huE]
  have hP : joinProd m Γ (unitJoin R U) ΦU =
      (Matrix.of fun (p : (E × U) × R) (q : (E × R) × U) => if p.1.1 = q.1.1 then ΦU (p.1.2, p.2) (q.1.2, q.2)
        else 0) * (Γ ⊗ₖ (1 : Matrix U U ℂ)) := by
    ext ⟨⟨e, u⟩, r⟩ ⟨e', u'⟩
    rw [joinProd_unit_right hr]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, of_apply, kroneckerMap_apply, Matrix.one_apply, ite_mul, zero_mul,
      mul_ite, mul_zero, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero]
  unfold PassBeside at h
  rw [hP, Matrix.mul_assoc, h]
  ext ⟨⟨e, u⟩, r⟩ ⟨u₀, e₀⟩
  have hu' : ∀ (h : U) (r₀ : R), ∑ ra, ∑ u', ΦU (u, r) (ra, u') * star (ΦU (h, r₀) (ra, u')) =
      if u = h ∧ r = r₀ then 1 else 0 := by
    intro h r₀
    have e1 := congrFun (congrFun hΦU (u, r)) (h, r₀)
    simpa only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq] using e1
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, of_apply, kroneckerMap_apply, Matrix.one_apply,
    successiveCarrierPassage_apply, conjTranspose_apply, Carrier.assocMat, ite_mul, zero_mul, mul_ite, mul_zero,
    one_mul, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Prod.mk.injEq, ite_and]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [sum_perm5_front]
  refine Finset.sum_congr rfl fun e₂ _ => ?_
  have key : ∀ (r₀ : R) (h : U), ∑ ra, ∑ u', ΦU (u, r) (ra, u') * (c (e, h) (u₀, e₂) * star (ΦU (h, r₀) (ra, u')) *
      Γ (e₂, r₀) e₀) = c (e, h) (u₀, e₂) * Γ (e₂, r₀) e₀ * (if u = h ∧ r = r₀ then 1 else 0) := by
    intro r₀ h
    rw [← hu' h r₀, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ra _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [key, ite_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

end Units

end SymPlGH.Paper.Section15Steps
