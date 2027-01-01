module

public import SymPlGH.Paper.Section15StepsLiftsCupMaps

/-!
# Section 15.11, group D8: actions at the junctions, the cups of a leg and the realised unit

With lists adjoined, a string `T = S S'` of legs has, besides the two actions of the list algebra `𝒩`
on `𝒩 ⊗ T`, an action at the junction between `S` and `S'`: the element is carried past the letters
of `S` by the passages of the coarse label wires and multiplies there (`junctionAction`, the action
`r_i` of Lemmas 15.46 and 15.51 at the junction `i = |S|`).

* `strSplit`: the coordinates of `𝒩 ⊗ S S'` as `(𝒩 ⊗ S) ⊗ S'`.
* `junctionAction`: the action `r_i(η)` at the junction after `S`; it is unital, multiplicative in the
  opposite order, and commutes with the left action (`junctionAction_unit`, `junctionAction_mul`,
  `junctionAction_adjLeft_comm`); `junctionAt` is the same action on a string `T` given as `S S'`.
* `insertVec`: the insertion `η ↦ η ⊗ v` of a vector; it commutes with the left action.
* `cupMap`, `cupMap'`: the cups `η ↦ η ⊗ ∑ₓ ēₓ ⊗ eₓ` of `Vᵛ V` and `V Vᵛ` (Lemma 15.45); they commute
  with the left action.
* `nestedCup`, `realUnit`: the vector `𝗎_c = r₁(p_c) r₃(p_c) (1 ⊗ cup' ⊗ 1) cup` of `𝒩 ⊗ Vᵛ V Vᵛ V`,
  a cup inside a cup cut by the place at the first and at the third junction (Lemma 15.46); it
  commutes with the left action.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
attribute [default_instance 101] Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted
open scoped Matrix Kronecker ComplexOrder

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q) {N : ℕ} (sort : Fin N → Bool)

local notation "G" => F.Tup sort

/-! ### The action at a junction -/

/-- The coordinates of `𝒩 ⊗ S S'` as `(𝒩 ⊗ S) ⊗ S'`. -/
def strSplit (S S' : List Bool) : (G × strType q (S ++ S')) ≃ (G × strType q S) × strType q S' :=
  (Equiv.prodCongr (Equiv.refl G) (strAppendEquiv S S')).trans (Equiv.prodAssoc _ _ _).symm

/-- **The action `r_i(η)` at the junction after `S`** of the string `S S'`: the right action of `η`
on `𝒩 ⊗ S`, beside the identity of `S'`. -/
def junctionAction (S S' : List Bool) (η : G → ℂ) :
    Matrix (G × strType q (S ++ S')) (G × strType q (S ++ S')) ℂ :=
  (adjRight F sort (K.strCarrier S) η ⊗ₖ (1 : Matrix (strType q S') (strType q S') ℂ)).submatrix
    (strSplit sort S S') (strSplit sort S S')

theorem submatrix_equiv_mul {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (M M' : Matrix B B ℂ) :
    (M * M').submatrix e e = M.submatrix e e * M'.submatrix e e :=
  (Matrix.submatrix_mul_equiv M M' e e e).symm

theorem submatrix_equiv_one {A B : Type} [DecidableEq A] [DecidableEq B] (e : A ≃ B) :
    (1 : Matrix B B ℂ).submatrix e e = 1 :=
  Matrix.submatrix_one_equiv e

/-- The action at a junction is unital. -/
theorem junctionAction_unit (S S' : List Bool) :
    junctionAction K sort S S' (F.frameUnit sort) = 1 := by
  rw [junctionAction, adjRight_unit, Matrix.one_kronecker_one, submatrix_equiv_one]

/-- **The action at a junction is multiplicative in the opposite order.** -/
theorem junctionAction_mul (S S' : List Bool) (η η' : G → ℂ) :
    junctionAction K sort S S' (F.frameProd sort η η') = junctionAction K sort S S' η' * junctionAction K sort S S' η := by
  rw [junctionAction, junctionAction, junctionAction, adjRight_mul, ← submatrix_equiv_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one]

/-- The left action read in the coordinates `(𝒩 ⊗ S) ⊗ S'`. -/
theorem adjLeft_strSplit (S S' : List Bool) (η : G → ℂ) :
    adjLeft (Y := strType q (S ++ S')) F sort η =
      (adjLeft (Y := strType q S) F sort η ⊗ₖ (1 : Matrix (strType q S') (strType q S') ℂ)).submatrix
        (strSplit sort S S') (strSplit sort S S') := by
  ext ⟨z, t⟩ ⟨z', t'⟩
  simp only [adjLeft, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, strSplit,
    Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq, Equiv.prodAssoc_symm_apply]
  by_cases h : t = t'
  · subst h; simp
  · have h' : (strAppendEquiv S S' t).1 ≠ (strAppendEquiv S S' t').1 ∨
        (strAppendEquiv S S' t).2 ≠ (strAppendEquiv S S' t').2 := by
      by_contra hc
      push_neg at hc
      exact h ((strAppendEquiv S S').injective (Prod.ext hc.1 hc.2))
    rcases h' with h1 | h1 <;> simp [h, h1]

/-- **The action at a junction commutes with the left action.** -/
theorem junctionAction_adjLeft_comm (S S' : List Bool) (η η' : G → ℂ) :
    junctionAction K sort S S' η * adjLeft F sort η' = adjLeft F sort η' * junctionAction K sort S S' η := by
  rw [adjLeft_strSplit, junctionAction, ← submatrix_equiv_mul, ← submatrix_equiv_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, adjLeft_adjRight_comm]

/-- The action at the junction after `S`, on a string `T` written as `S S'`. -/
def junctionAt (S S' : List Bool) {T : List Bool} (h : S ++ S' = T) (η : G → ℂ) :
    Matrix (G × strType q T) (G × strType q T) ℂ :=
  h ▸ junctionAction K sort S S' η

theorem junctionAt_adjLeft_comm (S S' : List Bool) {T : List Bool} (h : S ++ S' = T) (η η' : G → ℂ) :
    junctionAt K sort S S' h η * adjLeft F sort η' = adjLeft F sort η' * junctionAt K sort S S' h η := by
  subst h
  exact junctionAction_adjLeft_comm K sort S S' η η'

/-! ### The cups of a leg and the realised unit -/

/-- **An insertion commutes with the left action.** -/
theorem insertVec_adjLeft {Y : Type} [Fintype Y] [DecidableEq Y] (v : Y → ℂ) (η : G → ℂ) :
    insertVec F sort v * listLeft F sort η = adjLeft F sort η * insertVec F sort v := by
  refine Matrix.ext fun a w => ?_
  obtain ⟨z, y⟩ := a
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [insertVec, adjLeft, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, zero_mul,
    mul_ite, mul_zero, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm, Finset.sum_eq_single y (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp [mul_comm]

variable (F) in
/-- **The cup of `V Vᵛ`**, `η ↦ η ⊗ ∑ₓ eₓ ⊗ ēₓ`, from `𝒩` to `𝒩 ⊗ V Vᵛ`. -/
def cupMap' : Matrix (G × strType q [true, false]) G ℂ := insertVec F sort (legCupVec [true, false] rfl)

/-- The cup of `Vᵛ V` commutes with the left action. -/
theorem cupMap_adjLeft (η : G → ℂ) :
    cupMap F (q := q) sort * listLeft F sort η = adjLeft F sort η * cupMap F sort :=
  insertVec_adjLeft sort _ η

/-- The cup of `V Vᵛ` commutes with the left action. -/
theorem cupMap'_adjLeft (η : G → ℂ) :
    cupMap' F (q := q) sort * listLeft F sort η = adjLeft F sort η * cupMap' F sort :=
  insertVec_adjLeft sort _ η

/-- The string `T_P = Vᵛ V Vᵛ V` of the realisation of a lift of a single wire. -/
abbrev realString : List Bool := [false, true, false, true]

/-- The vector `∑ₓ,ᵧ ēₓ ⊗ eᵧ ⊗ ēᵧ ⊗ eₓ` of `Vᵛ V Vᵛ V`, a cup inside a cup. -/
def nestedCupVec : strType q realString → ℂ :=
  fun t => if t.1 = t.2.2.2.1 ∧ t.2.1 = t.2.2.1 then 1 else 0

variable (F) in
/-- **A cup inside a cup**, `(1 ⊗ cup' ⊗ 1) cup`: `η ↦ η ⊗ ∑ₓ,ᵧ ēₓ ⊗ eᵧ ⊗ ēᵧ ⊗ eₓ`. -/
def nestedCup : Matrix (G × strType q realString) G ℂ := insertVec F sort nestedCupVec

/-- **The realised unit** `𝗎_c = r₁(p_c) r₃(p_c) (1 ⊗ cup' ⊗ 1) cup` (Lemma 15.46): the cup inside a cup,
cut by the place at the first and at the third junction of `Vᵛ V Vᵛ V`. -/
def realUnit (pc : G → ℂ) : Matrix (G × strType q realString) G ℂ :=
  junctionAt K sort [false] [true, false, true] (T := realString) rfl pc *
    junctionAt K sort [false, true, false] [true] (T := realString) rfl pc * nestedCup F sort

/-- The nested cup commutes with the left action. -/
theorem nestedCup_adjLeft (η : G → ℂ) :
    nestedCup F (q := q) sort * listLeft F sort η = adjLeft F sort η * nestedCup F sort :=
  insertVec_adjLeft sort _ η

/-- **The realised unit commutes with the left action.** -/
theorem realUnit_adjLeft (pc η : G → ℂ) :
    realUnit K sort pc * listLeft F sort η = adjLeft F sort η * realUnit K sort pc := by
  rw [realUnit, Matrix.mul_assoc, nestedCup_adjLeft, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (adjLeft F sort η),
    junctionAt_adjLeft_comm, ← Matrix.mul_assoc, junctionAt_adjLeft_comm]
  simp only [Matrix.mul_assoc]

end SymPlGH.Paper.Section15Steps
