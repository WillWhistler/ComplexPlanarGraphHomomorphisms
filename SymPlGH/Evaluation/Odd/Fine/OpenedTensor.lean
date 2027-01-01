module

public import SymPlGH.Evaluation.Odd.Fine.CarrierBim
public import SymPlGH.Evaluation.Odd.Record.BalancedMultiplication
public import SymPlGH.Evaluation.Odd.Chains.BalancedIso
public import SymPlGH.Evaluation.Odd.Chains.CyclicTrace

/-!
# The opening is monoidal at a component: `F(Y) ⊗_K F(Z) ≅ F(Y ⊗ Z)` Lemma 13.19, Lemma 13.25

Lemma 13.19 (the bimodule opening; `F` is a strong monoidal dagger functor that keeps the separability
idempotent of `A_L`), Lemma 13.25 (the tensor rule: for `f ⊗ f'` on `YZ` split by `δ`, the second
branch is moved past `F(Y)` by `χ_Y`, and the two completions are applied in parallel), Section 44 (the
balanced product), the proof of Lemma 15.16 (`W_r ⊗_N W_s = W_(r+s)`).

Coordinates: a special dagger Frobenius reference `m` with unit `η` on `X` with the standard form, a
component `p = V Vᴴ` of the reference, and two carriers opened at it through unitary passages `c₁`,
`c₂` natural for the product (`OpenedCarrierData`). The passage of the reference through `Y ⊗ Z` is
the successive passage `c₁₂` (first `Y`, then `Z`).

* `refRegAlgebra`, `refPassageOf`: the reference and a passage in the form of the record algebra;
  the right action of the opening is the transported right multiplication (`openedRight_eq_passRight`),
  an element of the reference is the left multiplication by its point (`leftMulR_eq_of_mem`).
* `OpenedCarrierData.tensor`: the opened carrier `F(Y ⊗ Z)` through `c₁₂`, given the product law
  and the passing of the component for `c₁₂`.
* `OpenedCarrierData.tensorMap`: the comparison
  `g = Wᴴ (m ⊗ 1)(1 ⊗ c₁ᴴ ⊗ 1)(W₁ ⊗ W₂)`, the multiplication map of the record (`Record.jt`)
  compressed to the component. It is a coisometry (the reference is special and `c₁` unitary), is
  balanced over the corner, and carries the outer actions (`tensorMap_coisometry`,
  `tensorMap_balanced`, `tensorMap_left`, `tensorMap_right`).
* `card_eq_trace_balancing`: `F(Z)` is free as a left module over the corner, of rank `|Z|`, so the
  balanced product has the dimension of `F(Y ⊗ Z)`.
* `OpenedCarrierData.tensorIso : F(Y) ⊗ F(Z) ≅ F(Y ⊗ Z)` in `BimCat`, by the generic
  `Chains.BimCat.isoOfCoisometry`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}

section Record

/-- In a special dagger Frobenius algebra, contracting the unit against the left input of the
    multiplication gives the identity. -/
theorem frobenius_unit_mul (laws : SpecialDaggerFrobeniusMatrix m η 1) (i b : X) :
    ∑ a, η a () * m i (a, b) = if i = b then 1 else 0 := by
  have h := congrFun (congrFun laws.leftUnit i) b
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type] at h
  rw [← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single b]
  · simp [insertLeftUnit, kroneckerMap_apply, Matrix.one_apply, mul_comm]
  · intro b' _ hb
    simp [insertLeftUnit, kroneckerMap_apply, Matrix.one_apply, hb]
  · simp

/-- **The reference as an algebra of the record**: the product `m` with the unit `η`. -/
def refRegAlgebra (laws : SpecialDaggerFrobeniusMatrix m η 1) : Record.RegAlgebra X ℂ where
  mul := m
  unit := fun i => η i ()
  unit_mul := frobenius_unit_mul laws

/-- The regular algebra of a special dagger Frobenius reference is associative. -/
theorem refRegAlgebra_assoc (laws : SpecialDaggerFrobeniusMatrix m η 1) :
    (refRegAlgebra laws).Assoc := by
  intro i a b c
  show ∑ t, m i (t, c) * m t (a, b) = ∑ t, m i (a, t) * m t (b, c)
  have h := congrFun (congrFun laws.assoc i) (a, (b, c))
  simp only [Matrix.mul_apply, multiplyFirstPair, Fintype.sum_prod_type, submatrix_apply,
    kroneckerMap_apply, id, Equiv.prodAssoc_symm_apply, Matrix.one_apply] at h
  have l : ∀ t, ∑ x, m i (t, x) * (m t (a, b) * if x = c then 1 else 0) =
      m i (t, c) * m t (a, b) := by
    intro t
    rw [Finset.sum_eq_single c (fun x _ hx => by simp [hx]) (by simp)]
    simp
  have r : ∑ x, ∑ y, m i (x, y) * ((if x = a then 1 else 0) * m y (b, c)) =
      ∑ t, m i (a, t) * m t (b, c) := by
    rw [Finset.sum_eq_single a (fun x _ hx => Finset.sum_eq_zero fun y _ => by simp [hx])
      (by simp)]
    simp
  simp only [l] at h
  rw [h, r]

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **A unitary passage as a passage of the record**, with inverse its adjoint. -/
def refPassageOf (c : Matrix (Y × X) (X × Y) ℂ) (cu : cᴴ * c = 1) (cu' : c * cᴴ = 1) :
    Record.RefPassage X Y ℂ where
  c := c
  cinv := cᴴ
  c_cinv := cu'
  cinv_c := cu

variable {laws : SpecialDaggerFrobeniusMatrix m η 1}

/-- Left multiplication in the reference regular algebra by `a` is the left Frobenius action of
    `a`. -/
theorem leftMulR_eq_frobeniusLeftAction (a : Matrix X Unit ℂ) :
    Record.leftMulR (refRegAlgebra laws) (fun g => a g ()) = frobeniusLeftAction m a := by
  ext i b
  simp only [Record.leftMulR, of_apply, frobeniusLeftAction, Matrix.mul_apply,
    insertLeftUnit, Fintype.sum_prod_type, kroneckerMap_apply, submatrix_apply, Matrix.one_apply, id]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single b (fun b' _ hb => by simp; exact fun h => absurd h hb) (by simp)]
  simp [refRegAlgebra, mul_comm]

/-- An element of the reference is the left multiplication by its point. -/
theorem leftMulR_eq_of_mem {T : Matrix X X ℂ} (hT : T ∈ regularAlg m laws) :
    Record.leftMulR (refRegAlgebra laws) (fun g => (T * η) g ()) = T := by
  rw [leftMulR_eq_frobeniusLeftAction]
  exact (IntertwinesRightProduct.eq_leftAction laws.leftUnit (Matrix.mul_one T) hT).symm

/-- **The right action of the opening is the transported right multiplication of the record.** -/
theorem openedRight_eq_passRight (c : Matrix (Y × X) (X × Y) ℂ) (cu : cᴴ * c = 1)
    (cu' : c * cᴴ = 1) (T : Matrix X X ℂ) :
    openedRight m η c T =
      Record.passRightAct (refRegAlgebra laws) (refPassageOf c cu cu') (fun g => (T * η) g ()) :=
  rfl

/-- A unitary passage `c` that passes the multiplication of the algebra passes its left action. -/
theorem passLeft_of_passMul' {c : Matrix (Y × X) (X × Y) ℂ} (cu : cᴴ * c = 1) (cu' : c * cᴴ = 1)
    (passMul : ∀ y' v x y'' y, ∑ t, c (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c (y₁, s) (y'', y) * c (y', t) (x, y₁) * m v (t, s)) :
    (refPassageOf c cu cu').PassLeft (refRegAlgebra laws) :=
  Record.passLeft_of_passMul _ _ fun y' v x y y'' => passMul y' v x y'' y

variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- **The successive passage is the cable of the record.** -/
theorem successiveCarrierPassage_eq_cable {c₁ : Matrix (Y × X) (X × Y) ℂ}
    {c₂ : Matrix (Z × X) (X × Z) ℂ} (cu₁ : c₁ᴴ * c₁ = 1) (cu₁' : c₁ * c₁ᴴ = 1)
    (cu₂ : c₂ᴴ * c₂ = 1) (cu₂' : c₂ * c₂ᴴ = 1) :
    successiveCarrierPassage c₁ c₂ = ((refPassageOf c₁ cu₁ cu₁').cable (refPassageOf c₂ cu₂ cu₂')).c := by
  ext ⟨⟨y, z⟩, v⟩ ⟨u, ⟨y', z'⟩⟩
  rw [Record.RefPassage.cable_c_apply]
  have h := congrFun (congrFun (passageBlock_successiveCarrierPassage c₁ c₂ v u) (y, z)) (y', z')
  simp only [passageBlock, Matrix.sum_apply, kroneckerMap_apply] at h
  rw [h]
  rfl

/-- The inverse of the cable of two unitary passages is the adjoint successive passage. -/
theorem cable_cinv_eq {c₁ : Matrix (Y × X) (X × Y) ℂ} {c₂ : Matrix (Z × X) (X × Z) ℂ}
    (cu₁ : c₁ᴴ * c₁ = 1) (cu₁' : c₁ * c₁ᴴ = 1) (cu₂ : c₂ᴴ * c₂ = 1) (cu₂' : c₂ * c₂ᴴ = 1) :
    ((refPassageOf c₁ cu₁ cu₁').cable (refPassageOf c₂ cu₂ cu₂')).cinv =
      (successiveCarrierPassage c₁ c₂)ᴴ := by
  rw [successiveCarrierPassage_eq_cable cu₁ cu₁' cu₂ cu₂']
  ext ⟨u, ⟨y', z'⟩⟩ ⟨⟨y, z⟩, v⟩
  rw [Record.RefPassage.cable_cinv_apply, conjTranspose_apply, Record.RefPassage.cable_c_apply,
    star_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [refPassageOf, conjTranspose_apply]

/-- **The right action of the opening of `Y ⊗ Z` is the transported right multiplication through
the cable.** -/
theorem openedRight_successive_eq {c₁ : Matrix (Y × X) (X × Y) ℂ} {c₂ : Matrix (Z × X) (X × Z) ℂ}
    (cu₁ : c₁ᴴ * c₁ = 1) (cu₁' : c₁ * c₁ᴴ = 1) (cu₂ : c₂ᴴ * c₂ = 1) (cu₂' : c₂ * c₂ᴴ = 1)
    (T : Matrix X X ℂ) :
    openedRight m η (successiveCarrierPassage c₁ c₂) T =
      Record.passRightAct (refRegAlgebra laws)
        ((refPassageOf c₁ cu₁ cu₁').cable (refPassageOf c₂ cu₂ cu₂')) (fun g => (T * η) g ()) := by
  unfold Record.passRightAct openedRight
  rw [cable_cinv_eq cu₁ cu₁' cu₂ cu₂', ← successiveCarrierPassage_eq_cable cu₁ cu₁' cu₂ cu₂']
  rfl

end Record

section Corner

variable {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V}
  {hp : V * Vᴴ ∈ regularAlg m laws}

include laws hp in
/-- **The trace of the corner is the matrix trace.** -/
theorem cornerTau_eq_trace (x : cornerAlg hV) :
    (cornerRefFrobenius hV).τ x = (x : Matrix (Fin r) (Fin r) ℂ).trace := by
  set T : regularAlg m laws := cornerIncl hV hp x with hT
  have hTv : (T : Matrix X X ℂ) = V * (x : Matrix (Fin r) (Fin r) ℂ) * Vᴴ := rfl
  have absorb : (T : Matrix X X ℂ) * (V * Vᴴ) = T := by
    rw [hTv]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, hV.iso, Matrix.one_mul]
  have e := tau_corner hV (matrixRefFrobenius (regularAlg m laws)) (cornerRefFrobenius hV) hp T absorb
  rw [hT, cornerLin_incl] at e
  rw [← e, regular_tau laws, hTv, Matrix.trace_mul_cycle, hV.iso, Matrix.one_mul]

namespace OpenedCarrierData

variable (D : OpenedCarrierData laws std hV hp)

/-- The range projection of the opening isometry is `V Vᴴ ⊗ₖ 1`. -/
theorem W_proj : D.W * D.Wᴴ = (V * Vᴴ) ⊗ₖ (1 : Matrix D.Y D.Y ℂ) := by
  rw [W_adj, W, ← mul_kronecker_mul, Matrix.one_mul]

/-- The opening isometry is an isometry. -/
theorem W_iso : D.Wᴴ * D.W = 1 := by
  rw [W_adj, W, ← mul_kronecker_mul, hV.iso, Matrix.one_mul, one_kronecker_one]

/-- The range of the opening commutes with the opened right action. -/
theorem proj_openedRight (T : Matrix X X ℂ) :
    D.W * D.Wᴴ * openedRight m η D.c T = openedRight m η D.c T * (D.W * D.Wᴴ) := by
  rw [W_proj, openedRight_eq_rightActM D.cu D.cu' D.passMul]
  exact kron_comm_rightActM laws hp _ _

/-- The opening isometry intertwines the right actions. -/
theorem W_right (T : Matrix X X ℂ) : D.W * D.rightW T = openedRight m η D.c T * D.W := by
  calc D.W * D.rightW T = D.W * D.Wᴴ * openedRight m η D.c T * D.W := by
        simp only [rightW, Matrix.mul_assoc]
    _ = openedRight m η D.c T * (D.W * D.Wᴴ * D.W) := by
        rw [D.proj_openedRight]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.mul_assoc, D.W_iso, Matrix.mul_one]

/-- The opening isometry intertwines the left actions of the regular algebra. -/
theorem W_left {T : Matrix X X ℂ} (hT : T ∈ regularAlg m laws) :
    D.W * ((Vᴴ * T * V) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) = (T ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * D.W := by
  rw [W, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, ← corner_right laws hV hT]

/-- The adjoint opening isometry intertwines the left actions of the regular algebra. -/
theorem left_Wadj {T : Matrix X X ℂ} (hT : T ∈ regularAlg m laws) :
    ((Vᴴ * T * V) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * D.Wᴴ = D.Wᴴ * (T ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) := by
  rw [W_adj, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, corner_left laws hV hT]

/-- The range projection fixes the opening isometry. -/
theorem proj_W : (V * Vᴴ) ⊗ₖ (1 : Matrix D.Y D.Y ℂ) * D.W = D.W := by
  rw [← W_proj, Matrix.mul_assoc, W_iso, Matrix.mul_one]

/-- The record passage of an opened carrier. -/
abbrev recPass : Record.RefPassage X D.Y ℂ := refPassageOf D.c D.cu D.cu'

/-- The recorded passage passes the left action of the regular algebra. -/
theorem recPass_passLeft : D.recPass.PassLeft (refRegAlgebra laws) :=
  passLeft_of_passMul' D.cu D.cu' D.passMul

variable (D₁ D₂ : OpenedCarrierData laws std hV hp)

/-- **The opened tensor carrier**: the opening of `Y ⊗ Z` through a passage `c₃` equal to the
successive passage. -/
def tensor (c₃ : Matrix ((D₁.Y × D₂.Y) × X) (X × (D₁.Y × D₂.Y)) ℂ)
    (hc : c₃ = successiveCarrierPassage D₁.c D₂.c)
    (passMul : ∀ y' v x y'' y, ∑ t, c₃ (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c₃ (y₁, s) (y'', y) * c₃ (y', t) (x, y₁) * m v (t, s))
    (pass : PassesCarrier m η c₃ (V * Vᴴ)) :
    OpenedCarrierData laws std hV hp where
  Y := D₁.Y × D₂.Y
  c := c₃
  cu := by rw [hc]; exact (successiveCarrierPassage_unitary D₁.c D₂.c D₁.cu D₁.cu' D₂.cu D₂.cu').1
  cu' := by rw [hc]; exact (successiveCarrierPassage_unitary D₁.c D₂.c D₁.cu D₁.cu' D₂.cu D₂.cu').2
  passMul := passMul
  pass := pass

/-- The multiplication map `(m ⊗ 1)(1 ⊗ c₁ᴴ ⊗ 1)` of the openings. -/
abbrev jMat : Matrix (X × (D₁.Y × D₂.Y)) ((X × D₁.Y) × (X × D₂.Y)) ℂ :=
  Record.jt (refRegAlgebra laws) D₁.recPass D₂.Y

/-- **The comparison of the openings at the component**: `Wᴴ (m ⊗ 1)(1 ⊗ c₁ᴴ ⊗ 1)(W₁ ⊗ W₂)`. -/
def tensorMap : Matrix (Fin r × (D₁.Y × D₂.Y)) ((Fin r × D₁.Y) × (Fin r × D₂.Y)) ℂ :=
  (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * jMat D₁ D₂ * (D₁.W ⊗ₖ D₂.W)

/-- The tensor comparison `jMat` is a coisometry. -/
theorem jMat_coisometry : jMat D₁ D₂ * (jMat D₁ D₂)ᴴ = 1 :=
  Record.jt_mul_conjTranspose _ _ laws.special rfl

/-- The tensor comparison `jMat` intertwines the left actions. -/
theorem jMat_left {T : Matrix X X ℂ} (hT : T ∈ regularAlg m laws) :
    jMat D₁ D₂ * ((T ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) ⊗ₖ (1 : Matrix (X × D₂.Y) (X × D₂.Y) ℂ)) =
      (T ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * jMat D₁ D₂ := by
  have h := Record.jt_left (Y' := D₂.Y) (refRegAlgebra laws) (refRegAlgebra_assoc laws) D₁.recPass
    D₁.recPass_passLeft (fun g => (T * η) g ())
  rw [leftMulR_eq_of_mem hT] at h
  exact h

/-- The tensor comparison matrix `jMat` is balanced for every element `T` of the regular algebra:
    right action on the first factor agrees with left action on the second. -/
theorem jMat_balanced {T : Matrix X X ℂ} (hT : T ∈ regularAlg m laws) :
    jMat D₁ D₂ * (openedRight m η D₁.c T ⊗ₖ (1 : Matrix (X × D₂.Y) (X × D₂.Y) ℂ)) =
      jMat D₁ D₂ * ((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ (T ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ))) := by
  have h := Record.jt_balanced (Y' := D₂.Y) (refRegAlgebra laws) (refRegAlgebra_assoc laws)
    D₁.recPass (fun g => (T * η) g ())
  rw [leftMulR_eq_of_mem hT] at h
  exact h

/-- The tensor comparison `jMat` intertwines the right actions. -/
theorem jMat_right (T : Matrix X X ℂ) :
    jMat D₁ D₂ * ((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ openedRight m η D₂.c T) =
      openedRight m η (successiveCarrierPassage D₁.c D₂.c) T * jMat D₁ D₂ := by
  have h := Record.jt_right (refRegAlgebra laws) (refRegAlgebra_assoc laws) D₁.recPass D₂.recPass
    D₂.recPass_passLeft (fun g => (T * η) g ())
  rw [openedRight_successive_eq D₁.cu D₁.cu' D₂.cu D₂.cu']
  exact h

/-- `J (p ⊗ 1 ⊗ p ⊗ 1) = (p ⊗ 1) J`: the multiplication map is supported on the component. -/
theorem jMat_proj :
    jMat D₁ D₂ * (((V * Vᴴ) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) ⊗ₖ ((V * Vᴴ) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ))) =
      ((V * Vᴴ) ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * jMat D₁ D₂ := by
  have split : ((V * Vᴴ) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) ⊗ₖ ((V * Vᴴ) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) =
      ((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ ((V * Vᴴ) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ))) *
        (((V * Vᴴ) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) ⊗ₖ (1 : Matrix (X × D₂.Y) (X × D₂.Y) ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have pp : V * Vᴴ * (V * Vᴴ) = V * Vᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV.iso, Matrix.one_mul]
  rw [split, ← Matrix.mul_assoc, ← jMat_balanced D₁ D₂ hp, D₁.pass, jMat_left D₁ D₂ hp,
    Matrix.mul_assoc, jMat_left D₁ D₂ hp, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul,
    pp]

/-- The range projection of `W₁ ⊗ₖ W₂` is the Kronecker product of the range projections. -/
theorem kron_W_proj :
    (D₁.W ⊗ₖ D₂.W) * (D₁.W ⊗ₖ D₂.W)ᴴ =
      ((V * Vᴴ) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) ⊗ₖ ((V * Vᴴ) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, W_proj, W_proj]

/-- The tensor comparison maps the tensor of the openings into the opening. -/
theorem jMat_W : ((V * Vᴴ) ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * jMat D₁ D₂ *
    (D₁.W ⊗ₖ D₂.W) = jMat D₁ D₂ * (D₁.W ⊗ₖ D₂.W) := by
  rw [← jMat_proj, Matrix.mul_assoc, ← mul_kronecker_mul, proj_W, proj_W]

/-- **The comparison is a coisometry.** -/
theorem tensorMap_coisometry : tensorMap D₁ D₂ * (tensorMap D₁ D₂)ᴴ = 1 := by
  have hVa : (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ))ᴴ =
      V ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ) := by
    rw [conjTranspose_kronecker, conjTranspose_conjTranspose, conjTranspose_one]
  unfold tensorMap
  rw [conjTranspose_mul, conjTranspose_mul, hVa]
  calc (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * jMat D₁ D₂ * (D₁.W ⊗ₖ D₂.W) *
        ((D₁.W ⊗ₖ D₂.W)ᴴ * ((jMat D₁ D₂)ᴴ * (V ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ))))
      = (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) *
          (jMat D₁ D₂ * ((D₁.W ⊗ₖ D₂.W) * (D₁.W ⊗ₖ D₂.W)ᴴ)) * (jMat D₁ D₂)ᴴ *
          (V ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) := by
        simp only [Matrix.mul_assoc]
    _ = (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) *
          ((V * Vᴴ) ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * (jMat D₁ D₂ * (jMat D₁ D₂)ᴴ) *
          (V ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) := by
        rw [kron_W_proj, jMat_proj]; simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [jMat_coisometry, Matrix.mul_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
          Matrix.one_mul, Matrix.one_mul, ← Matrix.mul_assoc, hV.iso, Matrix.one_mul, hV.iso,
          one_kronecker_one]

/-- **The comparison is balanced over the corner.** -/
theorem tensorMap_balanced {T : Matrix X X ℂ} (hT : T ∈ regularAlg m laws) :
    tensorMap D₁ D₂ * (D₁.rightW T ⊗ₖ (1 : Matrix (Fin r × D₂.Y) (Fin r × D₂.Y) ℂ)) =
      tensorMap D₁ D₂ * ((1 : Matrix (Fin r × D₁.Y) (Fin r × D₁.Y) ℂ) ⊗ₖ
        ((Vᴴ * T * V) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ))) := by
  have e1 : (D₁.W ⊗ₖ D₂.W) * (D₁.rightW T ⊗ₖ (1 : Matrix (Fin r × D₂.Y) (Fin r × D₂.Y) ℂ)) =
      (openedRight m η D₁.c T ⊗ₖ (1 : Matrix (X × D₂.Y) (X × D₂.Y) ℂ)) * (D₁.W ⊗ₖ D₂.W) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, W_right, Matrix.mul_one, Matrix.one_mul]
  have e2 : (D₁.W ⊗ₖ D₂.W) * ((1 : Matrix (Fin r × D₁.Y) (Fin r × D₁.Y) ℂ) ⊗ₖ
      ((Vᴴ * T * V) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ))) =
      ((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ (T ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ))) * (D₁.W ⊗ₖ D₂.W) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, W_left _ hT, Matrix.mul_one, Matrix.one_mul]
  unfold tensorMap
  calc (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * jMat D₁ D₂ * (D₁.W ⊗ₖ D₂.W) *
        (D₁.rightW T ⊗ₖ (1 : Matrix (Fin r × D₂.Y) (Fin r × D₂.Y) ℂ))
      = (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * (jMat D₁ D₂ *
          (openedRight m η D₁.c T ⊗ₖ (1 : Matrix (X × D₂.Y) (X × D₂.Y) ℂ))) * (D₁.W ⊗ₖ D₂.W) := by
        rw [Matrix.mul_assoc _ (D₁.W ⊗ₖ D₂.W), e1]; simp only [Matrix.mul_assoc]
    _ = (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * (jMat D₁ D₂ *
          ((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ (T ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)))) *
          (D₁.W ⊗ₖ D₂.W) := by rw [jMat_balanced D₁ D₂ hT]
    _ = _ := by rw [Matrix.mul_assoc _ (D₁.W ⊗ₖ D₂.W), e2]; simp only [Matrix.mul_assoc]

/-- **The comparison carries the left action of the corner.** -/
theorem tensorMap_left {T : Matrix X X ℂ} (hT : T ∈ regularAlg m laws) :
    tensorMap D₁ D₂ * (((Vᴴ * T * V) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) ⊗ₖ
      (1 : Matrix (Fin r × D₂.Y) (Fin r × D₂.Y) ℂ)) =
      ((Vᴴ * T * V) ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * tensorMap D₁ D₂ := by
  have e : (D₁.W ⊗ₖ D₂.W) * (((Vᴴ * T * V) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) ⊗ₖ
      (1 : Matrix (Fin r × D₂.Y) (Fin r × D₂.Y) ℂ)) =
      ((T ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) ⊗ₖ (1 : Matrix (X × D₂.Y) (X × D₂.Y) ℂ)) *
        (D₁.W ⊗ₖ D₂.W) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, W_left _ hT, Matrix.mul_one, Matrix.one_mul]
  have l : ((Vᴴ * T * V) ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) *
      (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) =
      (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) *
        (T ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, corner_left laws hV hT]
  unfold tensorMap
  calc (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * jMat D₁ D₂ * (D₁.W ⊗ₖ D₂.W) *
        (((Vᴴ * T * V) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) ⊗ₖ (1 : Matrix (Fin r × D₂.Y) (Fin r × D₂.Y) ℂ))
      = (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * (jMat D₁ D₂ *
          ((T ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) ⊗ₖ (1 : Matrix (X × D₂.Y) (X × D₂.Y) ℂ))) *
          (D₁.W ⊗ₖ D₂.W) := by
        rw [Matrix.mul_assoc _ (D₁.W ⊗ₖ D₂.W), e]; simp only [Matrix.mul_assoc]
    _ = (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) *
          (T ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * jMat D₁ D₂ * (D₁.W ⊗ₖ D₂.W) := by
        rw [jMat_left D₁ D₂ hT]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← l]; simp only [Matrix.mul_assoc]

/-- **The comparison carries the right action of the corner on the second factor to that of the
tensor carrier.** -/
theorem tensorMap_right (T : Matrix X X ℂ) :
    tensorMap D₁ D₂ * ((1 : Matrix (Fin r × D₁.Y) (Fin r × D₁.Y) ℂ) ⊗ₖ D₂.rightW T) =
      (V ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ))ᴴ *
        openedRight m η (successiveCarrierPassage D₁.c D₂.c) T *
        (V ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * tensorMap D₁ D₂ := by
  rw [conjTranspose_kronecker, conjTranspose_one]
  have e : (D₁.W ⊗ₖ D₂.W) * ((1 : Matrix (Fin r × D₁.Y) (Fin r × D₁.Y) ℂ) ⊗ₖ D₂.rightW T) =
      ((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ openedRight m η D₂.c T) * (D₁.W ⊗ₖ D₂.W) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, W_right, Matrix.mul_one, Matrix.one_mul]
  set ρ := openedRight m η (successiveCarrierPassage D₁.c D₂.c) T
  unfold tensorMap
  calc (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * jMat D₁ D₂ * (D₁.W ⊗ₖ D₂.W) *
        ((1 : Matrix (Fin r × D₁.Y) (Fin r × D₁.Y) ℂ) ⊗ₖ D₂.rightW T)
      = (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * (jMat D₁ D₂ *
          ((1 : Matrix (X × D₁.Y) (X × D₁.Y) ℂ) ⊗ₖ openedRight m η D₂.c T)) * (D₁.W ⊗ₖ D₂.W) := by
        rw [Matrix.mul_assoc _ (D₁.W ⊗ₖ D₂.W), e]; simp only [Matrix.mul_assoc]
    _ = (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * ρ *
          (((V * Vᴴ) ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * jMat D₁ D₂ *
            (D₁.W ⊗ₖ D₂.W)) := by
        rw [jMat_right D₁ D₂, jMat_W]; simp only [Matrix.mul_assoc]; rfl
    _ = (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * ρ *
          (V ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) *
          ((Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * jMat D₁ D₂ * (D₁.W ⊗ₖ D₂.W)) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (V ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ))
          (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)), ← mul_kronecker_mul, Matrix.one_mul]

/-- **The balanced product of the two openings has the dimension of the opening of `Y ⊗ Z`**: the
left action of the corner on `F(Z)` is `x ⊗ 1`, of trace `|Z| τ(x)`. -/
theorem card_eq_trace_balancing (c₃ hc passMul pass) :
    (Fintype.card (tensor D₁ D₂ c₃ hc passMul pass).letter.bim.ι : ℂ) =
      (D₁.letter.bim.balancing D₂.letter.bim (cornerRefFrobenius hV).toSeparability).trace := by
  rw [RefBimodule.trace_balancing_of_free_left _ _ _ (Fintype.card D₂.Y : ℂ)]
  · change (Fintype.card (Fin r × (D₁.Y × D₂.Y)) : ℂ) =
      Fintype.card D₂.Y * Fintype.card (Fin r × D₁.Y)
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
    push_cast; ring
  · intro x
    rw [letter_left]
    change ((Vᴴ * (Supported.pre x : Matrix X X ℂ) * V) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)).trace = _
    rw [Matrix.trace_kronecker, Matrix.trace_one,
      cornerTau_eq_trace (laws := laws) (hV := hV) (hp := hp),
      ← cornerHom_apply hV, Supported.pre_spec]
    ring

/-- **Lemma 13.19 at a component: the opening of `Y ⊗ Z` is the balanced product of the openings**,
through the unitary `g E` with `g` the compressed multiplication map. -/
def tensorIso (c₃ hc passMul pass) :
    BimCat.tensorObj D₁.letter D₂.letter ≅ (tensor D₁ D₂ c₃ hc passMul pass).letter :=
  BimCat.isoOfCoisometry D₁.letter D₂.letter (tensor D₁ D₂ c₃ hc passMul pass).letter (tensorMap D₁ D₂)
    (fun a => by
      rw [letter_right, letter_left, unop_op]
      exact tensorMap_balanced D₁ D₂ (Supported.pre a).2)
    (fun a => by
      rw [letter_left, letter_left]
      exact tensorMap_left D₁ D₂ (Supported.pre a).2)
    (fun b => by
      rw [letter_right, letter_right]
      have e := tensorMap_right D₁ D₂ (Supported.pre (unop b) : Matrix X X ℂ)
      rw [← hc] at e
      exact e)
    (tensorMap_coisometry D₁ D₂) (card_eq_trace_balancing D₁ D₂ c₃ hc passMul pass)

/-- The comparison on the coordinates of the objects. -/
abbrev tensorMapB (c₃ hc passMul pass) :
    Matrix (tensor D₁ D₂ c₃ hc passMul pass).letter.bim.ι (D₁.letter.bim.ι × D₂.letter.bim.ι) ℂ :=
  tensorMap D₁ D₂

/-- The matrix of the opened tensor comparison is the tensor map composed with the balanced
    embedding. -/
theorem mat_tensorIso_hom (c₃ hc passMul pass) :
    BimCat.mat (tensorIso D₁ D₂ c₃ hc passMul pass).hom =
      tensorMapB D₁ D₂ c₃ hc passMul pass * (BimCat.bc D₁.letter D₂.letter).E := rfl

end OpenedCarrierData

end Corner

end SymPlGH.Evaluation.Odd.Fine
