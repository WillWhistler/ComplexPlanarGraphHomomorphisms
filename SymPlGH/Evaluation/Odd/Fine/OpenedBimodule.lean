module

public import SymPlGH.Evaluation.Odd.Fine.RegularStandard
public import SymPlGH.Evaluation.Odd.Fine.RegularCorner
public import SymPlGH.Evaluation.Odd.Structure.DatumReaderHerm
public import SymPlGH.Evaluation.Odd.Structure.OpenedInverseLaws
public import SymPlGH.Evaluation.Frames.SlotResolutionPassage
public import SymPlGH.Evaluation.Frames.CompressedPassageProduct

/-!
# The opening of a carrier as a bimodule over the corner of the reference (Lemma 13.19)

Lemma 13.19, Lemma 15.16 (the unit components pass every
word).

Coordinates: the reference `K` is a special dagger Frobenius product `m` with unit `η` on `X`, with
the standard form; `A = regularAlg m` is the algebra of its left multiplications. A carrier `Y` is
passed by the reference through a unitary `c : K ⊗ Y → Y ⊗ K` natural for the product.

* `openedRight c T = cᴴ (1 ⊗ R_(T η)) c`: the right action of `T ∈ A` on `K ⊗ Y`, the right
  multiplication by the point of `T` conjugated by the passage; it equals `rightActM`
  (`openedRight_eq_rightActM`), is anti-multiplicative and unital, respects the adjoint (standard
  form), and commutes with the left action `T ⊗ 1`.
* `PassesCarrier p c`: a central projection `p` of `A` passes the carrier, `openedRight c p = p ⊗ 1`.
* `openedCornerBimodule hV c`: for orthonormal coordinates `V` of a passing central projection `p`,
  the opening `pK ⊗ Y` as a `RefBimodule` over the corner `cornerAlg hV`: the left action `x ⊗ 1`
  and the right action `(Vᴴ ⊗ 1) openedRight (V x Vᴴ) (V ⊗ 1)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  (laws : SpecialDaggerFrobeniusMatrix m η 1)
  {Y : Type} [Fintype Y] [DecidableEq Y]

section Right

include laws in
/-- Right multiplication by the unit is the identity. -/
theorem frobRight_unit : frobRight m η = 1 := by
  have h := eq_frobRight_of_comm laws 1 (fun a => by rw [Matrix.one_mul, Matrix.mul_one])
  rw [Matrix.one_mul] at h
  exact h.symm

include laws in
/-- `R_(s t) = R_t R_s`. -/
theorem frobRight_mul (s t : Matrix X Unit ℂ) :
    frobRight m (frobeniusLeftAction m s * t) = frobRight m t * frobRight m s := by
  have comm : ∀ a, frobRight m t * frobRight m s * frobeniusLeftAction m a =
      frobeniusLeftAction m a * (frobRight m t * frobRight m s) := by
    intro a
    rw [Matrix.mul_assoc, ← leftAction_mul_frobRight laws, ← Matrix.mul_assoc,
      ← leftAction_mul_frobRight laws, Matrix.mul_assoc]
  have h := eq_frobRight_of_comm laws _ comm
  have Rs : frobRight m s * η = s := by
    rw [← leftAction_mul_eq_frobRight_mul, show frobeniusLeftAction m η = 1 from laws.leftUnit,
      Matrix.one_mul]
  rw [Matrix.mul_assoc, Rs, ← leftAction_mul_eq_frobRight_mul] at h
  exact h.symm

variable (m η) in
/-- **The right action of the reference on the opening of a carrier**: `cᴴ (1 ⊗ R_(T η)) c`. -/
def openedRight (c : Matrix (Y × X) (X × Y) ℂ) (T : Matrix X X ℂ) : Matrix (X × Y) (X × Y) ℂ :=
  cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ frobRight m (T * η)) * c

variable {c : Matrix (Y × X) (X × Y) ℂ} (cu : cᴴ * c = 1) (cu' : c * cᴴ = 1)

include laws cu' in
/-- The opened right action is anti-multiplicative on the regular algebra. -/
theorem openedRight_mul {S T : Matrix X X ℂ} (hS : S ∈ regularAlg m laws) :
    openedRight m η c (S * T) = openedRight m η c T * openedRight m η c S := by
  have hS' : S = frobeniusLeftAction m (S * η) :=
    IntertwinesRightProduct.eq_leftAction laws.leftUnit (Matrix.mul_one S) hS
  have e : S * T * η = frobeniusLeftAction m (S * η) * (T * η) := by
    conv_lhs => rw [Matrix.mul_assoc, hS']
  unfold openedRight
  rw [e, frobRight_mul laws, show (1 : Matrix Y Y ℂ) ⊗ₖ (frobRight m (T * η) * frobRight m (S * η)) =
    ((1 : Matrix Y Y ℂ) ⊗ₖ frobRight m (T * η)) * ((1 : Matrix Y Y ℂ) ⊗ₖ frobRight m (S * η)) by
    rw [← mul_kronecker_mul, Matrix.one_mul]]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc c cᴴ, cu', Matrix.one_mul]

include laws cu in
/-- The opened right action of one is the identity. -/
theorem openedRight_one : openedRight m η c 1 = 1 := by
  unfold openedRight
  rw [Matrix.one_mul, frobRight_unit laws, one_kronecker_one, Matrix.mul_one, cu]

include laws in
/-- For a standard trace, the opened right action commutes with adjoints on the regular algebra. -/
theorem openedRight_conjTranspose (std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace)
    {T : Matrix X X ℂ} (hT : T ∈ regularAlg m laws) :
    openedRight m η c Tᴴ = (openedRight m η c T)ᴴ := by
  have hT' : T = frobeniusLeftAction m (T * η) :=
    IntertwinesRightProduct.eq_leftAction laws.leftUnit (Matrix.mul_one T) hT
  have pt : Tᴴ * η = frobeniusPointAdjoint m η (T * η) := by
    unfold frobeniusPointAdjoint
    rw [← hT']
  unfold openedRight
  rw [pt, ← frobRight_conjTranspose laws std, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose, Matrix.mul_assoc]

include cu cu' in
/-- The right action in the form of the opened datum. -/
theorem openedRight_eq_rightActM
    (passMul : ∀ y' v x y'' y, ∑ t, c (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c (y₁, s) (y'', y) * c (y', t) (x, y₁) * m v (t, s))
    (T : Matrix X X ℂ) :
    openedRight m η c T = rightActM m cᴴ (fun g => (T * η) g ()) := by
  rw [rightActM_eq_conj m c cᴴ cu (inverse_productLaw m c cᴴ cu cu' passMul)]
  rfl

include laws in
/-- **The left and right actions on the opening commute** (associativity of the reference). -/
theorem kron_comm_rightActM {S : Matrix X X ℂ} (hS : S ∈ regularAlg m laws) (w : X → ℂ)
    (c' : Matrix (X × Y) (Y × X) ℂ) :
    (S ⊗ₖ (1 : Matrix Y Y ℂ)) * rightActM m c' w = rightActM m c' w * (S ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have hm : ∀ i a s, ∑ i₂, S i i₂ * m i₂ (a, s) = ∑ a₂, m i (a₂, s) * S a₂ a := by
    intro i a s
    have h := congrFun (congrFun (show S * m = m * (S ⊗ₖ (1 : Matrix X X ℂ)) from hS) i) (a, s)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    exact h
  ext ⟨i, y'⟩ ⟨a, y⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, rightActM, of_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  set W : X → ℂ := fun s => ∑ b, c' (s, y') (y, b) * w b
  calc ∑ x, S i x * ∑ s, m x (a, s) * W s = ∑ s, (∑ x, S i x * m x (a, s)) * W s := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ s, (∑ a₂, m i (a₂, s) * S a₂ a) * W s := by simp_rw [hm]
    _ = ∑ a₂, (∑ s, m i (a₂, s) * W s) * S a₂ a := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Right

section Corner

/-- `(A * B) ⊗ₖ 1 = (A ⊗ₖ 1) * (B ⊗ₖ 1)`. -/
theorem mul_kron_one {a b d : Type} [Fintype b] (A : Matrix a b ℂ) (B : Matrix b d ℂ) :
    (A * B) ⊗ₖ (1 : Matrix Y Y ℂ) = (A ⊗ₖ (1 : Matrix Y Y ℂ)) * (B ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

/-- Right Frobenius multiplication is additive. -/
theorem frobRight_add (a b : Matrix X Unit ℂ) : frobRight m (a + b) = frobRight m a + frobRight m b := by
  ext i j
  simp [frobRight, Finset.sum_add_distrib, mul_add]

/-- Right Frobenius multiplication is homogeneous. -/
theorem frobRight_smul (t : ℂ) (a : Matrix X Unit ℂ) : frobRight m (t • a) = t • frobRight m a := by
  ext i j
  simp [frobRight, Finset.mul_sum, mul_left_comm]

/-- The opened right action is additive. -/
theorem openedRight_add (c : Matrix (Y × X) (X × Y) ℂ) (T S : Matrix X X ℂ) :
    openedRight m η c (T + S) = openedRight m η c T + openedRight m η c S := by
  unfold openedRight
  rw [Matrix.add_mul, frobRight_add, kronecker_add, Matrix.mul_add, Matrix.add_mul]

/-- The opened right action is homogeneous. -/
theorem openedRight_smul (c : Matrix (Y × X) (X × Y) ℂ) (t : ℂ) (T : Matrix X X ℂ) :
    openedRight m η c (t • T) = t • openedRight m η c T := by
  unfold openedRight
  rw [Matrix.smul_mul, frobRight_smul, kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]

variable (m η) in
/-- **A central projection passes a carrier**: its right action on the opening is its left action. -/
def PassesCarrier (c : Matrix (Y × X) (X × Y) ℂ) (p : Matrix X X ℂ) : Prop :=
  openedRight m η c p = p ⊗ₖ (1 : Matrix Y Y ℂ)

variable {r : ℕ} {V : Matrix X (Fin r) ℂ} (hV : CornerData (regularAlg m laws) V)
  (hp : V * Vᴴ ∈ regularAlg m laws)
  {c : Matrix (Y × X) (X × Y) ℂ} (cu : cᴴ * c = 1) (cu' : c * cᴴ = 1)
  (std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace)
  (passMul : ∀ y' v x y'' y, ∑ t, c (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c (y₁, s) (y'', y) * c (y', t) (x, y₁) * m v (t, s))

include hV in
/-- For `T` in the regular algebra, `Vᴴ T V Vᴴ = Vᴴ T`. -/
theorem corner_left {T : Matrix X X ℂ} (hT : T ∈ regularAlg m laws) :
    Vᴴ * T * V * Vᴴ = Vᴴ * T := by
  rw [Matrix.mul_assoc (Vᴴ * T), Matrix.mul_assoc Vᴴ, ← hV.central T hT, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hV.iso, Matrix.one_mul]

include hV in
/-- For `T` in the regular algebra, `T V = V (Vᴴ T V)`. -/
theorem corner_right {T : Matrix X X ℂ} (hT : T ∈ regularAlg m laws) :
    T * V = V * (Vᴴ * T * V) := by
  calc T * V = T * (V * Vᴴ) * V := by rw [Matrix.mul_assoc T, Matrix.mul_assoc V, hV.iso, Matrix.mul_one]
    _ = V * Vᴴ * T * V := by rw [hV.central T hT]
    _ = V * (Vᴴ * T * V) := by simp only [Matrix.mul_assoc]

/-- The compressed left action `T ↦ (Vᴴ T V) ⊗ 1`. -/
def openedLeftHom : regularAlg m laws →ₐ[ℂ] Matrix (Fin r × Y) (Fin r × Y) ℂ where
  toFun T := (Vᴴ * (T : Matrix X X ℂ) * V) ⊗ₖ (1 : Matrix Y Y ℂ)
  map_one' := by
    show (Vᴴ * 1 * V) ⊗ₖ (1 : Matrix Y Y ℂ) = 1
    rw [Matrix.mul_one, hV.iso, one_kronecker_one]
  map_mul' T S := by
    show (Vᴴ * ((T : Matrix X X ℂ) * (S : Matrix X X ℂ)) * V) ⊗ₖ (1 : Matrix Y Y ℂ) =
      ((Vᴴ * (T : Matrix X X ℂ) * V) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        ((Vᴴ * (S : Matrix X X ℂ) * V) ⊗ₖ (1 : Matrix Y Y ℂ))
    rw [← mul_kronecker_mul, Matrix.one_mul]
    congr 1
    calc Vᴴ * ((T : Matrix X X ℂ) * (S : Matrix X X ℂ)) * V
        = (Vᴴ * (T : Matrix X X ℂ) * V * Vᴴ) * (S : Matrix X X ℂ) * V := by
          rw [corner_left laws hV T.2]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  map_zero' := by
    show (Vᴴ * 0 * V) ⊗ₖ (1 : Matrix Y Y ℂ) = 0
    rw [Matrix.mul_zero, Matrix.zero_mul, zero_kronecker]
  map_add' T S := by
    show (Vᴴ * ((T : Matrix X X ℂ) + (S : Matrix X X ℂ)) * V) ⊗ₖ (1 : Matrix Y Y ℂ) = _
    rw [Matrix.mul_add, Matrix.add_mul, add_kronecker]
  commutes' t := by
    show (Vᴴ * (algebraMap ℂ (Matrix X X ℂ) t) * V) ⊗ₖ (1 : Matrix Y Y ℂ) =
      algebraMap ℂ (Matrix (Fin r × Y) (Fin r × Y) ℂ) t
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hV.iso, smul_kronecker, one_kronecker_one]

/-- The compressed right action `T ↦ (Vᴴ ⊗ 1) openedRight T (V ⊗ 1)`. -/
def openedRightHom : (regularAlg m laws)ᵐᵒᵖ →ₐ[ℂ] Matrix (Fin r × Y) (Fin r × Y) ℂ where
  toFun T := (Vᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * openedRight m η c (T.unop : Matrix X X ℂ) *
    (V ⊗ₖ (1 : Matrix Y Y ℂ))
  map_one' := by
    show (Vᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * openedRight m η c 1 * (V ⊗ₖ (1 : Matrix Y Y ℂ)) = 1
    rw [openedRight_one laws cu, Matrix.mul_one, ← mul_kronecker_mul, hV.iso, Matrix.one_mul,
      one_kronecker_one]
  map_mul' T S := by
    show (Vᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * openedRight m η c ((S.unop : Matrix X X ℂ) * T.unop) *
        (V ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (Vᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * openedRight m η c (T.unop : Matrix X X ℂ) *
        (V ⊗ₖ (1 : Matrix Y Y ℂ)) * ((Vᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
          openedRight m η c (S.unop : Matrix X X ℂ) * (V ⊗ₖ (1 : Matrix Y Y ℂ)))
    rw [openedRight_mul laws cu' S.unop.2]
    have pc : (V ⊗ₖ (1 : Matrix Y Y ℂ)) * (Vᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
        openedRight m η c (S.unop : Matrix X X ℂ) * (V ⊗ₖ (1 : Matrix Y Y ℂ)) =
        openedRight m η c (S.unop : Matrix X X ℂ) * (V ⊗ₖ (1 : Matrix Y Y ℂ)) := by
      have comm := kron_comm_rightActM (Y := Y) laws hp
        (fun g => ((S.unop : Matrix X X ℂ) * η) g ()) cᴴ
      calc (V ⊗ₖ (1 : Matrix Y Y ℂ)) * (Vᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
            openedRight m η c (S.unop : Matrix X X ℂ) * (V ⊗ₖ (1 : Matrix Y Y ℂ))
          = ((V * Vᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * openedRight m η c (S.unop : Matrix X X ℂ) *
              (V ⊗ₖ (1 : Matrix Y Y ℂ)) := by rw [← mul_kronecker_mul, Matrix.one_mul]
        _ = openedRight m η c (S.unop : Matrix X X ℂ) * ((V * Vᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) *
              (V ⊗ₖ (1 : Matrix Y Y ℂ)) := by
            rw [openedRight_eq_rightActM cu cu' passMul, comm]
        _ = openedRight m η c (S.unop : Matrix X X ℂ) * (V ⊗ₖ (1 : Matrix Y Y ℂ)) := by
            rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_assoc, hV.iso, Matrix.mul_one,
              Matrix.one_mul]
    simp only [Matrix.mul_assoc] at pc ⊢
    rw [pc]
  map_zero' := by
    show (Vᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * openedRight m η c 0 * (V ⊗ₖ (1 : Matrix Y Y ℂ)) = 0
    have : openedRight m η c (0 : Matrix X X ℂ) = 0 := by
      have h := openedRight_smul (m := m) (η := η) c 0 (0 : Matrix X X ℂ)
      rwa [zero_smul, zero_smul] at h
    rw [this, Matrix.mul_zero, Matrix.zero_mul]
  map_add' T S := by
    show (Vᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * openedRight m η c ((T.unop : Matrix X X ℂ) + S.unop) *
      (V ⊗ₖ (1 : Matrix Y Y ℂ)) = _
    rw [openedRight_add, Matrix.mul_add, Matrix.add_mul]
  commutes' t := by
    show (Vᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * openedRight m η c (algebraMap ℂ (Matrix X X ℂ) t) *
      (V ⊗ₖ (1 : Matrix Y Y ℂ)) = algebraMap ℂ (Matrix (Fin r × Y) (Fin r × Y) ℂ) t
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, openedRight_smul,
      openedRight_one laws cu, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      ← mul_kronecker_mul, hV.iso, Matrix.one_mul, one_kronecker_one]

/-- **The opening of a carrier on the range of `p`, as a bimodule over the reference**: the left
action `(Vᴴ T V) ⊗ 1` and the right action `(Vᴴ ⊗ 1) openedRight T (V ⊗ 1)`. -/
def openedStrandBim : Chains.RefBimodule (regularAlg m laws) where
  ι := Fin r × Y
  left := openedLeftHom laws hV
  right := openedRightHom laws hV hp cu cu' passMul
  left_star T := by
    show (Vᴴ * (star (T : Matrix X X ℂ)) * V) ⊗ₖ (1 : Matrix Y Y ℂ) =
      ((Vᴴ * (T : Matrix X X ℂ) * V) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ
    rw [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one, conjTranspose_mul,
      conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  right_star T := by
    show (Vᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * openedRight m η c (star (T : Matrix X X ℂ)) *
        (V ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((Vᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * openedRight m η c (T : Matrix X X ℂ) * (V ⊗ₖ (1 : Matrix Y Y ℂ)))ᴴ
    rw [star_eq_conjTranspose, openedRight_conjTranspose laws std T.2, conjTranspose_mul,
      conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
      conjTranspose_conjTranspose, Matrix.mul_assoc]
  commute T S := by
    show ((Vᴴ * (T : Matrix X X ℂ) * V) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        ((Vᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * openedRight m η c (S : Matrix X X ℂ) * (V ⊗ₖ (1 : Matrix Y Y ℂ))) =
      ((Vᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * openedRight m η c (S : Matrix X X ℂ) * (V ⊗ₖ (1 : Matrix Y Y ℂ))) *
        ((Vᴴ * (T : Matrix X X ℂ) * V) ⊗ₖ (1 : Matrix Y Y ℂ))
    have comm := kron_comm_rightActM (Y := Y) laws T.2 (fun g => ((S : Matrix X X ℂ) * η) g ()) cᴴ
    rw [← openedRight_eq_rightActM cu cu' passMul] at comm
    have l : (Vᴴ * (T : Matrix X X ℂ) * V) * Vᴴ = Vᴴ * (T : Matrix X X ℂ) := corner_left laws hV T.2
    have rr : (T : Matrix X X ℂ) * V = V * (Vᴴ * (T : Matrix X X ℂ) * V) := corner_right laws hV T.2
    calc ((Vᴴ * (T : Matrix X X ℂ) * V) ⊗ₖ (1 : Matrix Y Y ℂ)) *
          ((Vᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * openedRight m η c (S : Matrix X X ℂ) * (V ⊗ₖ (1 : Matrix Y Y ℂ)))
        = (((Vᴴ * (T : Matrix X X ℂ) * V) * Vᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) *
            openedRight m η c (S : Matrix X X ℂ) * (V ⊗ₖ (1 : Matrix Y Y ℂ)) := by
          rw [mul_kron_one (Vᴴ * (T : Matrix X X ℂ) * V) Vᴴ]; simp only [Matrix.mul_assoc]
      _ = (Vᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (((T : Matrix X X ℂ) ⊗ₖ (1 : Matrix Y Y ℂ)) *
            openedRight m η c (S : Matrix X X ℂ)) * (V ⊗ₖ (1 : Matrix Y Y ℂ)) := by
          rw [l, mul_kron_one Vᴴ (T : Matrix X X ℂ)]; simp only [Matrix.mul_assoc]
      _ = (Vᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * openedRight m η c (S : Matrix X X ℂ) *
            (((T : Matrix X X ℂ) * V) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
          rw [comm, mul_kron_one (T : Matrix X X ℂ) V]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [rr, mul_kron_one V (Vᴴ * (T : Matrix X X ℂ) * V)]; simp only [Matrix.mul_assoc]

/-- **A passing projection acts as the identity on both sides** of its opening. -/
theorem openedStrandBim_right_p (pass : PassesCarrier m η c (V * Vᴴ)) :
    (openedStrandBim laws hV hp cu cu' std passMul).right (op ⟨V * Vᴴ, hp⟩) = 1 := by
  show (Vᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * openedRight m η c (V * Vᴴ) * (V ⊗ₖ (1 : Matrix Y Y ℂ)) = 1
  rw [pass, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one,
    ← Matrix.mul_assoc, hV.iso, Matrix.one_mul, hV.iso, one_kronecker_one]

/-- The support projection acts as the identity on the left of the opened strand bimodule. -/
theorem openedStrandBim_left_p :
    (openedStrandBim laws hV hp cu cu' std passMul).left ⟨V * Vᴴ, hp⟩ = 1 := by
  show (Vᴴ * (V * Vᴴ) * V) ⊗ₖ (1 : Matrix Y Y ℂ) = 1
  rw [← Matrix.mul_assoc, hV.iso, Matrix.one_mul, hV.iso, one_kronecker_one]

end Corner

section Slots

open SymPlGH.Evaluation.Frames

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)

/-- The reference of a slot resolution as an algebra of left multiplications. -/
abbrev _root_.SymPlGH.Evaluation.Frames.CodeFamily.SlotResolution.refAlg : StarSubalgebra ℂ (Matrix (Fin k) (Fin k) ℂ) :=
  regularAlg (F.compMulOf sort R.ι) R.specialDaggerFrobenius

/-- The compressed frame passage through a carrier is unitary. -/
theorem _root_.SymPlGH.Evaluation.Frames.CodeFamily.SlotResolution.compPass_unitary' :
    (F.compPass P sort R.ι)ᴴ * F.compPass P sort R.ι = 1 ∧
      F.compPass P sort R.ι * (F.compPass P sort R.ι)ᴴ = 1 :=
  F.compPass_unitary P sort R.ι R.iso (R.comm P)

/-- The compressed frame passage is natural for the compressed multiplication, entrywise. -/
theorem _root_.SymPlGH.Evaluation.Frames.CodeFamily.SlotResolution.compPass_mul' :
    ∀ y' v x y'' y, ∑ t, F.compPass P sort R.ι (y', v) (t, y) * F.compMulOf sort R.ι t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, F.compPass P sort R.ι (y₁, s) (y'', y) * F.compPass P sort R.ι (y', t) (x, y₁) *
        F.compMulOf sort R.ι v (t, s) :=
  fun y' v x y'' y => F.compPass_mul P sort R.ι R.iso (R.comm P) R.mulIn y' v x y y''

/-- **The opening of a carrier at a central projection of the reference** Lemma 13.19, Lemma 15.16:
the bimodule `pK ⊗ Y` over the reference, the right action through the compressed passage. -/
def _root_.SymPlGH.Evaluation.Frames.CodeFamily.SlotResolution.openedCarrier {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ} (hV : CornerData R.refAlg V)
    (hp : V * Vᴴ ∈ R.refAlg) : Chains.RefBimodule R.refAlg :=
  openedStrandBim R.specialDaggerFrobenius hV hp (R.compPass_unitary' P).1 (R.compPass_unitary' P).2
    R.unitValue_eq_leftTrace (R.compPass_mul' P)

end Slots

end SymPlGH.Evaluation.Odd.Fine
