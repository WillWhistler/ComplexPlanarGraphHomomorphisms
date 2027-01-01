module

public import SymPlGH.Evaluation.Odd.Fine.RegularCorner
public import SymPlGH.Evaluation.Odd.Chains.BimShift
public import SymPlGH.Evaluation.Odd.Chains.RefTrace

/-!
# Bimodules supported on a central projection as bimodules over the corner

See Section 44 (one corner per component: the corner `L(X)` is a bimodule
over `e_o K`). For a star algebra `A` of matrices, orthonormal coordinates `V` of a central
projection `p = V Vᴴ` in `A` (`CornerData A V`), and a bimodule over `A` on which `p` acts as the
identity on both sides (`Supported`), the same space is a bimodule over the corner `cornerAlg hV`
(`Supported.recast`): the corner element `Vᴴ T V` acts as `T` does. This is well defined because
`V (Vᴴ T V) Vᴴ = T p`, and `T p` acts as `T` on a supported bimodule.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open Matrix MulOpposite SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {A : StarSubalgebra ℂ (Matrix X X ℂ)}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} (hV : CornerData A V)

/-- **A bimodule supported on the projection `V Vᴴ`** of the algebra. -/
structure Supported (hp : V * Vᴴ ∈ A) (M : RefBimodule A) : Prop where
  left_p : M.left ⟨V * Vᴴ, hp⟩ = 1
  right_p : M.right (op ⟨V * Vᴴ, hp⟩) = 1

namespace Supported

variable {hV} {hp : V * Vᴴ ∈ A} {M : RefBimodule A} (hM : Supported hp M)

/-- The projection as an element of the algebra. -/
abbrev pA (hp : V * Vᴴ ∈ A) : A := ⟨V * Vᴴ, hp⟩

/-- Re-expanding the corner of `T` gives `T` cut by the support projection. -/
theorem expand_corner (T : A) : V * cornerHom hV T * Vᴴ = (T : Matrix X X ℂ) * (V * Vᴴ) := by
  rw [cornerHom_apply]
  calc V * (Vᴴ * (T : Matrix X X ℂ) * V) * Vᴴ = (V * Vᴴ) * (T : Matrix X X ℂ) * (V * Vᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = (T : Matrix X X ℂ) * (V * Vᴴ) * (V * Vᴴ) := by rw [hV.central T T.2]
    _ = _ := by
        rw [Matrix.mul_assoc, show V * Vᴴ * (V * Vᴴ) = V * Vᴴ by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV.iso, Matrix.one_mul]]

/-- Elements with the same corner agree after multiplying by the support projection. -/
theorem mul_pA_eq (T T' : A) (h : cornerHom hV T = cornerHom hV T') : T * pA hp = T' * pA hp := by
  apply Subtype.ext
  change (T : Matrix X X ℂ) * (V * Vᴴ) = (T' : Matrix X X ℂ) * (V * Vᴴ)
  rw [← expand_corner (hV := hV) T, ← expand_corner (hV := hV) T', h]

include hM in
/-- The left action of a supported bimodule depends only on the corner. -/
theorem left_eq (T T' : A) (h : cornerHom hV T = cornerHom hV T') : M.left T = M.left T' := by
  have e := congrArg M.left (mul_pA_eq (hV := hV) (hp := hp) T T' h)
  rwa [map_mul, map_mul, hM.left_p, Matrix.mul_one, Matrix.mul_one] at e

include hM in
/-- The right action of a supported bimodule depends only on the corner. -/
theorem right_eq (T T' : A) (h : cornerHom hV T = cornerHom hV T') :
    M.right (op T) = M.right (op T') := by
  have e := congrArg (fun S => M.right (op S)) (mul_pA_eq (hV := hV) (hp := hp) T T' h)
  simp only [op_mul, map_mul, hM.right_p, Matrix.one_mul] at e
  exact e

/-- A preimage in the algebra of an element of the corner. -/
def pre (x : cornerAlg hV) : A := Classical.choose x.2

/-- The chosen preimage of a corner element maps to it. -/
theorem pre_spec (x : cornerAlg hV) : cornerHom hV (pre x) = x := Classical.choose_spec x.2

include hM in
/-- The left action on chosen preimages is multiplicative. -/
theorem left_pre_mul (x y : cornerAlg hV) : M.left (pre (x * y)) = M.left (pre x) * M.left (pre y) := by
  rw [← map_mul]
  exact left_eq hM _ _ (by rw [pre_spec, map_mul, pre_spec, pre_spec]; rfl)

/-- **The left action of the corner.** -/
def cornerLeft : cornerAlg hV →ₐ[ℂ] Matrix M.ι M.ι ℂ where
  toFun x := M.left (pre x)
  map_one' := by
    rw [← map_one M.left]
    exact left_eq hM _ _ (by rw [pre_spec, map_one]; rfl)
  map_mul' x y := left_pre_mul hM x y
  map_zero' := by
    rw [← map_zero M.left]
    exact left_eq hM _ _ (by rw [pre_spec, map_zero]; rfl)
  map_add' x y := by
    rw [← map_add]
    exact left_eq hM _ _ (by rw [pre_spec, map_add, pre_spec, pre_spec]; rfl)
  commutes' c := by
    rw [← AlgHom.commutes M.left c]
    exact left_eq hM _ _ (by
      rw [pre_spec]
      show algebraMap ℂ (Matrix (Fin r) (Fin r) ℂ) c = _
      exact ((cornerHom hV).toAlgHom.commutes c).symm)

/-- **The right action of the corner.** -/
def cornerRight : (cornerAlg hV)ᵐᵒᵖ →ₐ[ℂ] Matrix M.ι M.ι ℂ where
  toFun x := M.right (op (pre (unop x)))
  map_one' := by
    rw [← map_one M.right]
    exact right_eq hM _ _ (by rw [pre_spec]; exact (map_one (cornerHom hV)).symm ▸ rfl)
  map_mul' x y := by
    rw [← map_mul, ← op_mul]
    exact right_eq hM _ _ (by
      rw [pre_spec, map_mul, pre_spec, pre_spec]; rfl)
  map_zero' := by
    rw [← map_zero M.right, ← op_zero]
    exact right_eq hM _ _ (by rw [pre_spec, map_zero]; rfl)
  map_add' x y := by
    rw [← map_add, ← op_add]
    exact right_eq hM _ _ (by rw [pre_spec, map_add, pre_spec, pre_spec]; rfl)
  commutes' c := by
    rw [← AlgHom.commutes M.right c]
    exact right_eq hM _ _ (by
      rw [pre_spec]
      show algebraMap ℂ (Matrix (Fin r) (Fin r) ℂ) c = _
      exact ((cornerHom hV).toAlgHom.commutes c).symm)

/-- **The recast bimodule**: the same space, with the corner acting through preimages. -/
def recast : RefBimodule (cornerAlg hV) where
  ι := M.ι
  left := cornerLeft hM
  right := cornerRight hM
  left_star a := by
    change M.left (pre (star a)) = (M.left (pre a))ᴴ
    rw [← M.left_star]
    exact left_eq hM _ _ (by rw [pre_spec, map_star, pre_spec]; rfl)
  right_star a := by
    change M.right (op (pre (star a))) = (M.right (op (pre a)))ᴴ
    rw [← M.right_star]
    exact right_eq hM _ _ (by rw [pre_spec, map_star, pre_spec]; rfl)
  commute a b := M.commute _ _

/-- The left action of the recast bimodule on the corner of `T` is the left action of `T`. -/
theorem cornerLeft_mk (T : A) :
    (recast hM).left (⟨cornerHom hV T, T, rfl⟩ : cornerAlg hV) = M.left T :=
  left_eq hM _ _ (pre_spec _)

/-- The right action of the recast bimodule on the corner of `T` is the right action of `T`. -/
theorem cornerRight_mk (T : A) :
    (recast hM).right (op (⟨cornerHom hV T, T, rfl⟩ : cornerAlg hV)) = M.right (op T) :=
  right_eq hM _ _ (pre_spec _)

end Supported

section Trace

/-- The inclusion of a corner element lies in the algebra. -/
theorem corner_mem (hp : V * Vᴴ ∈ A) (x : cornerAlg hV) :
    V * (x : Matrix (Fin r) (Fin r) ℂ) * Vᴴ ∈ A := by
  obtain ⟨T, hT, hx⟩ := (mem_cornerAlg hV).1 x.2
  have e := Supported.expand_corner (hV := hV) ⟨T, hT⟩
  rw [cornerHom_apply] at e
  rw [← hx, e]
  exact A.mul_mem hT hp

/-- The compression onto the corner as a linear map. -/
def cornerLin : A →ₗ[ℂ] cornerAlg hV where
  toFun T := ⟨cornerHom hV T, T, rfl⟩
  map_add' T T' := Subtype.ext (map_add (cornerHom hV) T T')
  map_smul' c T := Subtype.ext (map_smul (cornerHom hV) c T)

/-- The inclusion of the corner as a linear map. -/
def cornerIncl (hp : V * Vᴴ ∈ A) : cornerAlg hV →ₗ[ℂ] A where
  toFun x := ⟨V * (x : Matrix (Fin r) (Fin r) ℂ) * Vᴴ, corner_mem hV hp x⟩
  map_add' x y := Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
  map_smul' c x := Subtype.ext (by simp)

/-- The corner map is a left inverse of the corner inclusion. -/
theorem cornerLin_incl (hp : V * Vᴴ ∈ A) (x : cornerAlg hV) :
    cornerLin hV (cornerIncl hV hp x) = x := by
  apply Subtype.ext
  change Vᴴ * (V * (x : Matrix (Fin r) (Fin r) ℂ) * Vᴴ) * V = (x : Matrix (Fin r) (Fin r) ℂ)
  calc Vᴴ * (V * (x : Matrix (Fin r) (Fin r) ℂ) * Vᴴ) * V =
        (Vᴴ * V) * (x : Matrix (Fin r) (Fin r) ℂ) * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
    _ = x := by rw [hV.iso, Matrix.one_mul, Matrix.mul_one]

/-- **The trace of the normalization of the algebra and of the corner agree** on the elements
absorbed by the projection. -/
theorem tau_corner (F : RefFrobenius A) (Fo : RefFrobenius (cornerAlg hV)) (hp : V * Vᴴ ∈ A)
    (T : A) (hT : (T : Matrix X X ℂ) * (V * Vᴴ) = T) : F.τ T = Fo.τ (cornerLin hV T) := by
  have : Module.Finite ℂ A := Module.Finite.of_basis F.basis
  have : Module.Finite ℂ (cornerAlg hV) := Module.Finite.of_basis Fo.basis
  rw [F.tau_eq_trace, Fo.tau_eq_trace]
  have hL : LinearMap.mulLeft ℂ T =
      cornerIncl hV hp ∘ₗ (LinearMap.mulLeft ℂ (cornerLin hV T) ∘ₗ cornerLin hV) := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change (T : Matrix X X ℂ) * (y : Matrix X X ℂ) =
      V * (Vᴴ * (T : Matrix X X ℂ) * V * (Vᴴ * (y : Matrix X X ℂ) * V)) * Vᴴ
    rw [show Vᴴ * (T : Matrix X X ℂ) * V * (Vᴴ * (y : Matrix X X ℂ) * V) = cornerHom hV (T * y) by
      rw [map_mul]; rfl, Supported.expand_corner (hV := hV)]
    change _ = (T : Matrix X X ℂ) * (y : Matrix X X ℂ) * (V * Vᴴ)
    rw [Matrix.mul_assoc, ← hV.central y y.2, ← Matrix.mul_assoc, hT]
  rw [hL, LinearMap.trace_comp_comm', LinearMap.comp_assoc,
    show cornerLin hV ∘ₗ cornerIncl hV hp = LinearMap.id from LinearMap.ext (cornerLin_incl hV hp),
    LinearMap.comp_id]

end Trace

section Balancing

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K]

/-- `1 - Π` as a sum of balancing differences. -/
theorem one_sub_balancing (F : RefFrobenius K) (M N : RefBimodule K) :
    1 - M.balancing N F.toSeparability =
      ∑ i, ((M.right (op (F.b i)) ⊗ₖ (1 : Matrix N.ι N.ι ℂ)) -
        ((1 : Matrix M.ι M.ι ℂ) ⊗ₖ N.left (F.b i))) *
          (M.right (op (F.b i)) ⊗ₖ (1 : Matrix N.ι N.ι ℂ)) := by
  have h1 : ∀ i, ((M.right (op (F.b i)) ⊗ₖ (1 : Matrix N.ι N.ι ℂ)) -
        ((1 : Matrix M.ι M.ι ℂ) ⊗ₖ N.left (F.b i))) *
          (M.right (op (F.b i)) ⊗ₖ (1 : Matrix N.ι N.ι ℂ)) =
      (M.right (op (F.b i * F.b i)) ⊗ₖ (1 : Matrix N.ι N.ι ℂ)) -
        (M.right (op (F.b i)) ⊗ₖ N.left (F.b i)) := by
    intro i
    rw [Matrix.sub_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one, ← map_mul, ← op_mul]
  rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_sub_distrib, ← bim_sum_kron,
    ← map_sum, ← Finset.op_sum, F.sum_sq, op_one, map_one, one_kronecker_one]
  rfl

/-- **Two self-adjoint idempotents killing each other's complements are equal.** -/
theorem proj_eq_of_absorb {I : Type*} [Fintype I] [DecidableEq I] {P P' : Matrix I I ℂ}
    (hP : Pᴴ = P) (hP' : P'ᴴ = P') (h1 : P * (1 - P') = 0) (h2 : P' * (1 - P) = 0) : P = P' := by
  have e1 : P = P * P' := by rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h1; exact h1
  have e2 : P' = P' * P := by rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h2; exact h2
  calc P = Pᴴ := hP.symm
    _ = (P * P')ᴴ := by rw [← e1]
    _ = P' * P := by rw [Matrix.conjTranspose_mul, hP, hP']
    _ = P' := e2.symm

/-- A projection killing all balancing differences kills `1 - Π`. -/
theorem mul_one_sub_balancing (F : RefFrobenius K) (M N : RefBimodule K)
    (Q : Matrix (M.ι × N.ι) (M.ι × N.ι) ℂ)
    (hQ : ∀ a : K, Q * (M.right (op a) ⊗ₖ (1 : Matrix N.ι N.ι ℂ)) =
      Q * ((1 : Matrix M.ι M.ι ℂ) ⊗ₖ N.left a)) :
    Q * (1 - M.balancing N F.toSeparability) = 0 := by
  rw [one_sub_balancing, Finset.mul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Matrix.mul_assoc, Matrix.mul_sub, hQ, sub_self, Matrix.zero_mul]

end Balancing

namespace Supported

variable {hV} {hp : V * Vᴴ ∈ A} {M N : RefBimodule A} (hM : Supported hp M) (hN : Supported hp N)

/-- **The balanced product does not change under recasting**: on bimodules supported on the
projection, the balancing projection of the algebra equals that of the corner. -/
theorem recast_balancing (F : RefFrobenius A) (Fo : RefFrobenius (cornerAlg hV)) :
    M.balancing N F.toSeparability = (recast hM).balancing (recast hN) Fo.toSeparability := by
  refine proj_eq_of_absorb (M.balancing_conjTranspose N _)
    ((recast hM).balancing_conjTranspose (recast hN) _) ?_ ?_
  · refine mul_one_sub_balancing Fo (recast hM) (recast hN) _ fun x => ?_
    have hx := (RefBimodule.balancing_right_eq_left M N F.toSeparability (pre x))
    exact hx
  · refine mul_one_sub_balancing F M N _ fun a => ?_
    have hx := (RefBimodule.balancing_right_eq_left (recast hM) (recast hN) Fo.toSeparability
      (⟨cornerHom hV a, a, rfl⟩ : cornerAlg hV))
    rwa [cornerRight_mk, cornerLeft_mk] at hx

end Supported

end SymPlGH.Evaluation.Odd.Chains
