module

public import SymPlGH.Evaluation.Odd.Record.HostFlatCentreStar
public import SymPlGH.Evaluation.Odd.Fine.HostFlatCopy
public import SymPlGH.Evaluation.Odd.Codes.FrobFrameChain
public import SymPlGH.Paper.Section15CommPoints

/-!
# The centre states of a vacuum read flat, and their copied points

Let `Hs` be a graded host of the balanced word category over a reference `K`, with a range vacuum `B` on its grade
`0` (product `k (Π_0 ⊗ Π_0) m Π_0`, unit `k′ η`), and let `Z_f` be its flat centre projection (`flatZ`). The flat
**centre states** are the vectors `v` fixed by `Z_f` on which the two actions of `K` agree, `l(x) v = r(x) v`
(`centreSpace`): the flat vectors of the states of the host fixed by the centre projection.

* `leftAction_left_comm_of_central`, `leftAction_right_comm`: the left multiplication by a vector on which the two
  actions agree commutes with both actions of `K` (the product is balanced and a map of bimodules);
* `centreSpace_unit`, `centreSpace_mul`, `centreSpace_star`: **the centre states contain the unit and are closed
  under the product and the point adjoint**;
* `exists_centrePoints`: **when the centre states commute, they have copied points**: nonzero orthogonal vectors
  `p_a` with `m (p_a ⊗ p_b) = δ_(a b) p_a`, summing to the unit and spanning the centre states.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH SymPlGH.CopyPartition SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric
open scoped Kronecker

/-- A Kronecker product acts on a column tensor factor by factor. -/
theorem kron_mul_columnTensor {I J : Type} [Fintype I] [Fintype J] (A : Matrix I I ℂ) (B : Matrix J J ℂ)
    (x : Matrix I Unit ℂ) (y : Matrix J Unit ℂ) :
    (A ⊗ₖ B) * columnTensor x y = columnTensor (A * x) (B * y) := by
  ext ⟨i, j⟩ u
  simp only [Matrix.mul_apply, kroneckerMap_apply, columnTensor, Matrix.of_apply, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {ℓ : Type}
  {Aw : ℓ → BimCat F} {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
  {Hs : GradedHost (BalObj.monoidalDagger Aw) Γ} (B : RangeCentre (BalObj.monoidalDagger Aw) Hs.H)

local notation "ι" => Hs.H.bo.bim.ι
local notation "lK" => Hs.H.bo.bim.left
local notation "rK" => Hs.H.bo.bim.right

variable (Hs) in
/-- **The flat centre states**: the vectors fixed by the flat centre projection on which the two actions of the
reference agree. -/
def centreSpace : Submodule ℂ (Matrix ι Unit ℂ) where
  carrier := {v | flatZ Hs B * v = v ∧ ∀ x : K, lK x * v = rK (op x) * v}
  add_mem' := fun {v w} hv hw => ⟨by rw [Matrix.mul_add, hv.1, hw.1], fun x => by
    rw [Matrix.mul_add, Matrix.mul_add, hv.2 x, hw.2 x]⟩
  zero_mem' := ⟨Matrix.mul_zero _, fun x => by rw [Matrix.mul_zero, Matrix.mul_zero]⟩
  smul_mem' := fun t v hv => ⟨by rw [Matrix.mul_smul, hv.1], fun x => by
    rw [Matrix.mul_smul, Matrix.mul_smul, hv.2 x]⟩

variable {B}
variable (laws : Hs.FrobeniusLaws)

include laws in
/-- The left multiplication by any vector commutes with the right action of the reference. -/
theorem leftAction_right_comm (v : Matrix ι Unit ℂ) (x : K) :
    frobeniusLeftAction (hostFlatMul Hs) v * rK (op x) = rK (op x) * frobeniusLeftAction (hostFlatMul Hs) v := by
  have h := hostFlat_one_kron_right Hs laws x
  unfold frobeniusLeftAction
  ext i j
  have e : ∀ y : Matrix ι Unit ℂ, hostFlatMul Hs * columnTensor v (rK (op x) * y) =
      rK (op x) * (hostFlatMul Hs * columnTensor v y) := fun y => by
    rw [show columnTensor v (rK (op x) * y) = ((1 : Matrix ι ι ℂ) ⊗ₖ rK (op x)) * columnTensor v y by
      rw [kron_mul_columnTensor, Matrix.one_mul], ← Matrix.mul_assoc, h, Matrix.mul_assoc]
  have ej := e (Matrix.of fun k _ => if k = j then (1 : ℂ) else 0)
  have h1 := congrFun (congrFun ej i) ()
  rw [← copiedLeftAction_mul_col, ← copiedLeftAction_mul_col] at h1
  simpa [frobeniusLeftAction, Matrix.mul_apply] using h1

include laws in
/-- The left multiplication by a vector on which the two actions agree commutes with the left action. -/
theorem leftAction_left_comm_of_central {v : Matrix ι Unit ℂ} (hv : ∀ x : K, lK x * v = rK (op x) * v) (x : K) :
    frobeniusLeftAction (hostFlatMul Hs) v * lK x = lK x * frobeniusLeftAction (hostFlatMul Hs) v := by
  have hb := hostFlat_balanced Hs x
  have hl := hostFlat_left_kron_one Hs laws x
  have e : ∀ y : Matrix ι Unit ℂ, hostFlatMul Hs * columnTensor v (lK x * y) =
      lK x * (hostFlatMul Hs * columnTensor v y) := fun y => by
    rw [show columnTensor v (lK x * y) = ((1 : Matrix ι ι ℂ) ⊗ₖ lK x) * columnTensor v y by
      rw [kron_mul_columnTensor, Matrix.one_mul], ← Matrix.mul_assoc, ← hb, Matrix.mul_assoc,
      kron_mul_columnTensor, Matrix.one_mul, ← hv x,
      show columnTensor (lK x * v) y = (lK x ⊗ₖ (1 : Matrix ι ι ℂ)) * columnTensor v y by
        rw [kron_mul_columnTensor, Matrix.one_mul], ← Matrix.mul_assoc, hl, Matrix.mul_assoc]
  ext i j
  have ej := e (Matrix.of fun k _ => if k = j then (1 : ℂ) else 0)
  have h1 := congrFun (congrFun ej i) ()
  rw [← copiedLeftAction_mul_col, ← copiedLeftAction_mul_col] at h1
  simpa [frobeniusLeftAction, Matrix.mul_apply] using h1

variable (hstd : Hs.FlatStandard) (he : B.e = Hs.proj 0) {k : ℂ} (hk : k ≠ 0)
  (hm : B.mul = k • ((B.e ⊗ₘ B.e) ≫ Hs.mul ≫ B.e)) {k' : ℂ} (hk' : k' ≠ 0) (hu : B.unit = k' • Hs.unit)

include laws hk' hu in
/-- **The unit is a centre state.** -/
theorem centreSpace_unit : hostFlatUnit Hs ∈ centreSpace Hs B :=
  ⟨flatZ_unit hk' hu, fun x => hostFlat_left_eq_right Hs laws x⟩

include laws he hk hm in
/-- **The centre states are closed under the product.** -/
theorem centreSpace_mul {v w : Matrix ι Unit ℂ} (hv : v ∈ centreSpace Hs B) (hw : w ∈ centreSpace Hs B) :
    frobeniusLeftAction (hostFlatMul Hs) v * w ∈ centreSpace Hs B := by
  refine ⟨flatZ_mul he hk hm v w hv.1 hw.1, fun x => ?_⟩
  rw [← Matrix.mul_assoc, ← leftAction_left_comm_of_central laws hv.2 x, Matrix.mul_assoc, hw.2 x,
    ← Matrix.mul_assoc, leftAction_right_comm laws, Matrix.mul_assoc]

include laws hstd he hk hm hk' hu in
/-- **The centre states are closed under the point adjoint**, and its left multiplication is the adjoint. -/
theorem centreSpace_star {v : Matrix ι Unit ℂ} (hv : v ∈ centreSpace Hs B) :
    ∃ v' ∈ centreSpace Hs B, frobeniusLeftAction (hostFlatMul Hs) v' = (frobeniusLeftAction (hostFlatMul Hs) v)ᴴ := by
  have hlaws := hostFlat_laws Hs laws
  refine ⟨(frobeniusLeftAction (hostFlatMul Hs) v)ᴴ * hostFlatUnit Hs, ⟨?_, fun x => ?_⟩,
    SymPlGH.Evaluation.Odd.Codes.FrameChain.leftAction_pointAdjoint hlaws v⟩
  · exact flatZ_star laws hstd he hk hm hk' hu hv.1
  · have cl : (frobeniusLeftAction (hostFlatMul Hs) v)ᴴ * lK x = lK x * (frobeniusLeftAction (hostFlatMul Hs) v)ᴴ := by
      have h := congrArg conjTranspose (leftAction_left_comm_of_central laws hv.2 (star x))
      rw [conjTranspose_mul, conjTranspose_mul, ← Hs.H.bo.bim.left_star, star_star] at h
      exact h.symm
    have cr : (frobeniusLeftAction (hostFlatMul Hs) v)ᴴ * rK (op x) =
        rK (op x) * (frobeniusLeftAction (hostFlatMul Hs) v)ᴴ := by
      have h := congrArg conjTranspose (leftAction_right_comm laws v (star x))
      rw [conjTranspose_mul, conjTranspose_mul, ← Hs.H.bo.bim.right_star, star_star] at h
      exact h.symm
    rw [← Matrix.mul_assoc, ← cl, Matrix.mul_assoc, hostFlat_left_eq_right Hs laws x, ← Matrix.mul_assoc, cr,
      Matrix.mul_assoc]

include laws hstd he hk hm hk' hu in
/-- **Commuting centre states have copied points**: nonzero orthogonal vectors `p_a` of the centre states with
`m (p_a ⊗ p_b) = δ_(a b) p_a`, summing to the unit and spanning the centre states. -/
theorem exists_centrePoints
    (hcomm : ∀ v ∈ centreSpace Hs B, ∀ w ∈ centreSpace Hs B,
      frobeniusLeftAction (hostFlatMul Hs) v * w = frobeniusLeftAction (hostFlatMul Hs) w * v) :
    ∃ (N : ℕ) (p : Fin N → Matrix ι Unit ℂ), (∀ a, p a ∈ centreSpace Hs B) ∧
      (∀ a b, hostFlatMul Hs * columnTensor (p a) (p b) = if a = b then p a else 0) ∧
      (∑ a, p a = hostFlatUnit Hs) ∧
      (∀ a b, (p a)ᴴ * p b = if a = b then (p a)ᴴ * p a else 0) ∧
      (∀ a, p a ≠ 0) ∧
      Submodule.span ℂ (Set.range p) = centreSpace Hs B := by
  have hlaws := hostFlat_laws Hs laws
  exact exists_copiedPoints (centreSpace_unit laws hk' hu) hlaws.leftUnit
    (fun x _ => SymPlGH.Evaluation.Odd.Codes.FrameChain.leftAction_unit_right hlaws x)
    (fun _ hv _ hw => centreSpace_mul laws he hk hm hv hw)
    (fun x _ y _ => leftAction_leftAction hlaws x y)
    (fun _ hv => centreSpace_star laws hstd he hk hm hk' hu hv) hcomm

end SymPlGH.Paper.Section15
