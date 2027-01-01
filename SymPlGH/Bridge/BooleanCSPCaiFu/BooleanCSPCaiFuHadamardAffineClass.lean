module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGroupAffineClass
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardRightResources
public import SymPlGH.Core.Finite.FiniteGroupCopyEasyMarkFactorClosure
public import SymPlGH.Problem.Binary.BinaryHolographicSymmetry

/-!
# Hadamard preserves and reflects the Boolean affine class

Each entry of the Hadamard kernel is a quadratic sign on a pair of
Boolean coordinates. Multiply this kernel by the original quadratic
coset mark and sum over the input coordinates. The finite
group marginal theorem gives the resulting affine witness.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core SymPlGH.Problem SymPlGH.Statement SymPlGH.GHStatement
open scoped BigOperators Matrix

private theorem easy_boolean_hadamard_kernel {n : ℕ} (i : Fin n) :
    GroupCopyEasyMark (fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) =>
      booleanSign (K := ℂ) (p.1 i * p.2 i)) := by
  let V := Fin n → ZMod 2
  let left := (affineCoordinateLinear i).comp (LinearMap.fst (ZMod 2) V V)
  let right := (affineCoordinateLinear i).comp (LinearMap.snd (ZMod 2) V V)
  let Q := affineCrossPhase 1 left right
  let top : AddSubgroup (V × V) := ⊤
  refine Or.inr ⟨{
    subgroup := top
    shift := 0
    scalar := 1
    scalar_ne_zero := one_ne_zero
    phase := fun p => fourthPhase Complex.I (Q p.val)
    phase_quadratic := Q.group_copy_phase top
    on_coset := ?_
    outside_coset := ?_ }⟩
  · intro p
    rw [zero_add, one_mul]
    change booleanSign (K := ℂ) (p.val.1 i * p.val.2 i) =
      fourthPhase Complex.I (evenLift (1 * p.val.1 i * p.val.2 i))
    rw [one_mul, fourthPhase_evenLift _ Complex.I_sq]
  · intro p outside
    exact (outside (AddSubgroup.mem_top (p - 0))).elim

private theorem hadamardEntry_groupSign (a b : Fin 2) :
    caiFuHadamardMatrix (F := ℂ) a b =
      booleanSign (K := ℂ) ((if a = 1 then 1 else 0) * (if b = 1 then 1 else 0)) := by
  fin_cases a <;> fin_cases b <;> norm_num [caiFuHadamardMatrix, booleanHadamardEntry, booleanSign]

/-- The unnormalized Hadamard transform preserves the literal affine
class at every ordered arity, including zero. -/
theorem caiFuAffine_leftHadamard (f : SymPlGH.Statement.Signature ℂ 2)
    (affine : IsCFGWBinaryAffine Complex.I f) :
    IsCFGWBinaryAffine Complex.I (Holographic.leftSignature (caiFuHadamardMatrix (F := ℂ)) f) := by
  let V := Fin f.arity → ZMod 2
  let word := binaryWordBitsEquiv f.arity
  let mark (v : V) := f.table (word.symm v)
  have input : GroupCopyEasyMark (fun p : V × V => mark p.2) :=
    groupCopyEasyMark_compAddHom (groupCopyEasyMark_of_caiFuAffine f affine) (AddMonoidHom.snd V V)
  let kernel (i : Fin f.arity) (p : V × V) := booleanSign (K := ℂ) (p.1 i * p.2 i)
  have signs : GroupCopyEasyMark (fun p : V × V => ∏ i, kernel i p) := by
    exact groupCopyEasyMark_finset_prod Finset.univ kernel (fun i _ => easy_boolean_hadamard_kernel i)
  have margin := groupCopyEasyMark_sum_snd (groupCopyEasyMark_mul input signs)
  apply caiFuAffine_of_groupCopyEasyMark
  have read : (fun output : V =>
      (Holographic.leftSignature (caiFuHadamardMatrix (F := ℂ)) f).table (word.symm output)) =
      fun output : V => ∑ v : V, mark v * ∏ i, kernel i (output, v) := by
    funext output
    change (∑ bits : Fin f.arity → Fin 2,
      f.table bits * ∏ i, caiFuHadamardMatrix (F := ℂ) (bits i) (word.symm output i)) = _
    apply Fintype.sum_equiv word
    intro bits
    simp only [mark, Equiv.symm_apply_apply]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    apply Finset.prod_congr rfl
    intro i _
    have retained : binaryWordBits (word.symm output) i = output i :=
      congrFun (binaryWordBits_wordBitsEquiv_symm output) i
    rw [hadamardEntry_groupSign]
    change booleanSign ((word bits i) * binaryWordBits (word.symm output) i) =
      booleanSign (output i * word bits i)
    rw [retained, mul_comm]
  change GroupCopyEasyMark (fun output : V =>
    (Holographic.leftSignature (caiFuHadamardMatrix (F := ℂ)) f).table (word.symm output))
  rw [read]
  exact margin

private theorem rightHadamard_scaledLeft (f : SymPlGH.Statement.Signature ℂ 2)
    (word : Fin f.arity → Fin 2) :
    (Holographic.rightSignature (caiFuHadamardMatrix (F := ℂ)) f).table word =
      (2 : ℂ)⁻¹ ^ f.arity *
        (Holographic.leftSignature (caiFuHadamardMatrix (F := ℂ)) f).table word := by
  change (∑ bits : Fin f.arity → Fin 2,
    f.table bits * ∏ i, (caiFuHadamardMatrix (F := ℂ))⁻¹ (word i) (bits i)) = _
  rw [show (Holographic.leftSignature (caiFuHadamardMatrix (F := ℂ)) f).table word =
    ∑ bits : Fin f.arity → Fin 2, f.table bits * ∏ i, caiFuHadamardMatrix (F := ℂ) (bits i) (word i) from rfl]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro bits _
  simp only [caiFuHadamardMatrix_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have swap (x y : Fin 2) : caiFuHadamardMatrix (F := ℂ) x y = caiFuHadamardMatrix (F := ℂ) y x := by
    simp only [caiFuHadamardMatrix, booleanHadamardEntry, and_comm]
  simp_rw [swap (word _) (bits _)]
  ring

/-- The inverse-Hadamard right transform preserves the affine witness. -/
theorem caiFuAffine_rightHadamard (f : SymPlGH.Statement.Signature ℂ 2)
    (affine : IsCFGWBinaryAffine Complex.I f) :
    IsCFGWBinaryAffine Complex.I (Holographic.rightSignature (caiFuHadamardMatrix (F := ℂ)) f) := by
  apply caiFuAffine_of_groupCopyEasyMark
  change GroupCopyEasyMark (fun v : Fin f.arity → ZMod 2 =>
    (Holographic.rightSignature (caiFuHadamardMatrix (F := ℂ)) f).table ((binaryWordBitsEquiv f.arity).symm v))
  simp_rw [rightHadamard_scaledLeft f]
  exact groupCopyEasyMark_scale (groupCopyEasyMark_of_caiFuAffine _ (caiFuAffine_leftHadamard f affine))
    ((2 : ℂ)⁻¹ ^ f.arity)

private theorem rightHadamard_eq_inverseLeft (f : SymPlGH.Statement.Signature ℂ 2) :
    Holographic.rightSignature (caiFuHadamardMatrix (F := ℂ)) f =
      Holographic.leftSignature (caiFuHadamardMatrix (F := ℂ))⁻¹ f := by
  unfold Holographic.rightSignature Holographic.leftSignature
  refine congrArg (SymPlGH.Statement.Signature.mk _) ?_
  funext word
  apply Finset.sum_congr rfl
  intro bits _
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp only [caiFuHadamardMatrix_inv, caiFuHadamardMatrix, booleanHadamardEntry, and_comm]

/-- A table is affine precisely when its ordered right Hadamard
image is affine. The inverse preserves the same class. -/
theorem caiFuAffine_rightHadamard_iff (f : SymPlGH.Statement.Signature ℂ 2) :
    IsCFGWBinaryAffine Complex.I (Holographic.rightSignature (caiFuHadamardMatrix (F := ℂ)) f) ↔
      IsCFGWBinaryAffine Complex.I f := by
  refine ⟨?_, caiFuAffine_rightHadamard f⟩
  intro transformed
  have restored := caiFuAffine_leftHadamard _ transformed
  let H := caiFuHadamardMatrix (F := ℂ)
  have unit : IsUnit H.det := by
    rw [show H.det = -(2 : ℂ) from caiFuHadamardMatrix_det]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have same : Holographic.leftSignature H (Holographic.rightSignature H f) = f := by
    change Holographic.leftSignature H
      (Holographic.rightSignature (caiFuHadamardMatrix (F := ℂ)) f) = f
    rw [rightHadamard_eq_inverseLeft]
    have inverseUnit : IsUnit H⁻¹.det := Matrix.isUnit_nonsing_inv_det H unit
    have table := fun word => leftSignature_inverse_table H⁻¹ inverseUnit f word
    rw [Matrix.nonsing_inv_nonsing_inv H unit] at table
    cases f with
    | mk n entries =>
      exact congrArg (fun table : (Fin n → Fin 2) → ℂ =>
        (⟨n, table⟩ : SymPlGH.Statement.Signature ℂ 2)) (funext table)
  rwa [same] at restored

end SymPlGH.Bridge
