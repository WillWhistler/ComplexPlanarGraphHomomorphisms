module

public import SymPlGH.Core.Checkerboard.CheckerboardCoarseClassAction
public import SymPlGH.Core.SupportedCarrierWordPassage
public import SymPlGH.Problem.Masked.MaskedAnchorCap
public import SymPlGH.Problem.Masked.MaskedNeutralCode
public import SymPlGH.Problem.Masked.MaskedNeutralCopy

/-!
# COPY and units of the compressed class self-passage

The isometry of the actual class cut supplies the block slide.
The code COPY is unchanged by restriction. The carrier COPY
uses the exact sum over each original class fibre.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.MaskedHadamardClassNumbering

open SymPlGH.CopyPartition Matrix
open scoped Classical Matrix

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S : Finset (Fin q)}
  (C : MaskedHadamardClassNumbering H S)

local notation "Code" => Fin (Fintype.card (Fin q) / S.card)
local notation "Self" => restrictBetweenCurrentCharts C.classInclusion C.classInclusion C.neutralPassage

private theorem self_restrict : Self = restrictProbePassage C.classInclusion C.neutralPassage := by
  rw [restrictBetweenCurrentCharts,restrictProbePassage_eq_compression,Matrix.mul_assoc]

/-- Each literal copied class point is fixed by the self passage.
This reads the matching original colour columns before compression. -/
theorem classSelfPassage_fixesDiagonal (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard) :
    Self * coordinateCopy (C := Code) = coordinateCopy (C := Code) := by
  let J := C.classInclusion
  ext ⟨a,j⟩ i
  let p : Code → ℂ := Pi.single i 1
  have pRead : J *ᵥ p = J.col i := Matrix.mulVec_single_one _ _
  have original : passageBlock C.neutralPassage j i *ᵥ (J *ᵥ p) =
      if j = i then J *ᵥ p else 0 := by
    rw [pRead]
    have compare : passageBlock C.neutralPassage j i *ᵥ J.col i =
        (if j = i then (1 : Matrix (Fin q) (Fin q) ℂ) else 0) *ᵥ J.col i := by
      funext y
      simp only [Matrix.mulVec_apply,dotProduct,Matrix.row]
      apply Finset.sum_congr rfl
      intro x _
      by_cases same : (C.column x).1 = i
      · have fixed := C.neutralPassage_at_matchingClass F hadamard y x j
        rw [same] at fixed
        rw [fixed]
        by_cases code : j = i <;> simp [code]
      · have zero : J.col i x = 0 := by
          change C.classInclusion x i = 0
          rw [C.classInclusion_apply,ite_eq_right same]
        rw [zero,mul_zero,mul_zero]
    rw [compare]
    by_cases code : j = i <;> simp [code]
  have compressed : passageBlock Self j i *ᵥ p = if j = i then p else 0 := by
    rw [C.self_restrict,restrictProbePassage_block]
    change ((Jᴴ * passageBlock C.neutralPassage j i) * J) *ᵥ p = _
    calc
      _ = Jᴴ *ᵥ (passageBlock C.neutralPassage j i *ᵥ (J *ᵥ p)) := by
        rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
      _ = _ := by
        rw [original]
        by_cases code : j = i
        · simp only [code,ite_true,Matrix.mulVec_mulVec,
            show Jᴴ * J = 1 from C.classInclusion_isometry,Matrix.one_mulVec]
        · simp [code]
  have entry := congrFun compressed a
  unfold p at entry
  rw [Matrix.mulVec_single_one] at entry
  change Self (a,j) (i,i) = _ at entry
  rw [Matrix.mul_apply]
  simp only [coordinateCopy,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [entry]
  by_cases code : j = i
  · subst j
    by_cases same : a = i <;> simp [same]
  · simp [code,Prod.mk.injEq]

/-- The actual class self-passage keeps both products and both
coproducts, and both uniform coordinate units. -/
theorem classSelfPassage_copyAndUnits (F : MaskedDoubleHadamardForm C)
    (hadamard : H.IsHadamard) (support : BalancedClassSupport H S)
    (iso : Selfᴴ * Self = 1) (coiso : Self * Selfᴴ = 1) :
    let V := Self
    let W := secondProbeExchange V
    let Δ := coordinateCopy (C := Code)
    MatrixPassNatural (successiveCablePassage V V) V Δᴴ ∧
    MatrixPassNatural V (successiveCablePassage V V) Δ ∧
    MatrixPassNatural (successiveCablePassage W W) W Δᴴ ∧
    MatrixPassNatural W (successiveCablePassage W W) Δ ∧ ProbeExchangeUnits V := by
  let J := C.classInclusion
  let T := C.neutralPassage
  let V := restrictProbePassage J T
  have compare : Self = V := C.self_restrict
  rw [compare] at iso coiso ⊢
  let E := secondProbeExchange V
  let α := hadamardClassScale S
  let _ : Nonempty S := ⟨C.anchor⟩
  have live : α ≠ 0 := by
    intro hz
    have sq : α * α = (Fintype.card S : ℂ)⁻¹ := hadamardClassScale_mul_self
    rw [hz,zero_mul] at sq
    exact inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) sq.symm
  let label (a : Fin q) := (C.column a).1
  have onto : Function.Surjective label := by
    intro c
    refine ⟨C.column.symm (c,C.anchor),?_⟩
    simp [label]
  have placement (a : Fin q) (c : Code) : J a c = if label a = c then α else 0 :=
    C.classInclusion_apply a c
  have tUnit := C.neutralPassage_unitary F hadamard support
  have slide := restrictProbePassage_block_slide_of_isometry J C.classInclusion_isometry T tUnit.1 iso
  have keeps (j i : Code) (v : Code → ℂ) :
      ∃ w : Code → ℂ, passageBlock T j i *ᵥ (J *ᵥ v) = J *ᵥ w := by
    refine ⟨passageBlock V j i *ᵥ v,?_⟩
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,slide]
  have eUnit := reindexPassage_unitary (Equiv.prodComm Code Code) (Equiv.prodComm Code Code) V iso coiso
  have vCable := successiveCablePassage_unitary V V iso coiso iso coiso
  have eCable := successiveCablePassage_unitary E E eUnit.1 eUnit.2 eUnit.1 eUnit.2
  have probeCopy := (C.neutralPassage_codeCopyNatural F hadamard support).1
  have otherCopy := (C.neutralPassage_hostCopyNatural F hadamard support).1
  have probeMerge := probeCopy.restrict_probe_product J C.classInclusion_isometry keeps
  have hostMerge := coarseClassPassage_copyRight label onto J α live placement T C.classInclusion_isometry keeps otherCopy
  have probeUnit (a : Code) : ∑ b, passageBlock T a b = 1 := by
    simpa only [Matrix.of_apply,one_smul] using
      (matrixPassNatural_unitPoint_iff T (Matrix.of fun _ _ => (1 : ℂ))).mp
        (C.neutralPassage_codeUnitNatural F hadamard support) a
  have reduced := checkerboardBlockProjections_of_copyNatural T tUnit.1 tUnit.2 probeCopy probeUnit
  have units : ProbeExchangeUnits T := by
    constructor
    · intro a j b
      simpa only [Matrix.sum_apply,Matrix.one_apply,passageBlock] using
        congrFun (congrFun (probeUnit j) a) b
    · intro a j i
      let U := secondProbeExchange T
      have read : (∑ b, passageBlock U a b) = 1 := by
        simpa only [Matrix.of_apply,one_smul] using
          (matrixPassNatural_unitPoint_iff U (Matrix.of fun _ _ => (1 : ℂ))).mp
            (C.neutralPassage_hostUnitNatural support) a
      simpa only [Matrix.sum_apply,Matrix.one_apply,passageBlock,secondProbeExchange,
        Matrix.submatrix_apply,Equiv.prodComm_apply,Prod.swap,U] using congrFun (congrFun read j) i
  exact ⟨probeMerge,by simpa only [Matrix.conjTranspose_conjTranspose] using (probeMerge.adjoint vCable.2 iso),
    hostMerge,by simpa only [Matrix.conjTranspose_conjTranspose] using (hostMerge.adjoint eCable.2 eUnit.1),
    coarseClassPassage_units label onto J α live placement T C.classInclusion_isometry keeps reduced units⟩

end SymPlGH.TwoSorted.MaskedHadamardClassNumbering
