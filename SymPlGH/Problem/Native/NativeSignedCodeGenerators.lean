module

public import SymPlGH.Problem.Native.NativeSignedMaximalCode
public import SymPlGH.Core.Code.CodeProjectionCableNaturality
public import SymPlGH.Core.OrderedCablePassageUnitarity
public import SymPlGH.Core.MixedProbeProjectedPoint
public import SymPlGH.Core.JointTransparentCablePoint
public import SymPlGH.Problem.Native.NativeCodeUniformAtomRead

/-!
# COPY, the unit and the distinguished point on the occupied code

The checked same-shore passage restricts to the original maximal
code. The ordinary host product restricts to normalized COPY.
The projected uniform rank-one matrix marks the original point.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Kronecker

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {I X : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [DecidableEq X] [Nonempty X]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {word : Fin b → Bool} {p : Fin b → R.PortCurrent}
  (Q : NativeUniformCodeModel R side colour emb)
  {A : NativePacketCut R emb word p X} (W : NativePacketPassage A side colour)
  (control : CheckerboardEncoderControl R side colour emb)

local notation "Atom" => Fin Q.split.blockCount
local notation "host" => neutralChannelWord side
local notation "M" => (matrixHostProductMatrix : Matrix (I × I) ((I × I) × (I × I)) ℂ)
local notation "μ" => (coordinateCopy (C := Atom))ᴴ
local notation "η" => (1 : I → ℂ)

variable (root : Fin Q.split.blockCount)

local notation "J" => Q.codeAtomProbeChart root
local notation "R₀" => W.sameShoreEnd
local notation "R₁" => restrictProbePassage J R₀

omit [Nonempty I] in
private theorem code_atom_product :
    M * (J ⊗ₖ J) = (Q.codeAtomLength root)⁻¹ • (J * μ) := by
  let P₀ := Q.split.codeAtom
  let z := (Q.codeAtomLength root)⁻¹
  ext p ⟨a,d⟩
  have column : (J ⊗ₖ J).col (a,d) = matrixHostPairEntries (z • P₀ a) (z • P₀ d) := by
    funext x
    rfl
  have entry := congrFun (matrixHostProductMatrix_mulVec (z • P₀ a) (z • P₀ d)) p
  rw [← column, ← Matrix.col_mul_eq_mulVec_col] at entry
  have right : (J * μ) p (a,d) = if a = d then J p a else 0 := by
    rw [Matrix.mul_apply]
    by_cases same : a = d
    · subst d
      simp [Matrix.conjTranspose_apply,coordinateCopy]
    · have no (j : Atom) : (a,d) ≠ (j,j) := fun h => same ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)
      simp [same,coordinateCopy,no]
  change (M * (J ⊗ₖ J)) p (a,d) = z * (J * μ) p (a,d)
  rw [show (M * (J ⊗ₖ J)) p (a,d) = entries ((z • P₀ a) * (z • P₀ d)) p from entry,right,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,Q.split.codeAtom_mul]
  by_cases same : a = d
  · rw [ite_eq_left same,ite_eq_left same]
    change (z*z) * P₀ a p.1 p.2 = z * (z * P₀ a p.1 p.2)
    exact mul_assoc _ _ _
  · simp only [ite_eq_right same,smul_zero,mul_zero,entries,Matrix.zero_apply]

variable (finite : (ResidueBoundaryGadget.rays R (operatorContour (neutralChannelWord side)
    (neutralChannelWord side))).Finite)

local notation "iso" => Q.codeAtomProbeChart_isometry root

include control finite in
private theorem code_pass_unitary :
    R₁ᴴ * R₁ = 1 ∧ R₁ * R₁ᴴ = 1 :=
  restrictProbePassage_unitary J iso R₀ W.sameShoreEnd_unitary.1
    (Q.signedMatrixEnd_keeps_code W control root finite)

include control finite in
private theorem codeInclusion_natural : MatrixPassNatural R₁ᴴ R₀ᴴ J := by
  apply matrixCarrierNaturality_inverse R₁ R₀ J _ (Q.code_pass_unitary W control root finite).2
    W.sameShoreEnd_unitary.1
  exact restrictProbePassage_slide J R₀ (restrictProbePassage_block_slide J iso R₀
    (Q.signedMatrixEnd_keeps_code W control root finite))

include control finite in
/-- The original normalized code product and COPY pass the
same signed packet through the actual invariant code cut. -/
theorem signedCodeEnd_copy :
    MatrixPassNatural (successiveCablePassage R₁ᴴ R₁ᴴ) R₁ᴴ μ ∧
      MatrixPassNatural R₁ᴴ (successiveCablePassage R₁ᴴ R₁ᴴ) (coordinateCopy (C := Atom)) := by
  have through := Q.codeInclusion_natural W control root finite
  have small := Q.code_pass_unitary W control root finite
  have big := W.sameShoreEnd_unitary
  have bigPair := successiveCarrierPassage_unitary R₀ R₀ big.1 big.2 big.1 big.2
  have old := matrixCarrierNaturality_inverse (successiveCarrierPassage R₀ R₀) R₀ M W.sameShoreEnd_product
    bigPair.2 big.1
  rw [successiveCarrierPassage_adjoint] at old
  have action := old.mul (through.kronecker through)
  rw [Q.code_atom_product root] at action
  have scaled := action.smul (Q.codeAtomLength root)
  rw [smul_smul,mul_inv_cancel₀ (Q.atomChartLength_live root),one_smul] at scaled
  have back := through.adjoint (by simpa only [Matrix.conjTranspose_conjTranspose] using small.1)
    (by simpa only [Matrix.conjTranspose_conjTranspose] using big.2)
  have exactRead := back.mul scaled
  rw [← Matrix.mul_assoc,iso,Matrix.one_mul] at exactRead
  have smallPair := successiveCablePassage_unitary R₁ᴴ R₁ᴴ
    (by simpa only [Matrix.conjTranspose_conjTranspose] using small.2)
    (by simpa only [Matrix.conjTranspose_conjTranspose] using small.1)
    (by simpa only [Matrix.conjTranspose_conjTranspose] using small.2)
    (by simpa only [Matrix.conjTranspose_conjTranspose] using small.1)
  refine ⟨exactRead,?_⟩
  simpa only [Matrix.conjTranspose_conjTranspose] using exactRead.adjoint smallPair.2
    (by simpa only [Matrix.conjTranspose_conjTranspose] using small.2)

omit [Nonempty I] [Nonempty X] in
private theorem originalPairedUniform_natural :
    MatrixPassNatural unitCarrierPassage R₀ᴴ (Matrix.of fun (_ : I × I) (_ : Unit) => (1 : ℂ)) := by
  rw [NativePacketPassage.sameShoreEnd,Matrix.conjTranspose_conjTranspose,matrixPassNatural_unitPoint_iff]
  rintro ⟨a,d⟩
  simp only [Matrix.of_apply,one_smul,Fintype.sum_prod_type,passageBlock_successiveCablePassage,
    ← Matrix.mul_sum,W.blocks.rowSum,Matrix.mul_one]

include control finite in
/-- The point on the original code passes with coefficient one.
The same physical source passage supplies both host rails. -/
theorem signedCodeEnd_point
    (line : ∀ a, Q.split.codeAtom a *ᵥ η = if a = root then η else 0) :
    MatrixPassNatural unitCarrierPassage R₁ᴴ (Matrix.of fun (i : Atom) (_ : Unit) => if i = root then 1 else 0) := by
  let α := Q.codeAtomLength root
  let ρ : ℂ := ((Fintype.card I : ℂ) / (Q.split.size root : ℂ)) * α
  let e : Atom → ℂ := Pi.single root 1
  let u := Matrix.of fun (_ : I × I) (_ : Unit) => (1 : ℂ)
  let v := Matrix.of fun (a : Atom) (_ : Unit) => if a = root then (1 : ℂ) else 0
  have projected : (J * Jᴴ) *ᵥ (1 : I × I → ℂ) = ρ • (J *ᵥ e) := by
    rw [Q.codeAtomProbeChart_projection root,Q.commutantChannel_mulVec_uniform root line,
      Q.codeAtomProbeChart_scaled root root]
    rw [show e = Pi.single root (1 : ℂ) from rfl,Matrix.mulVec_single_one,smul_smul]
  have readVec := congrArg (Jᴴ *ᵥ ·) projected
  rw [Matrix.mulVec_mulVec,← Matrix.mul_assoc,iso,Matrix.one_mul,Matrix.mulVec_smul,
    Matrix.mulVec_mulVec,iso,Matrix.one_mulVec] at readVec
  have read : Jᴴ * u = ρ • v := by
    ext a ⟨⟩
    have cell := congrFun readVec a
    change ∑ k, Jᴴ a k * 1 = ρ * (if a = root then 1 else 0)
    simpa only [Matrix.mulVec,dotProduct,Pi.one_apply,Pi.smul_apply,smul_eq_mul,e,Pi.single_apply] using cell
  have through := Q.codeInclusion_natural W control root finite
  have small := Q.code_pass_unitary W control root finite
  have big := W.sameShoreEnd_unitary
  have back := through.adjoint (by simpa only [Matrix.conjTranspose_conjTranspose] using small.1)
    (by simpa only [Matrix.conjTranspose_conjTranspose] using big.2)
  have placement := back.mul (originalPairedUniform_natural W)
  change MatrixPassNatural unitCarrierPassage R₁ᴴ (Jᴴ * u) at placement
  rw [read] at placement
  have live : ρ ≠ 0 := mul_ne_zero (div_ne_zero
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (Nat.cast_ne_zero.mpr (Q.split.size_pos root).ne'))
    (Q.atomChartLength_live root)
  have reset := placement.smul ρ⁻¹
  rw [smul_smul,inv_mul_cancel₀ live,one_smul] at reset
  exact reset

include control finite in
/-- The full uniform code column passes the literal packet.
Adjointing this square gives the deletion of the same code
position on the original asymmetric boundary. -/
theorem signedCodeEnd_unit :
    let u := Matrix.of (fun (_ : Atom) (_ : Unit) => (1 : ℂ))
    MatrixPassNatural unitCarrierPassage R₁ᴴ u ∧
      MatrixPassNatural R₁ᴴ unitCarrierPassage uᴴ := by
  let α := Q.codeAtomLength root
  let e := Matrix.of fun (x : I × I) (_ : Unit) => entries (1 : Matrix I I ℂ) x
  let smallUnit := Matrix.of fun (_ : Atom) (_ : Unit) => (1 : ℂ)
  let E := unitCarrierPassage (H := X)
  have unitary := unitCarrierPassage_unitary (X := X)
  have lifted : R₀ * ((1 : Matrix X X ℂ) ⊗ₖ e) = (e ⊗ₖ (1 : Matrix X X ℂ)) * Eᴴ := by
    rw [matrixCarrierNaturality_iff_block]
    intro a b
    ext t ⟨⟩
    have exactBlock := congrFun (W.sameShoreEnd_block_identity a b) t
    have unitBlock : passageBlock Eᴴ a b () () = if a = b then 1 else 0 := by
      by_cases equal : a = b
      · subst b
        simp [E,unitCarrierPassage,passageBlock]
      · simp [E,unitCarrierPassage,passageBlock,equal,Ne.symm equal]
    change (passageBlock R₀ a b *ᵥ entries (1 : Matrix I I ℂ)) t =
      ∑ x : Unit, entries (1 : Matrix I I ℂ) t * passageBlock Eᴴ a b x ()
    rw [Fintype.sum_unique,unitBlock,exactBlock]
    by_cases equal : a = b <;> simp [equal]
  have ambient := matrixCarrierNaturality_inverse Eᴴ R₀ e lifted
    (by simpa only [Matrix.conjTranspose_conjTranspose] using unitary.1) W.sameShoreEnd_unitary.1
  rw [Matrix.conjTranspose_conjTranspose] at ambient
  have expanded : J * smallUnit = α⁻¹ • e := by
    ext ⟨i,j⟩ ⟨⟩
    change (∑ a : Atom, (α⁻¹ * Q.split.codeAtom a i j) * 1) = α⁻¹ * (1 : Matrix I I ℂ) i j
    simp only [mul_one, ← Finset.mul_sum]
    simpa only [Matrix.sum_apply] using congrArg (fun m : Matrix I I ℂ => α⁻¹ * m i j) Q.split.codeAtom_sum
  have live : α ≠ 0 := Q.atomChartLength_live root
  have normalized : Jᴴ * e = α • smallUnit := by
    have h := congrArg (Jᴴ * ·) expanded
    rw [← Matrix.mul_assoc,iso,Matrix.one_mul,Matrix.mul_smul] at h
    have paid := congrArg (α • ·) h
    rw [smul_smul,mul_inv_cancel₀ live,one_smul] at paid
    exact paid.symm
  have small := Q.code_pass_unitary W control root finite
  have back := (Q.codeInclusion_natural W control root finite).adjoint
    (by simpa only [Matrix.conjTranspose_conjTranspose] using small.1)
    (by simpa only [Matrix.conjTranspose_conjTranspose] using W.sameShoreEnd_unitary.2)
  have scaled := back.mul ambient
  rw [normalized] at scaled
  have kept := scaled.smul α⁻¹
  rw [smul_smul,inv_mul_cancel₀ live,one_smul] at kept
  exact ⟨kept,kept.adjoint unitary.2
    (by simpa only [Matrix.conjTranspose_conjTranspose] using small.2)⟩

end SymPlGH.TwoSorted.NativeUniformCodeModel
