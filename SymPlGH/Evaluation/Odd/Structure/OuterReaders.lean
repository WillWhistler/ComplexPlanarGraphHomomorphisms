module

public import SymPlGH.Evaluation.Odd.Structure.OuterCarrier
public import SymPlGH.Evaluation.Frames.PointReader
public import SymPlGH.Problem.Placed.PlacedAnchorTransparency
public import SymPlGH.Core.ProbeCompressionFaithful

/-!
# The readers of the charged carriers by the outer codes (Lemma 15.16 and Theorem 15.11)

Lemma 15.16 (the reader `ρ := (I ⊗ p_0^*) c_0` of a carrier by the copied point `p_0` of `O_R`), Theorem 15.11
(the point of `O_R` is transparent through its own neutral shore, and the same for `O_L`; the self-passages with both
point flips, the literal mixed exchange), Lemma 13.19.

* `SupportFinePalette.outerPoints_transparent`: the class self-passage of each outer code passes its
  copied point (the reference class) literally, `V(e_{p} ⊗ x) = x ⊗ e_{p}` (Theorem 15.11, restricted
  to the class range).
* `outerCodeFamily_pointFlips_right`, `outerCodeFamily_pointFlips_left`: the point flips of the outer
  code family at a point transparent through the self-passage (the mixed crossing is literal).
* `OddSupportPair.outerReaders_of_cyclic`: at every grade both charged carriers of
  `outerCarriers_of_cyclic` carry the readers by `O_R` at its copied point and by `O_L` at its
  copied point, `ρ_j = passageBlock (pass s) p j` (Section 44).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition
open scoped Matrix Classical

variable {CL CR : Type} [Fintype CL] [DecidableEq CL] [Fintype CR] [DecidableEq CR]

/-- A self-passage that is self-adjoint and passes `p` literally from the input side has the literal
row at output `(p, a)`. -/
theorem selfPassage_row_of_transparent {C : Type} [Fintype C] [DecidableEq C]
    {V : Matrix (C × C) (C × C) ℂ} (selfAdjoint : Vᴴ = V) (p : C)
    (transparent : ∀ j, passageBlock V j p = if j = p then 1 else 0) (a : C) (i : C × C) :
    V (p, a) i = if i = (a, p) then 1 else 0 := by
  have h := congrArg (fun M => M (p, a) i) selfAdjoint.symm
  simp only [Matrix.conjTranspose_apply] at h
  rw [h]
  have e := congrArg (fun M : Matrix C C ℂ => M i.1 a) (transparent i.2)
  simp only [passageBlock] at e
  rw [e]
  obtain ⟨i₁, i₂⟩ := i
  by_cases h₂ : i₂ = p
  · subst h₂
    by_cases h₁ : i₁ = a
    · subst h₁; simp
    · simp [h₁]
  · simp [h₂]

/-- **The point flips of the outer code family at a point of `O_R`.** -/
theorem outerCodeFamily_pointFlips_right {VL : Matrix (CL × CL) (CL × CL) ℂ}
    {VR : Matrix (CR × CR) (CR × CR) ℂ} (hL : SelfPassageLaws VL) (hR : SelfPassageLaws VR) (p : CR)
    (transparent : ∀ j, passageBlock VR j p = if j = p then 1 else 0) :
    (outerCodeFamily VL VR hL hR).PointFlips true p := by
  intro t a i
  cases t
  · obtain ⟨i₁, i₂⟩ := i
    change (1 : Matrix (CL × CR) (CL × CR) ℂ) (a, p) (i₁, i₂) = _
    rw [Matrix.one_apply]
    split_ifs with e₁ e₂ e₂ <;> first | rfl | exact absurd e₁.symm e₂ | exact absurd e₂.symm e₁
  · exact selfPassage_row_of_transparent hR.selfAdjoint p transparent a i

/-- **The point flips of the outer code family at a point of `O_L`.** -/
theorem outerCodeFamily_pointFlips_left {VL : Matrix (CL × CL) (CL × CL) ℂ}
    {VR : Matrix (CR × CR) (CR × CR) ℂ} (hL : SelfPassageLaws VL) (hR : SelfPassageLaws VR) (p : CL)
    (transparent : ∀ j, passageBlock VL j p = if j = p then 1 else 0) :
    (outerCodeFamily VL VR hL hR).PointFlips false p := by
  intro t a i
  cases t
  · exact selfPassage_row_of_transparent hL.selfAdjoint p transparent a i
  · obtain ⟨i₁, i₂⟩ := i
    change (1 : Matrix (CR × CL) (CR × CL) ℂ) (a, p) (i₁, i₂) = _
    rw [Matrix.one_apply]
    split_ifs with e₁ e₂ e₂ <;> first | rfl | exact absurd e₁.symm e₂ | exact absurd e₂.symm e₁

end SymPlGH.Evaluation.Frames

namespace SymPlGH.TwoSorted

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
open scoped Classical Matrix Kronecker

variable {q : ℕ}

/-- The block of a class restriction at a literal block of the uncompressed passage. -/
private theorem restrict_block_of_literal {X C : Type} [Fintype X] [DecidableEq X] [Fintype C]
    [DecidableEq C] (J : Matrix X C ℂ) (iso : Jᴴ * J = 1) (V : Matrix (X × C) (C × X) ℂ) (p : C)
    (literal : ∀ j, passageBlock V j p = if j = p then 1 else 0) (j : C) :
    passageBlock (restrictBetweenCurrentCharts J J V) j p = if j = p then 1 else 0 := by
  have e : restrictBetweenCurrentCharts J J V = restrictProbePassage J V := by
    rw [restrictBetweenCurrentCharts, restrictProbePassage_eq_compression, Matrix.mul_assoc]
  rw [e, restrictProbePassage_block, literal]
  by_cases h : j = p <;> simp [h, iso]

/-- **(Theorem 15.11) on the class ranges**: the class self-passage of each outer code passes its copied
point, the reference class, literally from the input side. -/
theorem SupportFinePalette.outerPoints_transparent {H : Matrix (Fin q) (Fin q) ℂ}
    {S T : Finset (Fin q)} (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR)
    (CL : MaskedHadamardClassNumbering Hᵀ T) (FL : MaskedDoubleHadamardForm CL) :
    (∀ j, passageBlock (restrictBetweenCurrentCharts CR.classInclusion CR.classInclusion
        CR.neutralPassage) j CR.referenceClass = if j = CR.referenceClass then 1 else 0) ∧
      (∀ j, passageBlock (restrictBetweenCurrentCharts CL.classInclusion CL.classInclusion
        CL.neutralPassage) j CL.referenceClass = if j = CL.referenceClass then 1 else 0) := by
  obtain ⟨Q, R, core, hadamard, common, periodic, M, power, edge, left, right, conj, keep, finite, sLive,
    tLive, _, _, _, _, maskR, placedMaskR, readMaskR, _, _, _, _, maskL, placedMaskL, readMaskL, _, _, _,
    _⟩ := X
  subst core
  have periodicT : ∀ a b, Q.transpose.block a b ^ R.transpose.leftOrder = 1 := by
    intro a b
    change Q.block b a ^ R.rightOrder = 1
    rw [common]
    exact periodic b a
  have embedTorsion (a b : Fin q) : Q.field.complexEmbedding (Q.block a b) ^ R.leftOrder = 1 := by
    rw [← map_pow, periodic, map_one]
  have finiteT {n : ℕ} (word : Fin n → Bool) : (ResidueBoundaryGadget.rays R.transpose word).Finite :=
    ResidueBoundaryGadget.finite_rays_transpose R (fun i => !word i) word
      (fun i => (Bool.not_not (word i)).symm) (finite _)
  have commonT : R.transpose.rightOrder = R.transpose.leftOrder := common.symm
  have embedTorsionT (a b : Fin q) :
      Q.transpose.field.complexEmbedding (Q.transpose.block a b) ^ R.transpose.leftOrder = 1 := by
    rw [← map_pow, periodicT, map_one]
  let maskT := placedMaskL.swapShores
  obtain ⟨A₀⟩ := nonempty_placedMaskedHadamardForm (R := R) Q.field.complexEmbedding embedTorsion
    hadamard common maskR placedMaskR S sLive readMaskR (finite _) (finite _)
  obtain ⟨B₀⟩ := nonempty_placedMaskedHadamardForm (R := R.transpose) Q.transpose.field.complexEmbedding
    embedTorsionT hadamard.transpose commonT maskL maskT T tLive readMaskL (finiteT _) (finiteT _)
  let A : PlacedMaskedHadamardForm R Q.field.complexEmbedding S :=
    ⟨CR, FR, A₀.classMean, A₀.classSupport, A₀.charged⟩
  let B : PlacedMaskedHadamardForm R.transpose Q.transpose.field.complexEmbedding T :=
    ⟨CL, FL, B₀.classMean, B₀.classSupport, B₀.charged⟩
  obtain ⟨GA⟩ := A.nonempty_placedNeutralClassRectangle common periodic hadamard
  obtain ⟨GB⟩ := B.nonempty_placedNeutralClassRectangle commonT periodicT hadamard.transpose
  exact ⟨restrict_block_of_literal _ CR.classInclusion_isometry _ _
      (GA.transparentAtMask_of_commonPeriod FR hadamard A₀.classSupport placedMaskR readMaskR common
        periodic (finite _)),
    restrict_block_of_literal _ CL.classInclusion_isometry _ _
      (GB.transparentAtMask_of_commonPeriod FL hadamard.transpose B₀.classSupport maskT readMaskL commonT
        periodicT (finiteT _))⟩

end SymPlGH.TwoSorted

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ}

end SymPlGH.Evaluation.Odd
