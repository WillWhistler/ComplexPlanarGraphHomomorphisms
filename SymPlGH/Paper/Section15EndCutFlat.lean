module

public import SymPlGH.Evaluation.Odd.Record.Cut.CutJEndCutCount
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJEndCutPassAt
public import SymPlGH.Evaluation.Odd.Fine.FlatCupAction
public import SymPlGH.Evaluation.Odd.Record.LineBends

@[expose] public section

attribute [local simp] Function.swap

/-!
# The end cut at the fine cut, read flat (Lemma 15.17, Step 5a)

At a cut of the balanced word category with a vacuum `W`, the end cut through the passage of the vacuum
at the scale `k² d_B` (`CutVacuumCentre.endCutPass`) is the map `D` of Step (5a) of the proof of
Lemma 15.17: the two legs of the cup of the vacuum, the projection onto the centre applied to the first,
multiplied to the argument from the two sides, the second after it has been carried past the argument.
Read flat, in the coordinates of the matching-cut algebra of the host (`hostFlatMul`, `hostFlatProj`):

* `mat_adjoint_mul_tensor_mul`: for maps `f`, `g` of a host, `μ (f ⊗ g) μ^*` reads `m (f ⊗ g) mᴴ`;
* `endCutPass_flat`: **the end cut reads `d_B k² · m (P₀ ⊗ Λ) mᴴ`**, with `P₀` the
  grade-zero projection and `Λ` the loop projection of the whole host, read flat;
* `endCutPass_flat_eq_diag`: **when the block units pass the host literally, it is
  the diagonal cut** `x ↦ Σ_a p_a x p_a`, `Σ_a R_{p_a} L_{p_a}` over the left and right multiplications
  by the vectors `p_a = k s_a` of complete block units of the vacuum, with the scalar `1`;
* `fineCut_endCutPassW_flat`, `cell_jEndCutPass_flat`: the first statement at a component of the
  fine opening, and at the component of a cell with its scale `jEndScale = k² d_B`; and
  `cell_jEndCutPass_flat_eq_diag`, the second one there.

The left multiplication by `k s_a` is the flat block matrix of the block unit: it is
`frobeniusLeftAction m (vecCol (k • mat(s_a) 1))`, the form of `CutVacuumCentre.vacBlockMat_eq`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair
  SymPlGH.CopyPartition SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open SymPlGH.Decision.Compile.Bal.OddCol (mat_whiskerLeft_balancedVec)
open scoped Kronecker

attribute [local instance] StrandComponent.positionGroup

section Matrices

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The left multiplication by a vector, applied to a vector: `L_u y = m (u ⊗ y)`. -/
theorem leftAction_vecCol_mulVec (m : Matrix X (X × X) ℂ) (u y : X → ℂ) :
    frobeniusLeftAction m (vecCol u) *ᵥ y = m *ᵥ fun r => u r.1 * y r.2 := by
  funext i
  simp only [frobeniusLeftAction, insertLeftUnit, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.submatrix_apply, kroneckerMap_apply, Matrix.one_apply, vecCol, Matrix.of_apply, id]
  simp only [Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- The right multiplication by a vector, applied to a vector: `R_u y = m (y ⊗ u)`. -/
theorem frobRight_vecCol_mulVec (m : Matrix X (X × X) ℂ) (u y : X → ℂ) :
    frobRight m (vecCol u) *ᵥ y = m *ᵥ fun r => y r.1 * u r.2 := by
  funext i
  simp only [frobRight, Matrix.mulVec, dotProduct, Matrix.of_apply, vecCol]
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun a _ => Finset.sum_mul _ _ _]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

end Matrices

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}
  {A : L → BimCat F}

section Host

variable {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
  (Hs : GradedHost (BalObj.monoidalDagger A) Γ)

/-- **A product of a host after two maps of its legs and the coproduct, read flat**:
`μ (f ⊗ g) μ^*` reads `m (f ⊗ g) mᴴ` in the flat coordinates. -/
theorem mat_adjoint_mul_tensor_mul (f g : Hs.H ⟶ Hs.H) :
    mat (BalObj.hom ((BalObj.monoidalDagger A).adjoint Hs.mul ≫ (f ⊗ₘ g) ≫ Hs.mul)) =
      hostFlatMul Hs * (mat (BalObj.hom f) ⊗ₖ mat (BalObj.hom g)) * (hostFlatMul Hs)ᴴ := by
  have k := Eb_kron (BalObj.hom f) (BalObj.hom g)
  have e : mat (BalObj.hom ((BalObj.monoidalDagger A).adjoint Hs.mul ≫ (f ⊗ₘ g) ≫ Hs.mul)) =
      mat (BalObj.hom Hs.mul) * mat (BalObj.hom f ⊗ₘ BalObj.hom g) * (mat (BalObj.hom Hs.mul))ᴴ := by
    rw [bal_mat_comp, bal_mat_comp, bal_mat_adjoint]
    rfl
  rw [e]
  unfold hostFlatMul
  rw [conjTranspose_mul, conjTranspose_conjTranspose]
  calc mat (BalObj.hom Hs.mul) * mat (BalObj.hom f ⊗ₘ BalObj.hom g) * (mat (BalObj.hom Hs.mul))ᴴ
      = mat (BalObj.hom Hs.mul) * ((Eb Hs.H.bo Hs.H.bo)ᴴ * Eb Hs.H.bo Hs.H.bo *
          mat (BalObj.hom f ⊗ₘ BalObj.hom g)) * (mat (BalObj.hom Hs.mul))ᴴ := by
        rw [Eb_iso, Matrix.one_mul]
    _ = mat (BalObj.hom Hs.mul) * (Eb Hs.H.bo Hs.H.bo)ᴴ *
          ((mat (BalObj.hom f) ⊗ₖ mat (BalObj.hom g)) * Eb Hs.H.bo Hs.H.bo) *
          (mat (BalObj.hom Hs.mul))ᴴ := by
        rw [k]; simp only [Matrix.mul_assoc]
    _ = mat (BalObj.hom Hs.mul) * (Eb Hs.H.bo Hs.H.bo)ᴴ * (mat (BalObj.hom f) ⊗ₖ mat (BalObj.hom g)) *
          (Eb Hs.H.bo Hs.H.bo * (mat (BalObj.hom Hs.mul))ᴴ) := by
        simp only [Matrix.mul_assoc]

end Host

variable {R : PositiveRead (BalObj.monoidalDagger A)} {Ks : CutStrands R} {Cr : CutCrossingsCore Ks}

section Vacuum

variable (W : CutVacuumCentre Cr)

/-- **The end cut through the passage of the vacuum, read flat** (Lemma 15.17, Step 5a): at the scale
`k² d_B` it is `d_B k² · m (P₀ ⊗ Λ) mᴴ`, with the grade-zero projection `P₀` and the loop projection `Λ`
of the whole host. -/
theorem endCutPass_flat :
    mat (BalObj.hom (W.endCutPass ((W.k : ℂ) ^ 2 * (W.V.dB : ℂ)))) =
      ((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) • (hostFlatMul Ks.host *
        (hostFlatProj Ks.host 0 ⊗ₖ W.hostLoopProj.flat) * (hostFlatMul Ks.host)ᴴ) := by
  rw [W.endCutPass_product]
  change ((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) • mat (BalObj.hom ((BalObj.monoidalDagger A).adjoint Ks.host.mul ≫
    (W.V.e ⊗ₘ W.whole.loopProjH) ≫ Ks.host.mul)) = _
  congr 1
  refine (mat_adjoint_mul_tensor_mul Ks.host W.V.e W.whole.loopProjH).trans ?_
  rw [W.e_proj_zero]
  rfl

/-- The flat vector `k s` of a state `s` of the host: its matrix applied to the unit of the reference,
scaled by the scale `k` of the product of the vacuum. -/
abbrev scaledStateVec (s : 𝟙_ (BalObj A) ⟶ Ks.hostObj) : Ks.hostObj.bo.bim.ι → ℂ :=
  (W.k : ℂ) • (mat (BalObj.hom s) *ᵥ unitVec F)

/-- The left multiplication by a state, scaled by `k`, read flat: `L_{k s}`. -/
theorem mat_stateLMul (s : 𝟙_ (BalObj A) ⟶ Ks.hostObj) :
    mat (BalObj.hom ((W.k : ℂ) • stateLMul Ks.hostMul s)) =
      frobeniusLeftAction (hostFlatMul Ks.host) (vecCol (scaledStateVec W s)) := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun y => ?_
  rw [Matrix.toLin'_apply]
  refine Eq.trans ?_ (leftAction_vecCol_mulVec (hostFlatMul Ks.host) (scaledStateVec W s) y).symm
  change ((W.k : ℂ) • mat ((λ_ Ks.hostObj.bo).inv ≫ (BalObj.hom s ▷ Ks.hostObj.bo) ≫
    BalObj.hom Ks.hostMul)) *ᵥ y = _
  rw [Matrix.smul_mulVec, mat_comp_mulVec, mat_comp_mulVec, mat_leftUnitor_inv_mulVec]
  change (W.k : ℂ) • (mat (BalObj.hom Ks.hostMul) *ᵥ (mat (BalObj.hom s ▷ Ks.hostObj.bo) *ᵥ
    balancedVec (unitVec F) y)) = _
  rw [mat_whiskerRight_balancedVec]
  unfold hostFlatMul balancedVec
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
  congr 1
  rw [← Matrix.mulVec_smul]
  congr 1
  funext r
  simp only [Pi.smul_apply, smul_eq_mul, scaledStateVec]
  ring

/-- The right multiplication by a state, scaled by `k`, read flat: `R_{k s}`. -/
theorem mat_stateRMul (s : 𝟙_ (BalObj A) ⟶ Ks.hostObj) :
    mat (BalObj.hom ((W.k : ℂ) • stateRMul Ks.hostMul s)) =
      frobRight (hostFlatMul Ks.host) (vecCol (scaledStateVec W s)) := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun y => ?_
  rw [Matrix.toLin'_apply]
  refine Eq.trans ?_ (frobRight_vecCol_mulVec (hostFlatMul Ks.host) (scaledStateVec W s) y).symm
  change ((W.k : ℂ) • mat ((ρ_ Ks.hostObj.bo).inv ≫ (Ks.hostObj.bo ◁ BalObj.hom s) ≫
    BalObj.hom Ks.hostMul)) *ᵥ y = _
  rw [Matrix.smul_mulVec, mat_comp_mulVec, mat_comp_mulVec, mat_rightUnitor_inv_mulVec]
  change (W.k : ℂ) • (mat (BalObj.hom Ks.hostMul) *ᵥ (mat (Ks.hostObj.bo ◁ BalObj.hom s) *ᵥ
    balancedVec y (unitVec F))) = _
  rw [mat_whiskerLeft_balancedVec]
  unfold hostFlatMul balancedVec
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
  congr 1
  rw [← Matrix.mulVec_smul]
  congr 1
  funext r
  simp only [Pi.smul_apply, smul_eq_mul, scaledStateVec]
  ring

theorem mat_bal_finsum {X Y : BalObj A} {ι : Type} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    mat (BalObj.hom (∑ a ∈ s, f a)) = ∑ a ∈ s, mat (BalObj.hom (f a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, ← ih]
    rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι] {U : W.V.BlockUnits ι (𝟙 (𝟙_ (BalObj A)))}

/-- **The end cut by complete block units, read flat**: `x ↦ Σ_a p_a x p_a`, the sum over the block
units of the right and left multiplications by `p_a = k s_a`. -/
theorem endCut_flat :
    mat (BalObj.hom (W.endCut U.p)) =
      ∑ a, frobRight (hostFlatMul Ks.host) (vecCol (scaledStateVec W (U.p a))) *
        frobeniusLeftAction (hostFlatMul Ks.host) (vecCol (scaledStateVec W (U.p a))) := by
  unfold CutVacuumCentre.endCut
  rw [mat_bal_finsum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [bal_mat_comp, mat_stateLMul W, mat_stateRMul W]
  rfl

/-- **The end cut is the diagonal cut when the block units pass the host literally** (Lemma 15.17,
Step 5a): for complete block units of the vacuum whose host states pass the host cable literally, the
end cut through the passage at the scale `k² d_B`, read flat, is `Σ_a R_{p_a} L_{p_a}`, the map
`x ↦ Σ_a p_a x p_a`, with the scalar `1`. -/
theorem endCutPass_flat_eq_diag (hU : U.Complete)
    (hlitL : ∀ i, (λ_ Ks.hostObj).inv ≫ (W.posState U i ▷ Ks.hostObj) ≫ Cr.hostCable =
      (ρ_ Ks.hostObj).inv ≫ (Ks.hostObj ◁ W.posState U i)) :
    mat (BalObj.hom (W.endCutPass ((W.k : ℂ) ^ 2 * (W.V.dB : ℂ)))) =
      ∑ a, frobRight (hostFlatMul Ks.host) (vecCol (scaledStateVec W (U.p a))) *
        frobeniusLeftAction (hostFlatMul Ks.host) (vecCol (scaledStateVec W (U.p a))) := by
  rw [W.endCutPass_eq_endCut hU hlitL, endCut_flat W]

end Vacuum

section Fine

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL}

/-- **The end cut through the passage at a component of the fine opening, read flat**: at the scale
`k² d_B`, `d_B k² · m (P₀ ⊗ Λ) mᴴ` in the coordinates of the matching-cut algebra of the fine cut. -/
theorem fineCut_endCutPassW_flat (c : FineCut d) :
    mat (BalObj.hom (c.endCutPassW ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ)))) =
      ((c.vacuum.V.dB : ℂ) * (c.vacuum.k : ℂ) ^ 2) • (hostFlatMul c.strands.host *
        (hostFlatProj c.strands.host 0 ⊗ₖ c.vacuum.hostLoopProj.flat) * (hostFlatMul c.strands.host)ᴴ) :=
  endCutPass_flat c.vacuum

end Fine

section Cell

open SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- **The end cut of the cell, read flat** (Lemma 15.17, Step 5a): the end cut through the passage at
the component of the cell with the scale `jEndScale = k² d_B` reads `jEndScale · m (P₀ ⊗ Λ) mᴴ`. -/
theorem cell_jEndCutPass_flat :
    mat (BalObj.hom (Y.jFineCut.endCutPassW Y.jEndScale)) =
      Y.jEndScale • (hostFlatMul Y.jFineCut.strands.host *
        (hostFlatProj Y.jFineCut.strands.host 0 ⊗ₖ Y.jFineCut.vacuum.hostLoopProj.flat) *
        (hostFlatMul Y.jFineCut.strands.host)ᴴ) :=
  (endCutPass_flat Y.jFineCut.vacuum).trans (congrArg (· • _) (mul_comm _ _))

/-- **The end cut of the cell is the diagonal cut when the block units pass the host literally**:
`Σ_a R_{p_a} L_{p_a}` over complete block units of the vacuum of the component, with the scalar `1`. -/
theorem cell_jEndCutPass_flat_eq_diag {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Y.jFineCut.vacuum.V.BlockUnits ι (𝟙 _)} (hU : U.Complete)
    (hlitL : ∀ i, (λ_ Y.jFineCut.strands.hostObj).inv ≫ (Y.jFineCut.vacuum.posState U i ▷
        Y.jFineCut.strands.hostObj) ≫ Y.jFineCut.crossings.hostCable =
      (ρ_ Y.jFineCut.strands.hostObj).inv ≫ (Y.jFineCut.strands.hostObj ◁ Y.jFineCut.vacuum.posState U i)) :
    mat (BalObj.hom (Y.jFineCut.endCutPassW Y.jEndScale)) =
      ∑ a, frobRight (hostFlatMul Y.jFineCut.strands.host) (Fine.vecCol (scaledStateVec Y.jFineCut.vacuum (U.p a))) *
        frobeniusLeftAction (hostFlatMul Y.jFineCut.strands.host)
          (Fine.vecCol (scaledStateVec Y.jFineCut.vacuum (U.p a))) :=
  endCutPass_flat_eq_diag Y.jFineCut.vacuum hU hlitL

end Cell

end SymPlGH.Paper.Section15
