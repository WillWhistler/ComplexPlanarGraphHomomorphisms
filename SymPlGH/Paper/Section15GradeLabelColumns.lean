module

public import SymPlGH.Paper.Section15GradeZeroEmbedding
public import SymPlGH.Paper.Section15GradeZeroOnes

@[expose] public section

/-!
# Lemma 15.27(iii): the minimal projections of `𝒜` lie in the part of grade zero of `F F^∨`

The label wire of the algebra `𝒜` of a side lies in `End(F) = F ⊗ F^∨`, spanned by the vectors `vec P_γ` of the
minimal projections. These vectors lie in the part of grade zero of the two-letter string `F F^∨`. With the numbering
adjoined at a component: the coproduct `μ^*` carries the part of grade zero of one letter isometrically into that of
two (`dup_gram_side`, the two copies fused by `fusion_carried`), so the part of grade zero of two letters fixes the cup
`μ^* 𝟙` (`twoSide_fixes_cup`); it commutes there with the numbered parts of the first letter
(`twoSide_comm_theta`), so it fixes `Σ_x Γ(h, x) ⊗ vec P_x` for every number `h`, and summing the coordinate
idempotents of one label over all the numbers separates the labels (`twoSide_fixes_label`). A dual letter has the
coordinates and the part of grade zero of the letter (`gradeZeroProj_unflag`), so the same holds on `F F^∨`
(`gradeZero_fixes_label`).

* `gradeLabelCol`: the vector `vec P_x` of a minimal projection on the string of two letters;
* `dup_gram_side`: `μ P₂ μ^* = P₁`;
* `twoSide_fixes_cup`: `P₂ μ^* 𝟙 = μ^* 𝟙`;
* `twoSide_fixes_label`, `gradeZero_fixes_label`: `P_{F F^∨} vec P_x = vec P_x`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Even.Record SymPlGH.TwoSorted MarkedRectangularOperator
  SymPlGH.Paper.StepsFamilyNumbering
open scoped Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}

variable (d) in
/-- The part of grade zero of the side of one letter, in the coordinates of two factors. -/
abbrev sideOneProj (b : Bool) : Matrix (fineWire d b × Unit) (fineWire d b × Unit) ℂ :=
  sideZeroProj d b [(b, false)]

variable (d) in
/-- The part of grade zero of the side of two letters, in the coordinates of three factors. -/
abbrev sideTwoProj (b : Bool) : Matrix (fineWire d b × (fineWire d b × Unit)) (fineWire d b × (fineWire d b × Unit)) ℂ :=
  sideZeroProj d b [(b, false), (b, false)]

section Cut

variable (c : FineCut d) (b : Bool)

/-- The projection of the component beside two letters. -/
abbrev glCutThree : Matrix (Fin c.k × (fineWire d b × (fineWire d b × Unit)))
    (Fin c.k × (fineWire d b × (fineWire d b × Unit))) ℂ :=
  liftTail (cutP₁ c b)

/-- The projection of the component beside one letter. -/
abbrev glCutTwo : Matrix (Fin c.k × (fineWire d b × Unit)) (Fin c.k × (fineWire d b × Unit)) ℂ :=
  liftTail (cutP₁ c b)

/-- The numbered part of the second letter at the number `g`, carried across the first. -/
abbrev glCarried (g : CutNum c b) : Matrix (Fin c.k × (fineWire d b × (fineWire d b × Unit)))
    (Fin c.k × (fineWire d b × (fineWire d b × Unit))) ℂ :=
  carryAcross (letterPn c b false) (numPartsOne c b g)

/-- The numbered part of the first letter at the number `h`, beside the second. -/
abbrev glTheta (h : CutNum c b) : Matrix (Fin c.k × (fineWire d b × (fineWire d b × Unit)))
    (Fin c.k × (fineWire d b × (fineWire d b × Unit))) ℂ :=
  liftTail (letterTheta c b false h)

theorem cutPk_two : cutPk c [(b, false), (b, false)] = glCutThree c b :=
  (liftTail_cutP₁_kron c b (fineWire d b × Unit)).symm

theorem cutPk_one : cutPk c [(b, false)] = glCutTwo c b :=
  (liftTail_cutP₁_kron c b Unit).symm

theorem glCutThree_idem : glCutThree c b * glCutThree c b = glCutThree c b := by
  rw [liftTail_mul, cutP₁_idem]

theorem glCutTwo_idem : glCutTwo c b * glCutTwo c b = glCutTwo c b := by
  rw [liftTail_mul, cutP₁_idem]

/-- The carried parts of the second letter commute with the projection of the component. -/
theorem glCutThree_glCarried (g : CutNum c b) :
    glCutThree c b * glCarried c b g = glCarried c b g * glCutThree c b := by
  have hu := letterPn_unitary c b false
  have hc : carryAcross (letterPn c b false) (cutPk c [(b, false)]) = glCutThree c b := by
    rw [← cutPk_two]
    exact carry_cutPkOn c (b, false) [(b, false)]
  rw [← hc]
  exact ((carryAcross_mul hu.2 _ _).symm.trans (congrArg (carryAcross (letterPn c b false))
    ((numPartsOn_cutParts c b [(b, false)]).comm g))).trans (carryAcross_mul hu.2 _ _)

theorem glCutThree_glTheta (h : CutNum c b) :
    glCutThree c b * glTheta c b h = glTheta c b h * glCutThree c b := by
  rw [liftTail_mul, liftTail_mul, (cutParts_letter c b).comm h]

theorem glCutThree_theta_theta (g h : CutNum c b) :
    glCutThree c b * (glTheta c b g * glTheta c b h) = if g = h then glCutThree c b * glTheta c b g else 0 := by
  rw [liftTail_mul, liftTail_mul, (cutParts_letter c b).orth g h]
  split_ifs
  · rw [liftTail_mul]
  · ext p q
    simp [liftY]

/-- The numbered part of a letter at the number `h`, beside the empty tail. -/
abbrev glThetaOne (h : CutNum c b) : Matrix (Fin c.k × (fineWire d b × Unit)) (Fin c.k × (fineWire d b × Unit)) ℂ :=
  liftTail (letterTheta c b false h)

/-- **The part of grade zero of two letters, numbered at the component**: `E ⊗ P₂ = E Σ_h C(Θ_{-h}) Θ_h`. -/
theorem cut_twoSide :
    glCutThree c b * ∑ h : CutNum c b, glCarried c b (0 - h) * glTheta c b h =
      (c.V * c.Vᴴ) ⊗ₖ sideTwoProj d b := by
  have e := cutPk_numPartsOn_zero c b [(b, false), (b, false)]
  rw [numPartsOn_cons_side c b false [(b, false)] 0, cutPk_two] at e
  exact e

theorem cut_oneSide : glCutTwo c b * glThetaOne c b 0 = (c.V * c.Vᴴ) ⊗ₖ sideOneProj d b := by
  have e := cutPk_numPartsOn_zero c b [(b, false)]
  rw [cutPk_one] at e
  have e2 : numPartsOne c b 0 = glThetaOne c b 0 := numPartsOne_eq c b 0
  rw [← e2]
  exact e

theorem card_cutNum : Fintype.card (CutNum c b) = fineCount d b := by
  change Fintype.card (Fin (d.codeFamily.slotCount c.sort b)) = _
  rw [Fintype.card_fin, c.full b]
  change Fintype.card (Fin (d.s b)) = _
  rw [Fintype.card_fin]

/-- The numbered parts of two letters commute with the projection of the component. -/
theorem glCutThree_sum_comm :
    glCutThree c b * ∑ h : CutNum c b, glCarried c b (0 - h) * glTheta c b h =
      (∑ h : CutNum c b, glCarried c b (0 - h) * glTheta c b h) * glCutThree c b := by
  have e := (numPartsOn_cutParts c b [(b, false), (b, false)]).comm 0
  rw [cutPk_two, numPartsOn_cons_side c b false [(b, false)] 0] at e
  exact e

theorem glCarried_eq (g : CutNum c b) :
    glCarried c b g = carryAcross (letterPn c b false) (glThetaOne c b g) :=
  congrArg (carryAcross (letterPn c b false)) (numPartsOne_eq c b g)

theorem glSwap (g h : CutNum c b) :
    glCutThree c b * (glCarried c b g * glTheta c b h) = glCutThree c b * (glTheta c b h * glCarried c b g) :=
  carry_numPartsOn_comm c b false [(b, false)] g h

theorem glDupAdjCut : (dupMat c b Unit)ᴴ * glCutThree c b = glCutTwo c b * (dupMat c b Unit)ᴴ :=
  dupMat_adj_cut c b

theorem glDupCut : glCutThree c b * dupMat c b Unit = dupMat c b Unit * glCutTwo c b :=
  dupMat_cut c b

theorem glFusion (h : CutNum c b) :
    (dupMat c b Unit)ᴴ * (glTheta c b h * carryAcross (letterPn c b false) (glThetaOne c b (0 - h))) *
        dupMat c b Unit * glCutTwo c b =
      ((fineCount d b : ℂ))⁻¹ • (glThetaOne c b 0 * glCutTwo c b) := by
  have hf := fusion_carried (Tl := Unit) c b h (0 - h)
  rw [show h + (0 - h) = 0 by abel] at hf
  exact hf

theorem glThetaOne_cut (g : CutNum c b) : glThetaOne c b g * glCutTwo c b = glCutTwo c b * glThetaOne c b g := by
  rw [liftTail_mul, liftTail_mul, (cutParts_letter c b).comm g]

/-- One term of the numbered part of two letters, compressed by the coproduct. -/
theorem dup_term (h : CutNum c b) :
    glCutTwo c b * ((dupMat c b Unit)ᴴ * (glCarried c b (0 - h) * glTheta c b h) * dupMat c b Unit) *
        glCutTwo c b =
      ((fineCount d b : ℂ))⁻¹ • ((c.V * c.Vᴴ) ⊗ₖ sideOneProj d b) := by
  calc glCutTwo c b * ((dupMat c b Unit)ᴴ * (glCarried c b (0 - h) * glTheta c b h) * dupMat c b Unit) *
        glCutTwo c b
      = (dupMat c b Unit)ᴴ * (glCutThree c b * (glCarried c b (0 - h) * glTheta c b h)) * dupMat c b Unit *
          glCutTwo c b := by
        rw [← Matrix.mul_assoc (glCutTwo c b), ← Matrix.mul_assoc (glCutTwo c b), ← glDupAdjCut]
        simp only [Matrix.mul_assoc]
    _ = (dupMat c b Unit)ᴴ * (glCutThree c b * (glTheta c b h * glCarried c b (0 - h))) * dupMat c b Unit *
          glCutTwo c b := by
        rw [glSwap]
    _ = glCutTwo c b * ((dupMat c b Unit)ᴴ * (glTheta c b h * carryAcross (letterPn c b false)
          (glThetaOne c b (0 - h))) * dupMat c b Unit * glCutTwo c b) := by
        rw [glCarried_eq, ← Matrix.mul_assoc (dupMat c b Unit)ᴴ, glDupAdjCut]
        simp only [Matrix.mul_assoc]
    _ = glCutTwo c b * (((fineCount d b : ℂ))⁻¹ • (glThetaOne c b 0 * glCutTwo c b)) := by
        rw [glFusion]
    _ = ((fineCount d b : ℂ))⁻¹ • ((c.V * c.Vᴴ) ⊗ₖ sideOneProj d b) := by
        rw [Matrix.mul_smul, ← cut_oneSide, glThetaOne_cut, ← Matrix.mul_assoc, glCutTwo_idem]

end Cut

variable (d) in
/-- **The coproduct carries the part of grade zero of one letter onto that of two letters isometrically**:
`μ P₂ μ^* = P₁` for the letters of a side. -/
theorem dup_gram_side (b : Bool) :
    (dupWire (fineWire d b) Unit)ᴴ * sideTwoProj d b *
      dupWire (fineWire d b) Unit = sideOneProj d b := by
  obtain ⟨c⟩ := FineCut.nonempty d
  refine kron_cutP_cancel d c ?_
  have h1 : (c.V * c.Vᴴ) ⊗ₖ ((dupWire (fineWire d b) Unit)ᴴ * sideTwoProj d b *
      dupWire (fineWire d b) Unit) = (dupMat c b Unit)ᴴ * ((c.V * c.Vᴴ) ⊗ₖ
        sideTwoProj d b) *
        dupMat c b Unit := by
    rw [dupMat_eq, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [h1, ← cut_twoSide]
  set N := ∑ h : CutNum c b, glCarried c b (0 - h) * glTheta c b h with hN
  have e1 : glCutThree c b * N = glCutThree c b * (N * glCutThree c b) := by
    rw [← glCutThree_sum_comm, ← Matrix.mul_assoc, glCutThree_idem]
  have e2 : (dupMat c b Unit)ᴴ * (glCutThree c b * (N * glCutThree c b)) * dupMat c b Unit =
      glCutTwo c b * ((dupMat c b Unit)ᴴ * N * dupMat c b Unit) * glCutTwo c b := by
    calc (dupMat c b Unit)ᴴ * (glCutThree c b * (N * glCutThree c b)) * dupMat c b Unit
        = ((dupMat c b Unit)ᴴ * glCutThree c b) * N * (glCutThree c b * dupMat c b Unit) := by
          simp only [Matrix.mul_assoc]
      _ = (glCutTwo c b * (dupMat c b Unit)ᴴ) * N * (dupMat c b Unit * glCutTwo c b) := by
          rw [glDupAdjCut, glDupCut]
      _ = glCutTwo c b * ((dupMat c b Unit)ᴴ * N * dupMat c b Unit) * glCutTwo c b := by
          simp only [Matrix.mul_assoc]
  have e3 : glCutTwo c b * ((dupMat c b Unit)ᴴ * N * dupMat c b Unit) * glCutTwo c b =
      ∑ h : CutNum c b, glCutTwo c b * ((dupMat c b Unit)ᴴ * (glCarried c b (0 - h) * glTheta c b h) *
        dupMat c b Unit) * glCutTwo c b := by
    rw [hN, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  rw [e1, e2, e3]
  simp only [dup_term]
  rw [Finset.sum_const, Finset.card_univ, card_cutNum, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    mul_inv_cancel₀ (by exact_mod_cast (d.root b).pos.ne'), one_smul]


/-! ### The cup and the labels in the part of grade zero of two letters -/

variable (d) in
/-- **The cup** `μ^* 𝟙 = Σ_z e_z ⊗ e_z` on the string of two letters of a side. -/
def letterCupCol (b : Bool) : Matrix (fineWire d b × (fineWire d b × Unit)) Unit ℂ :=
  dupWire (fineWire d b) Unit * letterUnitCol (fineWire d b)

variable (d) in
/-- **The vector `vec P_x`** of the minimal projection `P_x` of `𝒜` on the string of two letters. -/
def gradeLabelCol (b : Bool) (x : Fin (fineCount d b)) : Matrix (fineWire d b × (fineWire d b × Unit)) Unit ℂ :=
  Matrix.of fun p _ => fineLabel d b x p.1 p.2.1

theorem letterCupCol_apply (b : Bool) (p : fineWire d b × (fineWire d b × Unit)) (u : Unit) :
    letterCupCol d b p u = if p.1 = p.2.1 then 1 else 0 := by
  obtain ⟨x, y, w⟩ := p
  simp only [letterCupCol, dupWire, letterUnitCol, Matrix.mul_apply, Matrix.of_apply, mul_one, Fintype.sum_prod_type,
    Fintype.univ_unit, Finset.sum_singleton]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [if_neg hxy]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [if_neg]
    rintro ⟨h1, h2, -⟩
    exact hxy (h1.trans h2.symm)

theorem gl_dupWire_iso (D : Type) [Fintype D] [DecidableEq D] :
    (dupWire D Unit)ᴴ * dupWire D Unit = 1 := by
  ext ⟨x, u⟩ ⟨y, u'⟩
  simp only [dupWire, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Prod.mk.injEq]
  simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul]
  simp only [ite_and]
  by_cases h : x = y
  · subst h; simp
  · simp [h, Ne.symm h]

theorem sideTwoProj_herm (b : Bool) : (sideTwoProj d b)ᴴ = sideTwoProj d b := by
  have e := gradeZeroProj_herm (d := d) [(b, false), (b, false)]
  rwa [gradeZeroProj_eq_side (d := d) b _ (by simp)] at e

theorem sideTwoProj_idem (b : Bool) : sideTwoProj d b * sideTwoProj d b = sideTwoProj d b := by
  have e := gradeZeroProj_idem (d := d) [(b, false), (b, false)]
  rwa [gradeZeroProj_eq_side (d := d) b _ (by simp)] at e

theorem sideOneProj_ones (b : Bool) : sideOneProj d b * letterUnitCol (fineWire d b) = letterUnitCol (fineWire d b) := by
  ext p u
  have e := congrFun (sideZeroProj_ones (d := d) b [(b, false)]) p
  simp only [Matrix.mulVec, dotProduct, mul_one] at e
  simp only [Matrix.mul_apply, letterUnitCol, Matrix.of_apply, mul_one]
  exact e

/-- **The part of grade zero of two letters fixes the cup**: `P₂ μ^* 𝟙 = μ^* 𝟙`, the Gram of `(1 - P₂) μ^* 𝟙`
vanishing by `μ P₂ μ^* = P₁` and `P₁ 𝟙 = 𝟙`. -/
theorem twoSide_fixes_cup (b : Bool) : sideTwoProj d b * letterCupCol d b = letterCupCol d b := by
  set u := letterCupCol d b with hu
  set w := (1 - sideTwoProj d b) * u with hw
  have hP : (1 - sideTwoProj d b)ᴴ * (1 - sideTwoProj d b) = 1 - sideTwoProj d b := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, sideTwoProj_herm, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, sideTwoProj_idem]
    abel
  have hg : wᴴ * w = 0 := by
    have e1 : wᴴ * w = uᴴ * u - uᴴ * sideTwoProj d b * u := by
      rw [hw, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - sideTwoProj d b)ᴴ, hP,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc]
    have e2 : uᴴ * sideTwoProj d b * u = uᴴ * u := by
      rw [hu, letterCupCol, Matrix.conjTranspose_mul]
      calc (letterUnitCol (fineWire d b))ᴴ * (dupWire (fineWire d b) Unit)ᴴ * sideTwoProj d b *
            (dupWire (fineWire d b) Unit * letterUnitCol (fineWire d b))
          = (letterUnitCol (fineWire d b))ᴴ * ((dupWire (fineWire d b) Unit)ᴴ * sideTwoProj d b *
            dupWire (fineWire d b) Unit) * letterUnitCol (fineWire d b) := by simp only [Matrix.mul_assoc]
        _ = (letterUnitCol (fineWire d b))ᴴ * ((dupWire (fineWire d b) Unit)ᴴ * dupWire (fineWire d b) Unit) *
            letterUnitCol (fineWire d b) := by
            rw [dup_gram_side, gl_dupWire_iso, Matrix.mul_one, Matrix.mul_assoc, sideOneProj_ones]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [e1, e2, sub_self]
  have hw0 : w = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp hg
  rw [hw, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hw0
  exact hw0.symm

section Cut

variable (c : FineCut d) (b : Bool)

/-- **On the component the part of grade zero of two letters commutes with the numbered parts of the first
letter.** -/
theorem twoSide_comm_theta (h : CutNum c b) :
    ((c.V * c.Vᴴ) ⊗ₖ sideTwoProj d b) * glTheta c b h = glTheta c b h * ((c.V * c.Vᴴ) ⊗ₖ sideTwoProj d b) := by
  rw [← cut_twoSide]
  have L : glCutThree c b * (∑ g : CutNum c b, glCarried c b (0 - g) * glTheta c b g) * glTheta c b h =
      glCarried c b (0 - h) * (glCutThree c b * glTheta c b h) := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    have t : ∀ g : CutNum c b, glCutThree c b * (glCarried c b (0 - g) * glTheta c b g) * glTheta c b h =
        glCarried c b (0 - g) * (if g = h then glCutThree c b * glTheta c b g else 0) := fun g => by
      rw [← glCutThree_theta_theta, ← Matrix.mul_assoc, glCutThree_glCarried]
      simp only [Matrix.mul_assoc]
    simp only [t]
    rw [Finset.sum_eq_single h (fun g _ hg => by rw [if_neg hg, Matrix.mul_zero]) (fun hh => absurd
      (Finset.mem_univ h) hh), if_pos rfl]
  have R : glTheta c b h * (glCutThree c b * ∑ g : CutNum c b, glCarried c b (0 - g) * glTheta c b g) =
      glCarried c b (0 - h) * (glCutThree c b * glTheta c b h) := by
    rw [Matrix.mul_sum, Matrix.mul_sum]
    have t : ∀ g : CutNum c b, glTheta c b h * (glCutThree c b * (glCarried c b (0 - g) * glTheta c b g)) =
        glCarried c b (0 - g) * (if h = g then glCutThree c b * glTheta c b h else 0) := fun g => by
      calc glTheta c b h * (glCutThree c b * (glCarried c b (0 - g) * glTheta c b g))
          = glCutThree c b * (glTheta c b h * glCarried c b (0 - g)) * glTheta c b g := by
            rw [← Matrix.mul_assoc, ← glCutThree_glTheta]
            simp only [Matrix.mul_assoc]
        _ = glCutThree c b * (glCarried c b (0 - g) * glTheta c b h) * glTheta c b g := by rw [← glSwap]
        _ = glCarried c b (0 - g) * (glCutThree c b * (glTheta c b h * glTheta c b g)) := by
            rw [← Matrix.mul_assoc (glCutThree c b), glCutThree_glCarried]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [glCutThree_theta_theta]
    simp only [t]
    rw [Finset.sum_eq_single h (fun g _ hg => by rw [if_neg (Ne.symm hg), Matrix.mul_zero]) (fun hh => absurd
      (Finset.mem_univ h) hh), if_pos rfl]
  rw [L, R]

theorem gl_cutP_ne_zero : c.V * c.Vᴴ ≠ 0 := by
  intro h0
  have e : c.Vᴴ * (c.V * c.Vᴴ) * c.V = 1 := by
    rw [← Matrix.mul_assoc, c.hV.iso, Matrix.one_mul, c.hV.iso]
  rw [h0, Matrix.mul_zero, Matrix.zero_mul] at e
  have e1 := congrFun (congrFun e ⟨0, cut_r_pos c⟩) ⟨0, cut_r_pos c⟩
  simp at e1

theorem glTheta_eq (h : CutNum c b) :
    glTheta c b h = ∑ x : Fin (fineCount d b), (cutΓ c b h x ⊗ₖ (fineLabel d b x ⊗ₖ
      (1 : Matrix (fineWire d b × Unit) (fineWire d b × Unit) ℂ)) : Matrix (Fin c.k × (fineWire d b × (fineWire d b × Unit)))
        (Fin c.k × (fineWire d b × (fineWire d b × Unit))) ℂ) := by
  have hR : ∀ x, letterRead d (b, false) b x = fineLabel d b x := fun x => by
    have e := letterRead_self d (b, false) x
    simpa using e
  unfold glTheta
  rw [letterTheta_eq]
  simp only [hR]
  rw [liftTail_sum']
  simp only [liftTail_kron]

/-- The numbered parts of the first letter on the cup: `Θ_h (E ⊗ μ^* 𝟙) = Σ_x Γ(h, x) E ⊗ vec P_x`. -/
theorem gl_theta_cup (h : CutNum c b) :
    glTheta c b h * ((c.V * c.Vᴴ) ⊗ₖ letterCupCol d b) =
      ∑ x : Fin (fineCount d b), (cutΓ c b h x * (c.V * c.Vᴴ)) ⊗ₖ gradeLabelCol d b x := by
  rw [glTheta_eq, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Matrix.mul_kronecker_mul]
  congr 1
  ext ⟨u, v, w⟩ t
  simp only [letterCupCol, gradeLabelCol, dupWire, letterUnitCol, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, mul_one, Fintype.univ_unit, Finset.sum_singleton]
  simp only [ite_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_eq]
  simp

theorem gl_sum_kron_left {ι K Y Z : Type} [Fintype K] [Fintype Y] [Fintype Z] (s : Finset ι)
    (A : ι → Matrix K K ℂ) (B : Matrix Y Z ℂ) : ∑ i ∈ s, A i ⊗ₖ B = (∑ i ∈ s, A i) ⊗ₖ B := by
  ext p r
  simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]

theorem gl_kron_cancel_left {K Y Z : Type} {E : Matrix K K ℂ} (hE : E ≠ 0) {A B : Matrix Y Z ℂ}
    (h : E ⊗ₖ A = E ⊗ₖ B) : A = B := by
  obtain ⟨i, j, hij⟩ : ∃ i j, E i j ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hE (Matrix.ext hc)
  ext p r
  have e := congrFun (congrFun h (i, p)) (j, r)
  simp only [kroneckerMap_apply] at e
  exact mul_left_cancel₀ hij e

end Cut

/-- **The vectors of the minimal projections of `𝒜` lie in the part of grade zero of two letters**:
`P₂ vec P_y = vec P_y`. -/
theorem twoSide_fixes_label (b : Bool) (y : Fin (fineCount d b)) :
    sideTwoProj d b * gradeLabelCol d b y = gradeLabelCol d b y := by
  obtain ⟨c⟩ := FineCut.nonempty d
  have hF1 : ((c.V * c.Vᴴ) ⊗ₖ sideTwoProj d b) * ((c.V * c.Vᴴ) ⊗ₖ letterCupCol d b) = (c.V * c.Vᴴ) ⊗ₖ letterCupCol d b := by
    rw [← Matrix.mul_kronecker_mul, cutP_idem c, twoSide_fixes_cup]
  have hh : ∀ h : CutNum c b, ((c.V * c.Vᴴ) ⊗ₖ sideTwoProj d b) *
      ∑ x : Fin (fineCount d b), (cutΓ c b h x * (c.V * c.Vᴴ)) ⊗ₖ gradeLabelCol d b x =
      ∑ x : Fin (fineCount d b), (cutΓ c b h x * (c.V * c.Vᴴ)) ⊗ₖ gradeLabelCol d b x := fun h => by
    rw [← gl_theta_cup, ← Matrix.mul_assoc, twoSide_comm_theta, Matrix.mul_assoc, hF1]
  have hy : ∀ h : CutNum c b,
      ((c.V * c.Vᴴ) ⊗ₖ sideTwoProj d b) * ((cutΓ c b h y * (c.V * c.Vᴴ)) ⊗ₖ gradeLabelCol d b y) =
      (cutΓ c b h y * (c.V * c.Vᴴ)) ⊗ₖ gradeLabelCol d b y := fun h => by
    have key : (cutΓ c b h y ⊗ₖ (1 : Matrix (fineWire d b × (fineWire d b × Unit))
        (fineWire d b × (fineWire d b × Unit)) ℂ)) *
        ∑ x : Fin (fineCount d b), (cutΓ c b h x * (c.V * c.Vᴴ)) ⊗ₖ gradeLabelCol d b x =
        (cutΓ c b h y * (c.V * c.Vᴴ)) ⊗ₖ gradeLabelCol d b y := by
      have t : ∀ x : Fin (fineCount d b), (cutΓ c b h y ⊗ₖ (1 : Matrix (fineWire d b × (fineWire d b × Unit))
          (fineWire d b × (fineWire d b × Unit)) ℂ)) * ((cutΓ c b h x * (c.V * c.Vᴴ)) ⊗ₖ gradeLabelCol d b x) =
          if x = y then (cutΓ c b h y * (c.V * c.Vᴴ)) ⊗ₖ gradeLabelCol d b y else 0 := fun x => by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_assoc, cutΓ_mul]
        by_cases hxy : x = y
        · subst hxy; simp
        · rw [if_neg (Ne.symm hxy), if_neg hxy]; simp
      rw [Matrix.mul_sum]
      simp only [t]
      rw [Finset.sum_ite_eq']
      simp
    have comm : (cutΓ c b h y ⊗ₖ (1 : Matrix (fineWire d b × (fineWire d b × Unit))
        (fineWire d b × (fineWire d b × Unit)) ℂ)) * ((c.V * c.Vᴴ) ⊗ₖ sideTwoProj d b) =
        ((c.V * c.Vᴴ) ⊗ₖ sideTwoProj d b) * (cutΓ c b h y ⊗ₖ (1 : Matrix (fineWire d b × (fineWire d b × Unit))
          (fineWire d b × (fineWire d b × Unit)) ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, cutΓ_comm]
    rw [← key, ← Matrix.mul_assoc, ← comm, Matrix.mul_assoc, hh]
  have hsum : ∑ h : CutNum c b, (cutΓ c b h y * (c.V * c.Vᴴ)) ⊗ₖ gradeLabelCol d b y =
      (c.V * c.Vᴴ) ⊗ₖ gradeLabelCol d b y := by
    rw [gl_sum_kron_left, ← Matrix.sum_mul]
    have e : ∑ h : CutNum c b, cutΓ c b h y = 1 := sum_slotIdem c.R c.full b y
    rw [e, Matrix.one_mul]
  have hfin : ((c.V * c.Vᴴ) ⊗ₖ sideTwoProj d b) * ((c.V * c.Vᴴ) ⊗ₖ gradeLabelCol d b y) =
      (c.V * c.Vᴴ) ⊗ₖ gradeLabelCol d b y := by
    rw [← hsum, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun h _ => hy h
  rw [← Matrix.mul_kronecker_mul, cutP_idem c] at hfin
  exact gl_kron_cancel_left (gl_cutP_ne_zero c) hfin

/-! ### The label wire of `𝒜` on `F F^∨` -/

variable (d) in
/-- The coordinates of the string `F F^∨` as pairs. -/
def labelPairEquiv (b : Bool) : (fineWire d b × (fineWire d b × Unit)) ≃ (fineWire d b × fineWire d b) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodPUnit _)

variable (d) in
/-- **The projection onto the label wire of `𝒜`** on the string `F F^∨ = End(F)`: the realisable projection onto
the algebra `𝒜` (the commutant of the least realisable expectation), read on the string. -/
def gradeLabelProj (b : Bool) :
    Matrix (fineWire d b × (fineWire d b × Unit)) (fineWire d b × (fineWire d b × Unit)) ℂ :=
  (d.D b).commutantChannel.submatrix (labelPairEquiv d b) (labelPairEquiv d b)

variable (d) in
/-- The part of grade zero of `F F^∨`, in the coordinates of three factors. -/
abbrev dualTwo (b : Bool) : Matrix (fineWire d b × (fineWire d b × Unit)) (fineWire d b × (fineWire d b × Unit)) ℂ :=
  gradeZeroProj d [(b, false), (b, true)]

theorem gradeLabelProj_herm (b : Bool) : (gradeLabelProj d b)ᴴ = gradeLabelProj d b := by
  unfold gradeLabelProj
  rw [Matrix.conjTranspose_submatrix, (d.D b).commutantChannel_hermitian.eq]

theorem gradeLabelProj_idem (b : Bool) : gradeLabelProj d b * gradeLabelProj d b = gradeLabelProj d b := by
  unfold gradeLabelProj
  rw [Matrix.submatrix_mul_equiv, (d.D b).commutantChannel_idempotent.eq]

/-- The projection onto the label wire of `𝒜` from the vectors of the minimal projections:
`Σ_x r⁻¹ vec P_x (vec P_x)^*`. -/
theorem gradeLabelProj_eq (b : Bool) :
    gradeLabelProj d b =
      ∑ x : Fin (fineCount d b), (((fineRank d b : ℕ) : ℂ))⁻¹ • (gradeLabelCol d b x * (gradeLabelCol d b x)ᴴ) := by
  ext p r
  unfold gradeLabelProj
  rw [Matrix.submatrix_apply, d.commutantChannel_eq_atoms b, Matrix.sum_apply]
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
    gradeLabelCol, Fintype.univ_unit, Finset.sum_singleton, labelPairEquiv, Equiv.prodCongr_apply, Equiv.coe_refl,
    Prod.map, id, Equiv.prodPUnit_apply, fineLabel]

/-- **A dual letter has the part of grade zero of the letter**: on `F F^∨` it is that of `F F`. -/
theorem gradeZero_dual_eq (b : Bool) : dualTwo d b = sideTwoProj d b := by
  have e := gradeZeroProj_unflag (d := d) [(b, false), (b, true)]
  have e2 := gradeZeroProj_eq_side (d := d) b [(b, false), (b, false)] (by simp)
  ext p r
  have e3 := congrFun (congrFun e p) r
  have e4 := congrFun (congrFun e2 p) r
  exact (by exact e3.symm : dualTwo d b p r = gradeZeroProj d (unflag [(b, false), (b, true)]) p r).trans
    (by exact e4)

/-- **The label wire of `𝒜` lies in the part of grade zero of `F F^∨`**: `P_{F F^∨} E_𝒜 = E_𝒜`. -/
theorem gradeZero_mul_gradeLabelProj (b : Bool) : dualTwo d b * gradeLabelProj d b = gradeLabelProj d b := by
  rw [gradeZero_dual_eq, gradeLabelProj_eq, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, twoSide_fixes_label]

theorem gradeLabelCol_cup (b : Bool) (x : Fin (fineCount d b)) :
    (gradeLabelCol d b x)ᴴ * letterCupCol d b = (((fineRank d b : ℕ) : ℂ)) • (1 : Matrix Unit Unit ℂ) := by
  have htr := d.codeAtom_trace_eq b x
  have hh := (d.D b).codeAtom_hermitian x
  have hd : ∀ y, star ((d.D b).codeAtom x y y) = (d.D b).codeAtom x y y := fun y => by
    have := congrFun (congrFun hh.eq y) y
    simpa [Matrix.conjTranspose_apply] using this
  ext u v
  simp only [gradeLabelCol, letterCupCol, dupWire, letterUnitCol, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Fintype.sum_prod_type, Fintype.univ_unit, Finset.sum_singleton, mul_one, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, fineLabel]
  simp only [ite_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  simp only [hd]
  rw [← htr]
  simp [Matrix.trace]

theorem sum_gradeLabelCol (b : Bool) : ∑ x : Fin (fineCount d b), gradeLabelCol d b x = letterCupCol d b := by
  have hs := (d.D b).codeAtom_sum
  ext ⟨u, v, w⟩ t
  have e := congrFun (congrFun hs u) v
  simp only [Matrix.sum_apply, Matrix.one_apply] at e
  simp only [gradeLabelCol, Matrix.sum_apply, Matrix.of_apply, fineLabel]
  rw [e]
  simp only [letterCupCol, dupWire, letterUnitCol, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Fintype.univ_unit, Finset.sum_singleton, mul_one]
  by_cases huv : u = v
  · subst huv; simp
  · rw [if_neg huv]
    symm
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [if_neg]
    rintro ⟨h1, h2, -⟩
    exact huv (h1.trans h2.symm)

/-- **The projection onto the label wire of `𝒜` fixes the cup** `Σ_z e_z ⊗ e_z` of `F F^∨`. -/
theorem gradeLabelProj_cup (b : Bool) : gradeLabelProj d b * letterCupCol d b = letterCupCol d b := by
  rw [gradeLabelProj_eq, Matrix.sum_mul]
  have hr : (((fineRank d b : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast ((d.D b).size_pos (d.root b)).ne'
  calc ∑ x : Fin (fineCount d b), (((fineRank d b : ℕ) : ℂ))⁻¹ • (gradeLabelCol d b x * (gradeLabelCol d b x)ᴴ) * letterCupCol d b
      = ∑ x : Fin (fineCount d b), gradeLabelCol d b x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_assoc, gradeLabelCol_cup, Matrix.mul_smul, Matrix.mul_one, smul_smul,
          inv_mul_cancel₀ hr, one_smul]
    _ = letterCupCol d b := sum_gradeLabelCol b

variable (d) in
/-- **The basis of the label wire of `𝒜`** on `F F^∨`: the columns `e_γ = r^{-1/2} vec P_γ` (the atom chart of the
code of the side, read on the string). -/
def gradeLabelIso (b : Bool) : Matrix (fineWire d b × (fineWire d b × Unit)) (Fin (fineCount d b)) ℂ :=
  (d.B b).submatrix (labelPairEquiv d b) id

theorem gradeLabelIso_iso (b : Bool) : (gradeLabelIso d b)ᴴ * gradeLabelIso d b = 1 := by
  unfold gradeLabelIso
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, d.B_isometry b, Matrix.submatrix_id_id]

theorem gradeLabelIso_proj (b : Bool) : gradeLabelIso d b * (gradeLabelIso d b)ᴴ = gradeLabelProj d b := by
  unfold gradeLabelIso gradeLabelProj
  rw [Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, d.B_projection b]

end SymPlGH.Paper.Section15Steps
