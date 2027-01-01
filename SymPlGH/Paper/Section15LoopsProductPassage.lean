module

public import SymPlGH.Paper.Section15LoopsDoubledProduct
public import SymPlGH.Paper.Section15StepsSymmetryWays
public import SymPlGH.Paper.Section15StepsSymmetryCInstancePassages
public import SymPlGH.Paper.Section15GradeZeroRealisableActual

@[expose] public section

/-!
# Section 15.12, Step 4 (ii) of Lemma 15.67: the passage law for the product of the doubled wire

For strings `L`, `L₁`, `L₂` of fine classes, the passage of `L` through the juxtaposition `L₁ L₂` is the successive
passage through `L₁`, then through `L₂` (`stringCross_append_carrier`).

The product `m` of the doubled wire `𝖢` (the string `[(b, false), (!b, false)]`), read on the string `𝖢 𝖢`, is a
realisable map between two wires that the fine classes pass, and it carries the transparent vector `𝟙 ⊗ 𝟙` to `𝟙`. By
the map rule (Lemma 15.44(i)), for the part of grade zero `𝔅` of every string,

  `c_{𝔅,𝖢} (1 ⊗ m) = (m ⊗ 1) c_{𝔅,𝖢𝖢}`

on `𝔅 ⊗ 𝖢 ⊗ 𝖢` (`loopMul_passage_append`), and with the decomposition of `c_{𝔅,𝖢𝖢}` into the two successive passages
through `𝖢` (`loopMul_passage`).

* `stringCross_append_carrier`: the passage through `L₁ L₂` as the successive passage.
* `loopMul_ones_append`: `m (𝟙 ⊗ 𝟙) = 𝟙`, on the string `𝖢 𝖢`.
* `loopMul_passage_append`, `loopMul_passage_append_gradeZero`: the passage law, through the string `𝖢 𝖢`.
* `loopMul_passage`, `loopMul_passage_gradeZero`: the passage law, through `𝖢` twice.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-! ### The passage through a juxtaposition -/

/-- **The passage of a string through a juxtaposition is the successive passage**: `c_{L, L₁ L₂}` is `L` passing `L₁`,
then `L₂`, read through the coordinates of the juxtaposition. -/
theorem stringCross_append_carrier (L L₁ L₂ : List FineLetter) :
    stringCross d L (L₁ ++ L₂) =
      (successiveCarrierPassage (stringCross d L L₁) (stringCross d L L₂)).submatrix
        (Prod.map (stringAppendEquiv d L₁ L₂) id) (Prod.map id (stringAppendEquiv d L₁ L₂)) := by
  ext ⟨y', y⟩ ⟨x, x'⟩
  rw [stringCross_append_right d L L₁ L₂ y' y x x', Matrix.submatrix_apply]
  simp only [Prod.map_apply, id]
  exact (successiveCarrierPassage_apply _ _ _ _ _ _ _ _).symm

/-! ### The product of the doubled wire on the string `𝖢 𝖢` -/

/-- `m (𝟙 ⊗ 𝟙) = 𝟙`, for the product read on the string `𝖢 𝖢`. -/
theorem loopMul_ones_append (b : Bool) :
    (loopMul d b).submatrix _root_.id (stringAppendEquiv d (loopWord b) (loopWord b)) *ᵥ (fun _ => (1 : ℂ)) =
      fun _ => 1 := by
  funext z
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, _root_.id, mul_one]
  rw [Equiv.sum_comp (stringAppendEquiv d (loopWord b) (loopWord b)) (fun p => loopMul d b z p),
    Fintype.sum_prod_type, Finset.sum_comm]
  simp only [loopMul_left_unit, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem transparent_smul' {Xw Dw : Type} [Fintype Xw] [DecidableEq Xw] [Fintype Dw] [DecidableEq Dw]
    {cX : Matrix (Xw × Dw) (Dw × Xw) ℂ} {v : Xw → ℂ} (h : Transparent cX v) (κ : ℂ) : Transparent cX (κ • v) := by
  intro a a'
  rw [Matrix.mulVec_smul, h a a']
  split_ifs <;> simp

/-- **The passage law for the product of `𝖢`** (Step 4 (ii)), through the string `𝖢 𝖢`: for the part of grade zero
`𝔅` of every string `L`, `c_{𝔅,𝖢} (1 ⊗ m) = (m ⊗ 1) c_{𝔅,𝖢𝖢}` on `𝔅 ⊗ 𝖢 𝖢`. -/
theorem loopMul_passage_append (b : Bool) (L : List FineLetter) (Pz : GradeZeroString d L) :
    stringCross d L (loopWord b) *
        ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ
          (loopMul d b).submatrix _root_.id (stringAppendEquiv d (loopWord b) (loopWord b))) *
        (Pz.P ⊗ₖ
          (1 : Matrix (stringWire d (loopWord b ++ loopWord b)) (stringWire d (loopWord b ++ loopWord b)) ℂ)) =
      ((loopMul d b).submatrix _root_.id (stringAppendEquiv d (loopWord b) (loopWord b)) ⊗ₖ
          (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) *
        stringCross d L (loopWord b ++ loopWord b) *
        (Pz.P ⊗ₖ
          (1 : Matrix (stringWire d (loopWord b ++ loopWord b)) (stringWire d (loopWord b ++ loopWord b)) ℂ)) := by
  obtain ⟨κ, hκ, hmem⟩ := bankMap_ofPair d (bankMap_loopMul d b)
  have hones : (κ • (loopMul d b).submatrix _root_.id (stringAppendEquiv d (loopWord b) (loopWord b))) *ᵥ
      (fun _ => (1 : ℂ)) = κ • fun _ => (1 : ℂ) := by
    rw [Matrix.smul_mulVec, loopMul_ones_append]
  have h := passage_twoWays (stringWireA d (loopWord b ++ loopWord b)) (stringWireA d (loopWord b))
    (κ • (loopMul d b).submatrix _root_.id (stringAppendEquiv d (loopWord b) (loopWord b))) hmem
    (stringWireA_bothSides d _) (stringWireA_bothSides d _) (fun _ => 1)
    (stringWireA_ones d _) (fun b' => by rw [hones]; exact transparent_smul' (stringWireA_ones d _ b') κ)
    (by
      rw [hones]
      intro h0
      have e := congrFun h0 (stringWire_nonempty d (loopWord b)).some
      simp only [Pi.smul_apply, smul_eq_mul, mul_one, Pi.zero_apply] at e
      exact hκ e)
    L Pz
  simp only [Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul] at h
  exact smul_right_injective _ hκ h

/-- **The passage law for the product of `𝖢`** through the string `𝖢 𝖢`, at the part of grade zero `P_X` of `L`. -/
theorem loopMul_passage_append_gradeZero (b : Bool) (L : List FineLetter) :
    stringCross d L (loopWord b) *
        ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ
          (loopMul d b).submatrix _root_.id (stringAppendEquiv d (loopWord b) (loopWord b))) *
        (gradeZeroProj d L ⊗ₖ
          (1 : Matrix (stringWire d (loopWord b ++ loopWord b)) (stringWire d (loopWord b ++ loopWord b)) ℂ)) =
      ((loopMul d b).submatrix _root_.id (stringAppendEquiv d (loopWord b) (loopWord b)) ⊗ₖ
          (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) *
        stringCross d L (loopWord b ++ loopWord b) *
        (gradeZeroProj d L ⊗ₖ
          (1 : Matrix (stringWire d (loopWord b ++ loopWord b)) (stringWire d (loopWord b ++ loopWord b)) ℂ)) :=
  loopMul_passage_append d b L (GradeZeroString.ofActual d L (gradeZeroProj_actual d L))

/-- **The passage law for the product of `𝖢`** (Step 4 (ii)): for the part of grade zero `𝔅` of every string `L`,
`c_{𝔅,𝖢} (1 ⊗ m) = (m ⊗ 1) c_{𝔅,𝖢𝖢}` on `𝔅 ⊗ 𝖢 ⊗ 𝖢`, where `c_{𝔅,𝖢𝖢}` is the passage through the first `𝖢`, then
through the second. -/
theorem loopMul_passage (b : Bool) (L : List FineLetter) (Pz : GradeZeroString d L) :
    stringCross d L (loopWord b) * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ loopMul d b) *
        (Pz.P ⊗ₖ (1 : Matrix (stringWire d (loopWord b) × stringWire d (loopWord b))
          (stringWire d (loopWord b) × stringWire d (loopWord b)) ℂ)) =
      (loopMul d b ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) *
        successiveCarrierPassage (stringCross d L (loopWord b)) (stringCross d L (loopWord b)) *
        (Pz.P ⊗ₖ (1 : Matrix (stringWire d (loopWord b) × stringWire d (loopWord b))
          (stringWire d (loopWord b) × stringWire d (loopWord b)) ℂ)) := by
  set e := stringAppendEquiv d (loopWord b) (loopWord b)
  set σ : stringWire d (loopWord b ++ loopWord b) × stringWire d L ≃
      (stringWire d (loopWord b) × stringWire d (loopWord b)) × stringWire d L := Equiv.prodCongr e (Equiv.refl _)
  set τ : stringWire d L × stringWire d (loopWord b ++ loopWord b) ≃
      stringWire d L × (stringWire d (loopWord b) × stringWire d (loopWord b)) := Equiv.prodCongr (Equiv.refl _) e
  have h := loopMul_passage_append d b L Pz
  have h1 : ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ (loopMul d b).submatrix _root_.id e) =
      ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ loopMul d b).submatrix _root_.id τ := by
    ext ⟨l, z⟩ ⟨l', w⟩; rfl
  have h2 : ((loopMul d b).submatrix _root_.id e ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) =
      (loopMul d b ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)).submatrix _root_.id σ := by
    ext ⟨z, l⟩ ⟨w, l'⟩; rfl
  have h3 : (Pz.P ⊗ₖ
      (1 : Matrix (stringWire d (loopWord b ++ loopWord b)) (stringWire d (loopWord b ++ loopWord b)) ℂ)) =
      (Pz.P ⊗ₖ (1 : Matrix (stringWire d (loopWord b) × stringWire d (loopWord b))
          (stringWire d (loopWord b) × stringWire d (loopWord b)) ℂ)).submatrix τ τ := by
    ext ⟨l, w⟩ ⟨l', w'⟩
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, τ, Equiv.prodCongr_apply,
      Prod.map_apply, Equiv.refl_apply, e.apply_eq_iff_eq]
  have h4 : stringCross d L (loopWord b ++ loopWord b) =
      (successiveCarrierPassage (stringCross d L (loopWord b)) (stringCross d L (loopWord b))).submatrix σ τ :=
    stringCross_append_carrier d L (loopWord b) (loopWord b)
  have hm : ∀ {m n o : Type} [Fintype n] [Fintype o] (M : Matrix m n ℂ) (N : Matrix n o ℂ)
      (ρ : stringWire d L × stringWire d (loopWord b ++ loopWord b) ≃ o),
      M * N.submatrix _root_.id ρ = (M * N).submatrix _root_.id ρ := by
    intro m n o _ _ M N ρ
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, _root_.id]
  rw [h1, h2, h3, h4, hm, Matrix.submatrix_mul_equiv _ _ _ τ _, Matrix.submatrix_mul_equiv _ _ _ σ _,
    Matrix.submatrix_mul_equiv _ _ _ τ _] at h
  have h5 := congrArg (fun M => M.submatrix _root_.id τ.symm) h
  simpa only [Matrix.submatrix_submatrix, Function.comp_id, Equiv.self_comp_symm, Matrix.submatrix_id_id] using h5

/-- **The passage law for the product of `𝖢`** through `𝖢` twice, at the part of grade zero `P_X` of `L`. -/
theorem loopMul_passage_gradeZero (b : Bool) (L : List FineLetter) :
    stringCross d L (loopWord b) * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ loopMul d b) *
        (gradeZeroProj d L ⊗ₖ (1 : Matrix (stringWire d (loopWord b) × stringWire d (loopWord b))
          (stringWire d (loopWord b) × stringWire d (loopWord b)) ℂ)) =
      (loopMul d b ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) *
        successiveCarrierPassage (stringCross d L (loopWord b)) (stringCross d L (loopWord b)) *
        (gradeZeroProj d L ⊗ₖ (1 : Matrix (stringWire d (loopWord b) × stringWire d (loopWord b))
          (stringWire d (loopWord b) × stringWire d (loopWord b)) ℂ)) :=
  loopMul_passage d b L (GradeZeroString.ofActual d L (gradeZeroProj_actual d L))

end SymPlGH.Paper.Section15Steps
