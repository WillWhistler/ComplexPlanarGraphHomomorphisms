module

public import SymPlGH.Paper.Section15StepsSymmetryCDualStrings
public import SymPlGH.Paper.Section15GradeZeroBentPasses
public import SymPlGH.Paper.Section15GradeZeroDualLetters
public import SymPlGH.Paper.Section15GradeZeroSortedStrings

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.44(iii): the part of grade zero of the dual of a string of one side

For a string `X` of copies of one fine class and their duals, the projection `P_X` onto the part of grade zero is
the shift of the string from the label `0` to the label `0`: `P_X = S^X_{0,0}` (`gradeZeroProj_eq_shift`). With the
numbering adjoined at a component, the numbered parts `Π_γ(X)` add up to the identity on the component
(`cutPk_sum_numParts`), and the string shifts the label `0` by the total grade (`string_shift_cut`); only the part
of total grade zero returns to `0`.

The shift of a letter, `S_{c,e} = s (P_e ⊙ P_cᵀ)`, has the transpose `S_{e,c}` (`labelShift_transpose`). So the
reversed transpose of the shift of a string is the shift of the reversed string with the labels exchanged
(`sideT_stringShift`), and the reversed transpose of the part of grade zero of a string of one side is the part of
grade zero of the reversed string of the dual letters (`sideT_gradeZeroProj`): the part of the dual wire paired with
the grade `γ` has the grade `-γ`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Fine SymPlGH.CopyPartition
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- The dual flags of the reversed string of the dual letters. -/
def revFlags : List Bool → List Bool
  | [] => []
  | du :: δ => revFlags δ ++ [!du]

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)
  (b : Bool)

/-! ### The reversed coordinates of a string of one side -/

/-- The coordinates of a string of one side with a first letter. -/
def consE (du : Bool) (δ : List Bool) : stringWire d (sideString b (du :: δ)) ≃ fineWire d b × stringWire d (sideString b δ) :=
  Equiv.refl _

/-- The coordinates of the empty string. -/
def nilE : stringWire d (sideString b []) ≃ Unit := Equiv.refl _

/-- The coordinates of a juxtaposition of two strings of one side. -/
def sideAppendEquiv : (δ₁ δ₂ : List Bool) →
    stringWire d (sideString b (δ₁ ++ δ₂)) ≃ stringWire d (sideString b δ₁) × stringWire d (sideString b δ₂)
  | [], δ₂ => (Equiv.punitProd _).symm.trans (Equiv.prodCongr (nilE d b).symm (Equiv.refl _))
  | du :: δ₁, δ₂ => ((consE d b du (δ₁ ++ δ₂)).trans ((Equiv.prodCongr (Equiv.refl (fineWire d b))
      (sideAppendEquiv δ₁ δ₂)).trans (Equiv.prodAssoc _ _ _).symm)).trans
      (Equiv.prodCongr (consE d b du δ₁).symm (Equiv.refl _))

/-- The coordinates of a string of one side with a last letter. -/
def snocE (δ : List Bool) (du : Bool) :
    stringWire d (sideString b (δ ++ [du])) ≃ stringWire d (sideString b δ) × fineWire d b :=
  (sideAppendEquiv d b δ [du]).trans (Equiv.prodCongr (Equiv.refl _)
    ((consE d b du []).trans ((Equiv.prodCongr (Equiv.refl _) (nilE d b)).trans (Equiv.prodPUnit _))))

/-- The reversed dual flags of a string with a first letter. -/
def revE (du : Bool) (δ : List Bool) :
    stringWire d (sideString b (revFlags (du :: δ))) ≃ stringWire d (sideString b (revFlags δ ++ [!du])) :=
  Equiv.refl _

/-- The reversed dual flags of the empty string. -/
def revNilE : stringWire d (sideString b (revFlags [])) ≃ stringWire d (sideString b []) := Equiv.refl _

/-- **The reversed coordinates** of a string of one side, onto the reversed string of the dual letters. -/
def sideRev : (δ : List Bool) → stringWire d (sideString b δ) ≃ stringWire d (sideString b (revFlags δ))
  | [] => (revNilE d b).symm
  | du :: δ => ((((consE d b du δ).trans (Equiv.prodComm (fineWire d b) (stringWire d (sideString b δ)))).trans
      (Equiv.prodCongr (sideRev δ) (Equiv.refl _))).trans (snocE d b (revFlags δ) (!du)).symm).trans (revE d b du δ).symm

variable {d b}

/-- **The reversed transpose** of a map of a string of one side. -/
def sideT {δ : List Bool} (A : Matrix (stringWire d (sideString b δ)) (stringWire d (sideString b δ)) ℂ) :
    Matrix (stringWire d (sideString b (revFlags δ))) (stringWire d (sideString b (revFlags δ))) ℂ :=
  Matrix.of fun x y => A ((sideRev d b δ).symm y) ((sideRev d b δ).symm x)

theorem sideT_apply {δ : List Bool} (A : Matrix (stringWire d (sideString b δ)) (stringWire d (sideString b δ)) ℂ)
    (x y : stringWire d (sideString b (revFlags δ))) :
    sideT A x y = A ((sideRev d b δ).symm y) ((sideRev d b δ).symm x) := rfl

theorem sideRev_symm_cons (du : Bool) (δ : List Bool) (x : stringWire d (sideString b (revFlags (du :: δ)))) :
    (sideRev d b (du :: δ)).symm x =
      (consE d b du δ).symm ((snocE d b (revFlags δ) (!du) (revE d b du δ x)).2,
        (sideRev d b δ).symm (snocE d b (revFlags δ) (!du) (revE d b du δ x)).1) := by
  rw [Equiv.symm_apply_eq]
  show x = (revE d b du δ).symm ((snocE d b (revFlags δ) (!du)).symm
    (sideRev d b δ ((sideRev d b δ).symm (snocE d b (revFlags δ) (!du) (revE d b du δ x)).1),
      (snocE d b (revFlags δ) (!du) (revE d b du δ x)).2))
  simp

theorem stringShift_revFlags_cons (du : Bool) (δ : List Bool) (c e : Fin (fineCount d b))
    (x y : stringWire d (sideString b (revFlags (du :: δ)))) :
    stringShift d b (revFlags (du :: δ)) c e x y = stringShift d b (revFlags δ ++ [!du]) c e (revE d b du δ x)
      (revE d b du δ y) := rfl

theorem stringShift_revFlags_nil (c e : Fin (fineCount d b)) (x y : stringWire d (sideString b (revFlags []))) :
    stringShift d b (revFlags []) c e x y = stringShift d b [] c e (revNilE d b x) (revNilE d b y) := rfl

theorem snocE_nil (du : Bool) (x : stringWire d (sideString b ([] ++ [du]))) :
    snocE d b [] du x = ((nilE d b).symm (), (consE d b du [] x).1) := rfl

theorem snocE_cons (du' : Bool) (δ : List Bool) (du : Bool) (x : stringWire d (sideString b (du' :: (δ ++ [du])))) :
    snocE d b (du' :: δ) du x =
      ((consE d b du' δ).symm ((consE d b du' (δ ++ [du]) x).1, (snocE d b δ du (consE d b du' (δ ++ [du]) x).2).1),
        (snocE d b δ du (consE d b du' (δ ++ [du]) x).2).2) := rfl

/-! ### The shifts -/

variable (d b) in
/-- **The shift of a letter has the transpose of the exchanged shift**: `S_{c,e}ᵀ = S_{e,c}`. -/
theorem labelShift_transpose (c e : Fin (fineCount d b)) : (labelShift d b c e)ᵀ = labelShift d b e c := by
  ext i j
  simp only [labelShift, Matrix.transpose_apply, Matrix.smul_apply, Matrix.hadamard_apply, smul_eq_mul]
  ring

theorem stringShift_cons_apply (du : Bool) (δ : List Bool) (c e : Fin (fineCount d b))
    (x y : stringWire d (sideString b (du :: δ))) :
    stringShift d b (du :: δ) c e x y = ∑ c', labelShift d b c' e (consE d b du δ x).1 (consE d b du δ y).1 *
      stringShift d b δ c c' (consE d b du δ x).2 (consE d b du δ y).2 := by
  show (∑ c', labelShift d b c' e ⊗ₖ stringShift d b δ c c') ((consE d b du δ x).1, (consE d b du δ x).2)
    ((consE d b du δ y).1, (consE d b du δ y).2) = _
  rw [Matrix.sum_apply]
  rfl

theorem stringShift_nil_apply (c e : Fin (fineCount d b)) (u u' : stringWire d (sideString b [])) :
    stringShift d b [] c e u u' = if c = e then 1 else 0 := by
  show (if c = e then (1 : Matrix Unit Unit ℂ) else 0) (nilE d b u) (nilE d b u') = _
  split_ifs <;> rfl

/-- **The shift of a string with a letter at the end**: the label passes the last letter first. -/
theorem stringShift_snoc (du : Bool) : ∀ (δ : List Bool) (c e : Fin (fineCount d b))
    (x y : stringWire d (sideString b (δ ++ [du]))),
    stringShift d b (δ ++ [du]) c e x y =
      ∑ c', stringShift d b δ c' e (snocE d b δ du x).1 (snocE d b δ du y).1 *
        labelShift d b c c' (snocE d b δ du x).2 (snocE d b δ du y).2
  | [], c, e => by
    show ∀ x y : stringWire d (sideString b [du]), stringShift d b [du] c e x y = _
    intro x y
    rw [stringShift_cons_apply, snocE_nil, snocE_nil]
    simp only [stringShift_nil_apply]
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  | du' :: δ, c, e => by
    show ∀ x y : stringWire d (sideString b (du' :: (δ ++ [du]))), stringShift d b (du' :: (δ ++ [du])) c e x y = _
    intro x y
    rw [stringShift_cons_apply, snocE_cons, snocE_cons]
    simp only [stringShift_snoc du δ, Finset.mul_sum]
    simp only [stringShift_cons_apply, Equiv.apply_symm_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The reversed transpose of the shift of a string** is the shift of the reversed string of the dual letters,
with the two labels exchanged. -/
theorem sideT_stringShift : ∀ (δ : List Bool) (c e : Fin (fineCount d b)),
    sideT (stringShift d b δ c e) = stringShift d b (revFlags δ) e c
  | [], c, e => by
    ext x y
    rw [sideT_apply, stringShift_revFlags_nil]
    show stringShift d b [] c e (revNilE d b y) (revNilE d b x) = _
    rw [stringShift_nil_apply, stringShift_nil_apply]
    by_cases h : c = e
    · subst h; rfl
    · simp only [h, Ne.symm h, if_false]
  | du :: δ, c, e => by
    ext x y
    have ih := fun c' => congrFun (congrFun (sideT_stringShift δ c c')
      (snocE d b (revFlags δ) (!du) (revE d b du δ x)).1) (snocE d b (revFlags δ) (!du) (revE d b du δ y)).1
    simp only [sideT_apply] at ih
    rw [sideT_apply, sideRev_symm_cons, sideRev_symm_cons, stringShift_cons_apply, stringShift_revFlags_cons,
      stringShift_snoc]
    simp only [Equiv.apply_symm_apply, ih]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [← labelShift_transpose d b c' e, Matrix.transpose_apply]
    ring

/-! ### The part of grade zero is the shift from `0` to `0` -/

section Cut

variable (c : FineCut d) (b)

/-- **The numbered parts of a letter add up to the identity** on the component. -/
theorem cutP₁_sum_letterTheta_false :
    cutP₁ c b * ∑ h, letterTheta c b false h = cutP₁ c b := by
  have hcol : ∀ x : Fin (fineCount d b), c.V * c.Vᴴ * ∑ h, cutΓ c b h x = c.V * c.Vᴴ := by
    intro x
    rw [Matrix.mul_sum]
    simp only [pΓ_eq]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum]
    have := (cutU_magic c b).col_sum x
    rw [this, Matrix.mul_one]
  have hlab : ∑ x : Fin (fineCount d b), letterRead d (b, false) b x = 1 := by
    have e : ∀ x, letterRead d (b, false) b x = fineLabel d b x := fun x => by
      have e := letterRead_self d (b, false) x
      simpa using e
    simp only [e]
    exact (d.D b).codeAtom_sum
  show ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
      ∑ h, ∑ x, cutΓ c b h x ⊗ₖ letterRead d (b, false) b x = _
  rw [Finset.sum_comm]
  simp only [← sum_kronecker_left', Matrix.mul_sum, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hcol]
  rw [← sum_kronecker_right', hlab]

theorem cutP₁_sum_letterTheta (du : Bool) :
    cutP₁ c b * ∑ h, letterTheta c b du h = cutP₁ c b := by
  cases du
  · exact cutP₁_sum_letterTheta_false (b := b) c
  · calc cutP₁ c b * ∑ h, letterTheta c b true h = ∑ h, cutP₁ c b * letterTheta c b true h := Matrix.mul_sum _ _ _
      _ = ∑ h, cutP₁ c b * letterTheta c b false (-h) :=
          Finset.sum_congr rfl fun h _ => by rw [letterTheta_true, letterTheta_false]
      _ = ∑ h, cutP₁ c b * letterTheta c b false h :=
          Fintype.sum_equiv (Equiv.neg (CutNum c b)) _ _ fun h => rfl
      _ = cutP₁ c b := by rw [← Matrix.mul_sum]; exact cutP₁_sum_letterTheta_false (b := b) c

/-- **The numbered parts of a string of one side add up to the identity** on the component. -/
theorem cutPk_sum_numParts : ∀ δs : List Bool,
    cutPk c (sideString b δs) * ∑ γ, numParts c b δs γ = cutPk c (sideString b δs)
  | [] => by
    have e : ∀ γ : CutNum c b, numParts c b [] γ = if γ = 0 then 1 else 0 := fun γ => rfl
    simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.mul_one]
  | du :: δs => by
    have ih := cutPk_sum_numParts δs
    have hre : ∀ h : CutNum c b, ∑ γ, carryAcross (letterPn c b du)
        (numParts c b δs (if du then γ + h else γ - h)) * liftTail (letterTheta c b du h) =
        carryAcross (letterPn c b du) (∑ γ, numParts c b δs γ) * liftTail (letterTheta c b du h) := by
      intro h
      rw [carryAcross_sum, Finset.sum_mul]
      cases du
      · exact Fintype.sum_equiv (Equiv.subRight h) _ _ fun γ => by simp
      · exact Fintype.sum_equiv (Equiv.addRight h) _ _ fun γ => by simp
    have hsum : (∑ γ, show Matrix (Fin c.k × (fineWire d b × stringWire d (sideString b δs))) (Fin c.k × (fineWire d b × stringWire d (sideString b δs))) ℂ from numParts c b (du :: δs) γ) =
        carryAcross (letterPn c b du) (∑ γ, numParts c b δs γ) * liftTail (∑ h, letterTheta c b du h) := by
      have hc : ∀ γ, (show Matrix (Fin c.k × (fineWire d b × stringWire d (sideString b δs))) (Fin c.k × (fineWire d b × stringWire d (sideString b δs))) ℂ from numParts c b (du :: δs) γ) =
          ∑ h, carryAcross (letterPn c b du) (numParts c b δs (if du then γ + h else γ - h)) *
            liftTail (letterTheta c b du h) := fun γ => numParts_cons c b du δs γ
      rw [Finset.sum_congr rfl fun γ _ => hc γ, Finset.sum_comm,
        Finset.sum_congr rfl fun h _ => hre h, ← Matrix.mul_sum, liftY_sum]
    have hM : cutPk c (sideString b δs) * ∑ γ, numParts c b δs γ =
        (∑ γ, numParts c b δs γ) * cutPk c (sideString b δs) := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_congr rfl fun γ _ => numParts_comm c b δs γ
    have key := cut_carry_term c (b, du) (sideString b δs) _ hM (∑ h, letterTheta c b du h)
    have hE : (liftTail (cutP₁ c b) : Matrix (Fin c.k × (fineWire d b × stringWire d (sideString b δs)))
        (Fin c.k × (fineWire d b × stringWire d (sideString b δs))) ℂ) =
        (c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b × stringWire d (sideString b δs))
          (fineWire d b × stringWire d (sideString b δs)) ℂ) := by
      rw [cutP₁, liftTail_kron, Matrix.one_kronecker_one]
    have hC : carryAcross (letterPn c b du) (cutPk c (sideString b δs)) =
        (c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b × stringWire d (sideString b δs))
          (fineWire d b × stringWire d (sideString b δs)) ℂ) := carry_cutPkOn c (b, du) (sideString b δs)
    show ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b × stringWire d (sideString b δs))
        (fineWire d b × stringWire d (sideString b δs)) ℂ)) *
        (∑ γ, show Matrix (Fin c.k × (fineWire d b × stringWire d (sideString b δs))) (Fin c.k × (fineWire d b × stringWire d (sideString b δs))) ℂ from numParts c b (du :: δs) γ) =
      (c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b × stringWire d (sideString b δs))
        (fineWire d b × stringWire d (sideString b δs)) ℂ)
    rw [hsum, key, ih, cutP₁_sum_letterTheta (b := b) c, hE, hC, ← Matrix.mul_kronecker_mul, cutP_idem,
      Matrix.mul_one]

/-- **The numbered part of total grade zero on the component is `p ⊗ P_X`.** -/
theorem cutPk_numParts_zero (δs : List Bool) :
    cutPk c (sideString b δs) * numParts c b δs 0 = (c.V * c.Vᴴ) ⊗ₖ gradeZeroProj d (sideString b δs) := by
  have hc := numParts_comm c b δs 0
  have hcomp := numParts_compress c b δs
  unfold compressY at hcomp
  have hp : cutPk c (sideString b δs) = (c.V ⊗ₖ (1 : Matrix (stringWire d (sideString b δs))
      (stringWire d (sideString b δs)) ℂ)) *
      (c.Vᴴ ⊗ₖ (1 : Matrix (stringWire d (sideString b δs)) (stringWire d (sideString b δs)) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  calc cutPk c (sideString b δs) * numParts c b δs 0
      = cutPk c (sideString b δs) * numParts c b δs 0 * cutPk c (sideString b δs) := by
        rw [Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc, cutPk_idem]
    _ = (c.V ⊗ₖ (1 : Matrix (stringWire d (sideString b δs)) (stringWire d (sideString b δs)) ℂ)) *
          ((c.Vᴴ ⊗ₖ (1 : Matrix (stringWire d (sideString b δs)) (stringWire d (sideString b δs)) ℂ)) *
            numParts c b δs 0 *
            (c.V ⊗ₖ (1 : Matrix (stringWire d (sideString b δs)) (stringWire d (sideString b δs)) ℂ))) *
          (c.Vᴴ ⊗ₖ (1 : Matrix (stringWire d (sideString b δs)) (stringWire d (sideString b δs)) ℂ)) := by
        rw [hp]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hcomp, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
        simp only [Matrix.mul_one, Matrix.one_mul]

end Cut

variable (d b)

/-- **The part of grade zero of a string of one side is its shift from the label `0` to the label `0`**:
`P_X = S^X_{0,0}`. -/
theorem gradeZeroProj_eq_shift (δs : List Bool) :
    gradeZeroProj d (sideString b δs) = stringShift d b δs (d.root b) (d.root b) := by
  obtain ⟨c⟩ := FineCut.nonempty d
  set E := cutPk c (sideString b δs)
  set Sh := stringShift d b δs (d.root b) (d.root b)
  have hroot : ∀ γ : CutNum c b, c.V * c.Vᴴ * cutΓ c b γ (d.root b) = if γ = 0 then c.V * c.Vᴴ else 0 := by
    intro γ
    rw [pΓ_eq, cutU_col_root]
    split_ifs <;> simp
  have hstep : ∀ γ : CutNum c b, E * (((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ Sh) * numParts c b δs γ) =
      if γ = 0 then E * numParts c b δs 0 else 0 := by
    intro γ
    rw [string_shift_cut c b (letterShiftAt_all c b) δs γ (d.root b), ← Matrix.mul_assoc,
      show E * (cutΓ c b γ (d.root b) ⊗ₖ (1 : Matrix (stringWire d (sideString b δs))
        (stringWire d (sideString b δs)) ℂ)) = (c.V * c.Vᴴ * cutΓ c b γ (d.root b)) ⊗ₖ
        (1 : Matrix (stringWire d (sideString b δs)) (stringWire d (sideString b δs)) ℂ) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul], hroot]
    split_ifs with h
    · subst h; rfl
    · rw [Matrix.zero_kronecker, Matrix.zero_mul]
  have hcomm : E * ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ Sh) = ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ Sh) * E := by
    simp only [E, cutPk, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hsum := Finset.sum_congr rfl fun γ (_ : γ ∈ Finset.univ) => hstep γ
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _), ← Matrix.mul_sum, ← Matrix.mul_sum, ← Matrix.mul_assoc,
    hcomm, Matrix.mul_assoc, cutPk_sum_numParts (b := b) c δs, cutPk_numParts_zero (b := b) c δs] at hsum
  refine (kron_cancel c ?_).symm
  rw [← hsum]
  simp only [E, cutPk, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- **The part of grade zero of the reversed string of the dual letters is the reversed transpose of the part of
grade zero**, for a string of one side: the part of the dual wire paired with the grade `γ` has the grade `-γ`. -/
theorem sideT_gradeZeroProj (δs : List Bool) :
    sideT (gradeZeroProj d (sideString b δs)) = gradeZeroProj d (sideString b (revFlags δs)) := by
  rw [gradeZeroProj_eq_shift, gradeZeroProj_eq_shift, sideT_stringShift]

end SymPlGH.Paper.Section15Steps
