module

public import SymPlGH.Paper.Section15GradeZeroCoproductGram

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.44(iii): a letter is carried into the part of grade zero of two letters by inserting the unit

For a letter `l` of one side, the map `x ↦ x ⊗ 𝟙` from `l` to `l l` carries the part of grade zero of `l` into that
of `l l` with the Gram `|F|`, the number of coordinates of the fine class:

  `U^* P_{l l} U = |F| P_l`.

With the numbering adjoined at a component: the unit `𝟙` has grade zero, so the numbered part of the second letter
read at `𝟙` is `|F| Γ(h, 0)`, which on the component is `|F|` at the number `0` and vanishes elsewhere.

* `letterUnitCol`, `unitSecond`: the unit and the map `x ↦ x ⊗ 𝟙`.
* `numPartsOn_one`: the numbered parts of one letter.
* `unit_sandwich_letterTheta`: the numbered part of a letter read at `𝟙`.
* `unit_gram_side`: `U^* P_{l l} U = |F| P_l`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Even.Record SymPlGH.TwoSorted MarkedRectangularOperator
  SymPlGH.Paper.StepsFamilyNumbering
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  (c : FineCut d) (b : Bool)

/-- The unit `𝟙` of a letter, as a column on the string of one letter. -/
def letterUnitCol (D : Type) : Matrix (D × Unit) Unit ℂ := Matrix.of fun _ _ => 1

variable (d) in
/-- **The insertion of the unit** `x ↦ x ⊗ 𝟙` from a letter `l` of the side `b` to `l l`. -/
def unitSecond (b : Bool) : Matrix (fineWire d b × (fineWire d b × Unit)) (fineWire d b × Unit) ℂ :=
  (1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ letterUnitCol (fineWire d b)

/-- The numbered parts of one letter, in the coordinates of two factors. -/
abbrev numPartsOne (γ : CutNum c b) :
    Matrix (Fin c.k × (fineWire d b × Unit)) (Fin c.k × (fineWire d b × Unit)) ℂ :=
  numPartsOn c b [(b, false)] γ

/-- **The numbered parts of one letter** are the parts of the letter. -/
theorem numPartsOne_eq (g : CutNum c b) : numPartsOne c b g = liftTail (letterTheta c b false g) := by
  have e : numPartsOne c b g = ∑ h, carryAcross (letterPn c b false)
      (if g - h = 0 then (1 : Matrix (Fin c.k × Unit) (Fin c.k × Unit) ℂ) else 0) *
      liftTail (letterTheta c b false h) := numPartsOn_cons_side c b false [] g
  have hu := letterPn_unitary c b false
  have e2 : ∀ h : CutNum c b, carryAcross (letterPn c b false)
      (if g - h = 0 then (1 : Matrix (Fin c.k × Unit) (Fin c.k × Unit) ℂ) else 0) =
      if h = g then 1 else 0 := fun h => by
    by_cases hh : h = g
    · rw [if_pos (by rw [hh, sub_self]), if_pos hh]; exact carryAcross_one hu.1
    · rw [if_neg (fun h0 => hh (sub_eq_zero.mp h0).symm), if_neg hh]; exact carryAcross_zero
  simp only [e2, ite_mul, Matrix.one_mul, Matrix.zero_mul] at e
  rw [Finset.sum_ite_eq'] at e
  simpa using e

/-- **The numbered part of a letter read at the unit** is `|F| Γ(h, 0)`. -/
theorem unit_sandwich_letterTheta (g : CutNum c b) :
    ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ (letterUnitCol (fineWire d b))ᴴ) *
        (liftTail (letterTheta c b false g) : Matrix (Fin c.k × (fineWire d b × Unit)) (Fin c.k × (fineWire d b × Unit)) ℂ) *
        ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ letterUnitCol (fineWire d b)) =
      (Fintype.card (fineWire d b) : ℂ) • (cutΓ c b g (fineZero d b) ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
  have hR : ∀ x, letterRead d (b, false) b x = fineLabel d b x := fun x => by
    have e := letterRead_self d (b, false) x
    simpa using e
  have hsum : ∀ x : Fin (fineCount d b), ∑ z : fineWire d b, ∑ z' : fineWire d b, fineLabel d b x z z' =
      if x = fineZero d b then (Fintype.card (fineWire d b) : ℂ) else 0 := fun x => by
    have h := fineLabel_ones d b x
    have e : ∀ z, ∑ z', fineLabel d b x z z' = if x = fineZero d b then 1 else 0 := fun z => by
      have := congrFun h z
      simp only [Matrix.mulVec, dotProduct, mul_one] at this
      rw [this]; split_ifs <;> rfl
    simp only [e]
    split_ifs <;> simp
  have hY : ∀ x : Fin (fineCount d b), (letterUnitCol (fineWire d b))ᴴ * (fineLabel d b x ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
      letterUnitCol (fineWire d b) = (if x = fineZero d b then (Fintype.card (fineWire d b) : ℂ) else 0) • (1 : Matrix Unit Unit ℂ) := by
    intro x
    ext ⟨⟩ ⟨⟩
    rw [← hsum x]
    simp [Matrix.mul_apply, Fintype.sum_prod_type, letterUnitCol, kroneckerMap_apply, Matrix.conjTranspose_apply]
    exact Finset.sum_comm
  rw [letterTheta_eq]
  simp only [hR]
  rw [liftTail_sum', Matrix.mul_sum, Matrix.sum_mul]
  simp only [liftTail_kron, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hY, Matrix.kronecker_smul]
  rw [Finset.sum_eq_single (fineZero d b) (fun x _ hx => by rw [if_neg hx, zero_smul]) (fun h => absurd (Finset.mem_univ _) h),
    if_pos rfl]

/-- The numbered parts of two letters, in the coordinates of three factors. -/
abbrev numPartsTwo (γ : CutNum c b) :
    Matrix (Fin c.k × (fineWire d b × (fineWire d b × Unit))) (Fin c.k × (fineWire d b × (fineWire d b × Unit))) ℂ :=
  numPartsOn c b [(b, false), (b, false)] γ

theorem numPartsTwo_eq (γ : CutNum c b) :
    numPartsTwo c b γ = ∑ h, carryAcross (letterPn c b false) (numPartsOne c b (γ - h)) *
      liftTail (letterTheta c b false h) :=
  numPartsOn_cons_side c b false [(b, false)] γ

/-- The number `Γ(g, 0)` on the component is the projection of the component at the number `0`. -/
theorem cutP_cutΓ_zero (g : CutNum c b) :
    c.V * c.Vᴴ * cutΓ c b g (fineZero d b) = if g = 0 then c.V * c.Vᴴ else 0 := by
  rw [pΓ_eq, show fineZero d b = d.root b from rfl, cutU_col_root]
  split_ifs <;> simp

variable (d) in
/-- The part of grade zero of the side of one letter, in the coordinates of two factors. -/
abbrev sideProjOne (b : Bool) : Matrix (fineWire d b × Unit) (fineWire d b × Unit) ℂ :=
  sideZeroProj d b [(b, false)]

variable (d) in
/-- The part of grade zero of the side of two letters, in the coordinates of three factors. -/
abbrev sideProjTwo (b : Bool) : Matrix (fineWire d b × (fineWire d b × Unit)) (fineWire d b × (fineWire d b × Unit)) ℂ :=
  sideZeroProj d b [(b, false), (b, false)]

/-- **A letter is carried into the part of grade zero of two letters by inserting the unit** (Lemma 15.44(iii)):
`U^* P_{l l} U = |F| P_l` for the projections of the side. -/
theorem unit_gram_side (b : Bool) :
    (unitSecond d b)ᴴ * sideProjTwo d b * unitSecond d b = (Fintype.card (fineWire d b) : ℂ) • sideProjOne d b := by
  obtain ⟨c⟩ := FineCut.nonempty d
  have hu := letterPn_unitary c b false
  set UK : Matrix (Fin c.k × (fineWire d b × (fineWire d b × Unit))) (Fin c.k × (fineWire d b × Unit)) ℂ :=
    (1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ unitSecond d b with hUK
  set E0 : Matrix (Fin c.k × Unit) (Fin c.k × Unit) ℂ := (c.V * c.Vᴴ) ⊗ₖ (1 : Matrix Unit Unit ℂ) with hE0
  set E1 : Matrix (Fin c.k × (fineWire d b × Unit)) (Fin c.k × (fineWire d b × Unit)) ℂ :=
    (c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b × Unit) (fineWire d b × Unit) ℂ) with hE1
  set E2 : Matrix (Fin c.k × (fineWire d b × (fineWire d b × Unit))) (Fin c.k × (fineWire d b × (fineWire d b × Unit))) ℂ :=
    (c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b × (fineWire d b × Unit)) (fineWire d b × (fineWire d b × Unit)) ℂ)
    with hE2
  have hP1 : (c.V * c.Vᴴ) ⊗ₖ sideProjOne d b = E1 * numPartsOne c b 0 := (cutPk_numPartsOn_zero c b _).symm
  have hP2 : (c.V * c.Vᴴ) ⊗ₖ sideProjTwo d b = E2 * numPartsTwo c b 0 := (cutPk_numPartsOn_zero c b _).symm
  have hCE : carryAcross (letterPn c b false) E0 = E1 := by
    rw [hE0, carryAcross_kron, (letterShiftAt_all c b false).passV]
    exact liftTail_cutP₁_kron c b Unit
  have hUKa : UKᴴ = (1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ
      (letterUnitCol (fineWire d b))ᴴ) := by
    rw [hUK, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, unitSecond, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one]
  have hUKb : UK = ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ
      (letterUnitCol (fineWire d b))ᴴ))ᴴ := by
    rw [← hUKa, Matrix.conjTranspose_conjTranspose]
  have hUE : UKᴴ * E2 = E1 * UKᴴ := by
    rw [hUKa]; exact one_kron_comm_kron_one _ _
  have hUΘ : ∀ h, (liftTail (letterTheta c b false h) :
      Matrix (Fin c.k × (fineWire d b × (fineWire d b × Unit))) (Fin c.k × (fineWire d b × (fineWire d b × Unit))) ℂ) * UK =
      UK * liftTail (letterTheta c b false h) := fun h => by
    rw [hUK, unitSecond]
    exact (one_one_kron_liftTail (letterUnitCol (fineWire d b)) _).symm
  have hterm : ∀ h, UKᴴ * (E2 * (carryAcross (letterPn c b false) (liftTail (letterTheta c b false (0 - h))) *
      liftTail (letterTheta c b false h))) * UK =
      (Fintype.card (fineWire d b) : ℂ) • (if h = 0 then E1 * liftTail (letterTheta c b false h) else 0) := fun h => by
    have s1 : UKᴴ * (E2 * (carryAcross (letterPn c b false) (liftTail (letterTheta c b false (0 - h))) *
        liftTail (letterTheta c b false h))) * UK =
        E1 * (UKᴴ * carryAcross (letterPn c b false) (liftTail (letterTheta c b false (0 - h))) * UK) *
          liftTail (letterTheta c b false h) := by
      rw [← Matrix.mul_assoc UKᴴ E2, hUE]
      simp only [Matrix.mul_assoc]
      rw [hUΘ]
    have s2 : UKᴴ * carryAcross (letterPn c b false) (liftTail (letterTheta c b false (0 - h))) * UK =
        carryAcross (letterPn c b false) ((Fintype.card (fineWire d b) : ℂ) •
          (cutΓ c b (0 - h) (fineZero d b) ⊗ₖ (1 : Matrix Unit Unit ℂ))) := by
      rw [hUKa, hUKb, carryAcross_conj, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        Matrix.conjTranspose_conjTranspose, unit_sandwich_letterTheta]
    have s3 : E1 * carryAcross (letterPn c b false) (cutΓ c b (0 - h) (fineZero d b) ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
        if h = 0 then E1 else 0 := by
      rw [← hCE, ← carryAcross_mul hu.2, hE0, ← Matrix.mul_kronecker_mul, cutP_cutΓ_zero, Matrix.one_mul]
      by_cases hh : h = 0
      · rw [if_pos (by rw [hh, sub_zero]), if_pos hh]
      · rw [if_neg (fun h0 => hh (by rw [zero_sub, neg_eq_zero] at h0; exact h0)), if_neg hh, Matrix.zero_kronecker,
          carryAcross_zero]
    rw [s1, s2, carryAcross_smul, Matrix.mul_smul, s3, Matrix.smul_mul]
    split_ifs <;> simp
  refine kron_cutP_cancel d c ?_
  have lhs : (c.V * c.Vᴴ) ⊗ₖ ((unitSecond d b)ᴴ * sideProjTwo d b * unitSecond d b) =
      UKᴴ * ((c.V * c.Vᴴ) ⊗ₖ sideProjTwo d b) * UK := by
    rw [hUK, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [lhs, hP2, Matrix.kronecker_smul, hP1, numPartsTwo_eq, Matrix.mul_sum, Matrix.mul_sum, Matrix.sum_mul]
  simp only [numPartsOne_eq, hterm]
  rw [← Finset.smul_sum, Finset.sum_ite_eq']
  simp

end SymPlGH.Paper.Section15Steps
