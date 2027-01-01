module

public import SymPlGH.Paper.Section15StepsStringPassagesProofGlueData
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnGlueGram
/-!
# Section 15.11, Lemma 15.38 (7f) on the other side: the gluing map is a scaled coisometry onto its source (35c)

The two sides exchanged (Lemma 15.39): for mirror strings the gluing map `Θ_{S,S'}` satisfies
`Θ Θ^* = λ'² Q_{S S'}` and `Θ^* Θ = λ'² P B₁₂ B₂₃ K₁' K₂' P`, `λ' = |T|/q`, so `λ'⁻¹ Θ` with the projections of
its source and target is the data of a passage through the gluing map (`ThetaData`).

* `gluing_coGramColumn`, `lamR_ne_zeroColumn`, `gluing_thetaDataColumn`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace Corner

section Emb

variable {q : ℕ} (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool)

/-- **The coordinates picked by the contraction**: `y ↦ ((u, (last u, first u')), u')`, `y = u u'`. -/
def glueEmbColumn (y : strType q ((S₀ ++ [b]) ++ (b' :: S₁))) :
    (strType q (S₀ ++ [b]) × (Fin q × Fin q)) × strType q (b' :: S₁) :=
  (((strAppendEquiv (S₀ ++ [b]) (b' :: S₁) y).1,
      ((strAppendEquiv S₀ [b] (strAppendEquiv (S₀ ++ [b]) (b' :: S₁) y).1).2.1,
        (strAppendEquiv (S₀ ++ [b]) (b' :: S₁) y).2.1)),
    (strAppendEquiv (S₀ ++ [b]) (b' :: S₁) y).2)

theorem glueEmb_injectiveColumn : Function.Injective (glueEmbColumn (q := q) S₀ b b' S₁) := by
  intro y y' h
  apply (strAppendEquiv (S₀ ++ [b]) (b' :: S₁)).injective
  simp only [glueEmbColumn, Prod.mk.injEq] at h
  exact Prod.ext h.1.1 h.2

theorem glueEmb_iffColumn (y y' : strType q ((S₀ ++ [b]) ++ (b' :: S₁))) :
    glueEmbColumn (q := q) S₀ b b' S₁ y = glueEmbColumn S₀ b b' S₁ y' ↔ y = y' :=
  (glueEmb_injectiveColumn S₀ b b' S₁).eq_iff

/-- The contraction is the matrix of the coordinates it picks. -/
theorem thetaContract_eq_embColumn (y : strType q ((S₀ ++ [b]) ++ (b' :: S₁)))
    (x : (strType q (S₀ ++ [b]) × (Fin q × Fin q)) × strType q (b' :: S₁)) :
    thetaContract (q := q) S₀ b b' S₁ y x = if x = glueEmbColumn S₀ b b' S₁ y then 1 else 0 := by
  obtain ⟨⟨u, a1, a2⟩, v⟩ := x
  by_cases hx : ((u, a1, a2), v) = glueEmbColumn S₀ b b' S₁ y
  · rw [if_pos hx, hx]
    simp [thetaContract, glueEmbColumn]
  · rw [if_neg hx]
    simp only [thetaContract, Matrix.of_apply]
    split_ifs with h1 h2 h3 h4 <;> try ring
    exact absurd (by simp only [glueEmbColumn, Prod.mk.injEq]; exact ⟨⟨h1.symm, h3.symm, h4⟩, h2.symm⟩) hx

end Emb

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)
  (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "XX" => strType q (S₀ ++ [b])
local notation "YY" => strType q (b' :: S₁)
local notation "JJ" => Fin q × Fin q
local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass

theorem glueD_applyColumn (z : ListTupC M k × strType q ((S₀ ++ [b]) ++ (b' :: S₁)))
    (w : ListTupC M k × ((XX × JJ) × YY)) :
    glueDColumn M k S₀ b b' S₁ z w = if w = (z.1, glueEmbColumn S₀ b b' S₁ z.2) then 1 else 0 := by
  obtain ⟨t, y⟩ := z
  obtain ⟨t', x⟩ := w
  simp only [glueDColumn, Matrix.kroneckerMap_apply, Matrix.one_apply, thetaContract_eq_embColumn, Prod.mk.injEq]
  by_cases h1 : t = t' <;> by_cases h2 : x = glueEmbColumn S₀ b b' S₁ y <;> simp [h1, h2, eq_comm]

/-- **The contraction reads a matrix at the coordinates it picks**: `(d X d^*)(z, z') = X(d z, d z')`. -/
theorem glueD_sandwichColumn (X : Matrix (ListTupC M k × ((XX × JJ) × YY)) (ListTupC M k × ((XX × JJ) × YY)) ℂ)
    (z z' : ListTupC M k × strType q ((S₀ ++ [b]) ++ (b' :: S₁))) :
    (glueDColumn M k S₀ b b' S₁ * X * (glueDColumn M k S₀ b b' S₁)ᴴ) z z' =
      X (z.1, glueEmbColumn S₀ b b' S₁ z.2) (z'.1, glueEmbColumn S₀ b b' S₁ z'.2) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (z'.1, glueEmbColumn S₀ b b' S₁ z'.2)]
  · rw [Matrix.conjTranspose_apply, glueD_applyColumn, if_pos rfl, star_one, mul_one, Matrix.mul_apply,
      Finset.sum_eq_single (z.1, glueEmbColumn S₀ b b' S₁ z.2)]
    · rw [glueD_applyColumn, if_pos rfl, one_mul]
    · intro w _ hw
      rw [glueD_applyColumn, if_neg hw, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro w _ hw
    rw [Matrix.conjTranspose_apply, glueD_applyColumn, if_neg hw, star_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **(15.theta) at the two junctions**: at the coordinates picked by the contraction, the cuts `F G` are
`λ²` times the identity. -/
theorem glueFG_embColumn (t t' : ListTupC M k) (y y' : strType q ((S₀ ++ [b]) ++ (b' :: S₁))) :
    (glueFColumn M k r S₀ b b' S₁ * glueGColumn M k r S₀ b b' S₁) (t, glueEmbColumn S₀ b b' S₁ y) (t', glueEmbColumn S₀ b b' S₁ y') =
      lamRColumn pair ^ 2 * (if t = t' ∧ y = y' then 1 else 0) := by
  set e := glueEmbColumn S₀ b b' S₁ y with he
  set e' := glueEmbColumn S₀ b b' S₁ y' with he'
  have hj : e.1.2.2 = e.2.1 := rfl
  have hj' : e'.1.2.2 = e'.2.1 := rfl
  have hl : strLast S₀ b e.1.1 = e.1.2.1 := rfl
  have hl' : strLast S₀ b e'.1.1 = e'.1.2.1 := rfl
  rw [Matrix.mul_apply, Finset.sum_eq_single (t', e')]
  · have hG : glueGColumn M k r S₀ b b' S₁ (t', e') (t', e') = lamRColumn pair := by
      simp only [glueGColumn, Matrix.of_apply, if_true, mul_one]
      rw [adjRight_strTransfer_diagColumn M k r (S₀ ++ [b]) t' t' e'.1 e'.1 rfl, if_pos ⟨rfl, rfl⟩, mul_one]
    rw [hG]
    simp only [glueFColumn, Matrix.of_apply]
    by_cases hJ : e.1.2 = e'.1.2
    · by_cases hY : e.2 = e'.2
      · rw [if_pos hJ, if_pos hY, mul_one, mul_one,
          adjRight_strAppend_diagColumn M k r S₀ b t t' e.1.1 e'.1.1 (by rw [hl, hl', hJ])]
        have hiff : (t = t' ∧ e.1.1 = e'.1.1) ↔ (t = t' ∧ y = y') := by
          rw [← glueEmb_iffColumn S₀ b b' S₁ y y', ← he, ← he']
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h1, Prod.ext (Prod.ext h2 hJ) hY⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]⟩
        by_cases hc : t = t' ∧ y = y'
        · rw [if_pos (hiff.mpr hc), if_pos hc]; ring
        · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]; ring
      · have hne : ¬ y = y' := fun h => hY (by rw [he, he', h])
        rw [if_neg hY, if_neg (fun h : t = t' ∧ y = y' => hne h.2)]; ring
    · have hne : ¬ y = y' := fun h => hJ (by rw [he, he', h])
      rw [if_neg hJ, if_neg (fun h : t = t' ∧ y = y' => hne h.2)]; ring
  · rintro ⟨t'', v⟩ _ hv
    simp only [glueFColumn, glueGColumn, Matrix.of_apply]
    by_cases hJ : e.1.2 = v.1.2
    · by_cases hY : e.2 = v.2
      · by_cases hY' : v.2 = e'.2
        · rw [if_pos hJ, if_pos hY, if_pos hY', mul_one, mul_one, mul_one,
            adjRight_strTransfer_diagColumn M k r (S₀ ++ [b]) t'' t' v.1 e'.1
              (by rw [← hJ, hj, hY, hY', ← hj'])]
          have hne : ¬ (t'' = t' ∧ v.1 = e'.1) := by
            rintro ⟨h1, h2⟩; exact hv (by rw [h1, Prod.ext h2 hY'])
          rw [if_neg hne]; ring
        · rw [if_neg hY']; ring
      · rw [if_neg hY]; ring
    · rw [if_neg hJ]; ring
  · intro h; exact absurd (Finset.mem_univ _) h

theorem glueR_idemColumn : glueRColumn M k r S₀ b b' S₁ * glueRColumn M k r S₀ b b' S₁ = glueRColumn M k r S₀ b b' S₁ := by
  unfold glueRColumn returnProj
  have hp := pR_idemColumn M k r
  calc adjLeft (OF) (listL k) pR * adjRight (OF) (listL k) (glueCarrierColumn M S₀ b b' S₁) pR *
        (adjLeft (OF) (listL k) pR * adjRight (OF) (listL k) (glueCarrierColumn M S₀ b b' S₁) pR)
      = adjLeft (OF) (listL k) pR * (adjRight (OF) (listL k) (glueCarrierColumn M S₀ b b' S₁) pR *
          adjLeft (OF) (listL k) pR) * adjRight (OF) (listL k) (glueCarrierColumn M S₀ b b' S₁) pR := by
        simp only [Matrix.mul_assoc]
    _ = adjLeft (OF) (listL k) pR * (adjLeft (OF) (listL k) pR *
          adjRight (OF) (listL k) (glueCarrierColumn M S₀ b b' S₁) pR) *
          adjRight (OF) (listL k) (glueCarrierColumn M S₀ b b' S₁) pR := by rw [adjLeft_adjRight_comm]
    _ = adjLeft (OF) (listL k) ((OF).frameProd (listL k) pR pR) *
          adjRight (OF) (listL k) (glueCarrierColumn M S₀ b b' S₁) ((OF).frameProd (listL k) pR pR) := by
        rw [adjLeft_mul, adjRight_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hp]

/-- `d F G d^* = λ²`. -/
theorem glueD_FG_DColumn : glueDColumn M k S₀ b b' S₁ * (glueFColumn M k r S₀ b b' S₁ * glueGColumn M k r S₀ b b' S₁) *
    (glueDColumn M k S₀ b b' S₁)ᴴ = lamRColumn pair ^ 2 • (1 : Matrix _ _ ℂ) := by
  ext ⟨t, y⟩ ⟨t', y'⟩
  rw [glueD_sandwichColumn, glueFG_embColumn, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h1 : t = t' <;> by_cases h2 : y = y' <;> simp [h1, h2]

/-- **The output Gram of the gluing map** (15.theta): `Θ Θ^* = λ² R_{S S'}`, `λ = |T|/q`. -/
theorem gluing_coGramColumn :
    gluingC M k r S₀ b b' S₁ * (gluingC M k r S₀ b b' S₁)ᴴ =
      lamRColumn pair ^ 2 • returning (mirrorKindCharts M) (listL k) pR ((S₀ ++ [b]) ++ (b' :: S₁)) := by
  set d := glueDColumn M k S₀ b b' S₁
  set R := glueRColumn M k r S₀ b b' S₁
  set F := glueFColumn M k r S₀ b b' S₁
  set G := glueGColumn M k r S₀ b b' S₁
  set Cc := glueConcatColumn M k S₀ b b' S₁
  have hCC : Cc * Ccᴴ = 1 := glueConcat_coisoColumn M k S₀ b b' S₁
  have hRh : Rᴴ = R := glueR_hermColumn M k r S₀ b b' S₁
  have hFh : Fᴴ = F := glueF_hermColumn M k r S₀ b b' S₁
  have hGh : Gᴴ = G := glueG_hermColumn M k r S₀ b b' S₁
  have hR : R * R = R := glueR_idemColumn M k r S₀ b b' S₁
  have hF : F * F = F := glueF_idemColumn M k r S₀ b b' S₁
  have hG : G * G = G := glueG_idemColumn M k r S₀ b b' S₁
  have hRF : R * F = F * R := glueR_glueFColumn M k r S₀ b b' S₁
  have hRG : R * G = G * R := glueR_glueGColumn M k r S₀ b b' S₁
  have hFG : F * G = G * F := glueF_glueGColumn M k r S₀ b b' S₁
  have hd : returning (mirrorKindCharts M) (listL k) pR ((S₀ ++ [b]) ++ (b' :: S₁)) * d = d * R :=
    glue_returning_dColumn M k r S₀ b b' S₁
  have hRFG : R * F * G * (G * F * R) = R * (F * G) := by
    have e1 : F * G * (G * F) = F * G := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc G G F, hG, ← hFG, ← Matrix.mul_assoc, hF]
    have e2 : F * G * R = R * (F * G) := by
      rw [Matrix.mul_assoc, ← hRG, ← Matrix.mul_assoc, ← hRF, Matrix.mul_assoc]
    calc R * F * G * (G * F * R) = R * ((F * G * (G * F)) * R) := by simp only [Matrix.mul_assoc]
      _ = R * (R * (F * G)) := by rw [e1, e2]
      _ = R * (F * G) := by rw [← Matrix.mul_assoc, hR]
  rw [gluing_eqColumn]
  calc d * R * F * G * Cc * (d * R * F * G * Cc)ᴴ
      = d * (R * F * G * (Cc * Ccᴴ) * (G * F * R)) * dᴴ := by
        simp only [conjTranspose_mul, hRh, hFh, hGh, Matrix.mul_assoc]
    _ = d * R * (F * G) * dᴴ := by rw [hCC, Matrix.mul_one, hRFG]; simp only [Matrix.mul_assoc]
    _ = returning (mirrorKindCharts M) (listL k) pR ((S₀ ++ [b]) ++ (b' :: S₁)) * (d * (F * G) * dᴴ) := by
        rw [← hd]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [glueD_FG_DColumn, Matrix.mul_smul, Matrix.mul_one]

omit [Nonempty pair.leftSupport] in
theorem lamR_ne_zeroColumn [Nonempty pair.leftSupport] : lamRColumn pair ≠ 0 := by
  obtain ⟨s⟩ := (inferInstance : Nonempty pair.leftSupport)
  have hS : (Fintype.card pair.leftSupport : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := pair.leftSupport)).ne'
  have hq : (q : ℂ) ≠ 0 := by
    have : 0 < q := Fin.pos s.1
    exact_mod_cast this.ne'
  unfold lamRColumn
  refine mul_ne_zero ?_ (inv_ne_zero hq)
  simpa using hS

/-- **The data of the step for the gluing map**: `Θ Θ^* = λ² R_{S S'}`, `Θ^* Θ = λ² P B₁₂ B₂₃ K₁ K₂ P`. -/
theorem gluing_thetaDataColumn (hk : 0 < k) :
    ThetaData (lamRColumn pair ^ 2) (gluingC M k r S₀ b b' S₁)
      (returning (mirrorKindCharts M) (listL k) pR ((S₀ ++ [b]) ++ (b' :: S₁)))
      (gluingSourceGramColumn M k r S₀ b b' S₁) (gluingSourceProjColumn M k r S₀ b b' S₁) := by
  set Θ := gluingC M k r S₀ b b' S₁ with hΘ
  set Q := returning (mirrorKindCharts M) (listL k) pR ((S₀ ++ [b]) ++ (b' :: S₁)) with hQdef
  set E := gluingSourceGramColumn M k r S₀ b b' S₁ with hEdef
  have hκ : lamRColumn pair ^ 2 ≠ 0 := pow_ne_zero 2 (lamR_ne_zeroColumn (pair := pair))
  have hκr : star (lamRColumn pair ^ 2) = lamRColumn pair ^ 2 := by rw [star_pow, star_lamRColumn]
  have hco : Θ * Θᴴ = lamRColumn pair ^ 2 • Q := gluing_coGramColumn M k r S₀ b b' S₁
  have hiso : Θᴴ * Θ = lamRColumn pair ^ 2 • E := gluing_gramColumn M k r S₀ b b' S₁ (glue35aColumn M k r S₀ b b' S₁ hk)
  have hQh : Qᴴ = Q := returning_placeOne_hermColumn M k r _
  have hQ : Q * Q = Q := returning_idem _ _ _ _ (pR_idemColumn M k r)
  have hQΘ : Q * Θ = Θ := by
    have hd := glue_returning_dColumn M k r S₀ b b' S₁
    have hR := glueR_idemColumn M k r S₀ b b' S₁
    rw [hΘ, gluing_eqColumn]
    simp only [← Matrix.mul_assoc]
    rw [hQdef, hd, Matrix.mul_assoc (glueDColumn M k S₀ b b' S₁), hR]
  have hPh : (gluingSourceProjColumn M k r S₀ b b' S₁)ᴴ = gluingSourceProjColumn M k r S₀ b b' S₁ :=
    glueSourceCut_hermColumn M k r S₀ b b' S₁
  have hP : gluingSourceProjColumn M k r S₀ b b' S₁ * gluingSourceProjColumn M k r S₀ b b' S₁ =
      gluingSourceProjColumn M k r S₀ b b' S₁ := by
    rw [gluingSourceProjColumn, ← mul_kronecker_mul, ← mul_kronecker_mul,
      returning_idem _ _ _ _ (pR_idemColumn M k r), returning_idem _ _ _ _ (pR_idemColumn M k r), transferProj_idemC M k r]
  have hEh : Eᴴ = E := by
    have e := congrArg conjTranspose hiso
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hiso, conjTranspose_smul, hκr] at e
    exact (smul_right_injective _ hκ e).symm
  have hE : E * E = E := by
    have e : (Θᴴ * Θ) * (Θᴴ * Θ) = lamRColumn pair ^ 2 • (Θᴴ * Θ) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Θ, hco, Matrix.smul_mul, Matrix.mul_smul, hQΘ]
    rw [hiso, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul] at e
    exact smul_right_injective _ (mul_ne_zero hκ hκ) e
  refine ⟨hκ, hκr, hco, hiso, hQh, hQ, hEh, hE, hPh, ?_⟩
  rw [hEdef, gluingSourceGramColumn, Matrix.mul_assoc, hP]

end Corner

end SymPlGH.Paper.Section15Steps
