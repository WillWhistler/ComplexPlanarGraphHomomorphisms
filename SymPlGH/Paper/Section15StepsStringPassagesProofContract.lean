module

public import SymPlGH.Paper.Section15StepsStringPassagesProofCutRows
public import SymPlGH.Paper.Section15StepsStringPassagesProofBase
public import SymPlGH.Paper.Section15StepsStringPassagesProofGlue

/-!
# Section 15.11, Lemma 15.38 (7g): the contraction of the gluing map is natural

The contraction `d` of the gluing map multiplies the last letter of `S` by the first letter `A` of the transfer
wire and the first letter of `S'` by the second. The pointwise products `V ⊗ A → V`, `A ⊗ V → V` (and for `Vᵛ`)
are natural for both outer codes, and so are the identifications of the strings `S S'` with `S ⊗ S'`; hence
`d` is a natural map of carriers, and the cut of `S S'` returning to the place pulls back along it.

* `Lv_leftAct_hom`, `leg_leftAct_hom`: `A ⊗ Vᵛ → Vᵛ` and `A ⊗ b → b` are natural.
* `appendMat`, `appendMat_hom`: `S ⊗ S' = S S'` is natural.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Append

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q)

/-- The identification of `S ⊗ S'` with the string `S S'`. -/
def appendMat (S S' : List Bool) : Matrix (strType q (S ++ S')) (strType q S × strType q S') ℂ :=
  Matrix.of fun y x => if strAppendEquiv S S' y = x then 1 else 0

/-- **The identification of `S ⊗ S'` with `S S'` is natural.** -/
theorem appendMat_hom : ∀ (S S' : List Bool),
    Carrier.Hom ((K.strCarrier S).tensor (K.strCarrier S')) (K.strCarrier (S ++ S')) (appendMat (q := q) S S')
  | [], S' => by
    have e : appendMat (q := q) [] S' = Carrier.leftUnitorMat (strType q S') := by
      ext y ⟨u, y'⟩
      cases u
      change (if (((), y) : Unit × strType q S') = ((), y') then (1 : ℂ) else 0) = (if y' = y then 1 else 0)
      by_cases h : y = y' <;> simp [h, eq_comm]
    rw [e]
    exact Carrier.hom_unitor (K.strCarrier S')
  | a :: S, S' => by
    have ih := appendMat_hom S S'
    have h := (Carrier.Hom.adjoint (Carrier.Hom.assoc (K.legCarrier a) (K.strCarrier S) (K.strCarrier S'))).comp
      ((Carrier.Hom.id (K.legCarrier a)).kron ih)
    let cons : Matrix (Fin q × strType q (S ++ S')) ((Fin q × strType q S) × strType q S') ℂ :=
      Matrix.of fun y x => if ((y.1, (strAppendEquiv S S' y.2).1), (strAppendEquiv S S' y.2).2) = x then 1 else 0
    have e0 : appendMat (q := q) (a :: S) S' = cons := rfl
    have e1 : cons = ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ appendMat (q := q) S S') *
        (Carrier.assocMat (Fin q) (strType q S) (strType q S'))ᴴ := by
      ext ⟨x, y⟩ ⟨⟨x', s⟩, s'⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [cons, appendMat, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Matrix.conjTranspose_apply, Carrier.assocMat, Fintype.sum_prod_type, Prod.mk.injEq, ite_and, mul_ite, ite_mul,
        mul_one, one_mul, mul_zero, zero_mul, star_one, star_zero, apply_ite star, Finset.sum_ite_eq,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
      by_cases h1 : x = x' <;> by_cases h2 : (strAppendEquiv S S' y).1 = s <;>
        by_cases h3 : (strAppendEquiv S S' y).2 = s' <;> simp [h1, h2, h3, Prod.ext_iff] <;> aesop
    rw [e0, e1]
    exact h

end Append

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "KK" => shoreKindCharts M

/-- **The pointwise product `A ⊗ Vᵛ → Vᵛ` is natural for both outer codes.** -/
theorem Lv_leftAct_hom : Carrier.Hom (M.AL.tensor M.Lv) M.Lv (coordinateCopy (C := Fin q))ᴴ := by
  obtain ⟨-, entL⟩ := pair.complexEntrance_of_cyclic C finite charts
  obtain ⟨normalPL, gramPL⟩ := charts.rightForm.chargedSourceTransport_support M.hadamard
  apply Carrier.hom_of_pass
  intro s
  cases s
  · rw [Carrier.tensor_pass, M.Lv_false, M.AL_false]
    have e := carrierPowerPassage_copyProduct charts.left.chargedPassage entL.normal entL.magic
      ((period - 1) * 0) ((period - 1) * (period - 1))
    dsimp only at e
    rw [show (period - 1) * 0 + (period - 1) * (period - 1) = (period - 1) * (period - 1) by ring] at e
    exact e
  · rw [Carrier.tensor_pass, M.Lv_true, M.AL_true]
    have e := carrierPowerPassage_copyProduct _ normalPL gramPL 0 (period - 1)
    dsimp only at e
    rw [zero_add] at e
    exact e

/-- **The pointwise product `A ⊗ b → b` of a leg is natural.** -/
theorem leg_leftAct_hom (b : Bool) :
    Carrier.Hom (M.AL.tensor ((KK).legCarrier b)) ((KK).legCarrier b) (coordinateCopy (C := Fin q))ᴴ := by
  cases b
  · exact Lv_leftAct_hom M
  · exact M.leftAct_hom

/-- The product of the last letter of `S₀ b` by a function. -/
def lastMul (S₀ : List Bool) (b : Bool) : Matrix (strType q (S₀ ++ [b])) (strType q (S₀ ++ [b]) × Fin q) ℂ :=
  Matrix.of fun x w => if x = w.1 ∧ (strAppendEquiv S₀ [b] x).2.1 = w.2 then 1 else 0

/-- **The product of the last letter by a function is natural.** -/
theorem lastMul_hom (b : Bool) : ∀ S₀ : List Bool,
    Carrier.Hom (((KK).strCarrier (S₀ ++ [b])).tensor M.AL) ((KK).strCarrier (S₀ ++ [b])) (lastMul (q := q) S₀ b)
  | [] => by
    have h := ((Carrier.Hom.adjoint (hom_strRightUnit ((KK).legCarrier b))).kron (Carrier.Hom.id M.AL)).comp
      ((leg_AL_rightAct M b).comp (hom_strRightUnit ((KK).legCarrier b)))
    let one : Matrix (Fin q × Unit) ((Fin q × Unit) × Fin q) ℂ :=
      Matrix.of fun x w => if x = w.1 ∧ x.1 = w.2 then 1 else 0
    have e0 : lastMul (q := q) [] b = one := rfl
    have e1 : one = strRightUnit (Fin q) * (coordinateCopy (C := Fin q))ᴴ *
        ((strRightUnit (Fin q))ᴴ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) := by
      ext ⟨x, u⟩ ⟨⟨x', u'⟩, a⟩
      cases u; cases u'
      simp only [one, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, strRightUnit, coordinateCopy,
        Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq, ite_and,
        apply_ite star, star_one, star_zero, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel,
        Finset.sum_const_zero, Fintype.univ_unit, Finset.sum_singleton, and_true, true_and]
      by_cases h1 : x = x' <;> by_cases h2 : x = a <;> simp_all <;> aesop
    rw [e0, e1]
    exact h
  | c :: S₀ => by
    have ih := lastMul_hom b S₀
    have h := (Carrier.Hom.adjoint (Carrier.Hom.assoc ((KK).legCarrier c) ((KK).strCarrier (S₀ ++ [b])) M.AL)).comp
      ((Carrier.Hom.id ((KK).legCarrier c)).kron ih)
    let cons : Matrix (Fin q × strType q (S₀ ++ [b])) ((Fin q × strType q (S₀ ++ [b])) × Fin q) ℂ :=
      Matrix.of fun x w => if x = w.1 ∧ (strAppendEquiv S₀ [b] x.2).2.1 = w.2 then 1 else 0
    have e0 : lastMul (q := q) (c :: S₀) b = cons := rfl
    have e1 : cons = ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ lastMul (q := q) S₀ b) *
        (Carrier.assocMat (Fin q) (strType q (S₀ ++ [b])) (Fin q))ᴴ := by
      ext ⟨x, y⟩ ⟨⟨x', y'⟩, a⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [cons, lastMul, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Matrix.conjTranspose_apply, Carrier.assocMat, Fintype.sum_prod_type, Prod.mk.injEq, ite_and, mul_ite,
        ite_mul, mul_one, one_mul, mul_zero, zero_mul, star_one, star_zero, apply_ite star, Finset.sum_ite_eq,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
      by_cases h1 : x = x' <;> by_cases h2 : y = y' <;> simp [h1, h2] <;> aesop
    rw [e0, e1]
    exact h

/-- The product of the first letter of `b' S₁` by a function. -/
def firstMul (b' : Bool) (S₁ : List Bool) : Matrix (strType q (b' :: S₁)) (Fin q × strType q (b' :: S₁)) ℂ :=
  Matrix.of fun y w => if y = w.2 ∧ y.1 = w.1 then 1 else 0

/-- **The product of the first letter by a function is natural.** -/
theorem firstMul_hom (b' : Bool) (S₁ : List Bool) :
    Carrier.Hom (M.AL.tensor ((KK).strCarrier (b' :: S₁))) ((KK).strCarrier (b' :: S₁)) (firstMul (q := q) b' S₁) := by
  have h := (Carrier.Hom.assoc M.AL ((KK).legCarrier b') ((KK).strCarrier S₁)).comp
    ((leg_leftAct_hom M b').kron (Carrier.Hom.id ((KK).strCarrier S₁)))
  let first : Matrix (Fin q × strType q S₁) (Fin q × (Fin q × strType q S₁)) ℂ :=
    Matrix.of fun y w => if y = w.2 ∧ y.1 = w.1 then 1 else 0
  have e0 : firstMul (q := q) b' S₁ = first := rfl
  have e1 : first = ((coordinateCopy (C := Fin q))ᴴ ⊗ₖ (1 : Matrix (strType q S₁) (strType q S₁) ℂ)) *
      Carrier.assocMat (Fin q) (Fin q) (strType q S₁) := by
    ext ⟨x, y⟩ ⟨a, ⟨x', y'⟩⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [first, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, coordinateCopy,
      Matrix.conjTranspose_apply, Carrier.assocMat, Fintype.sum_prod_type, Prod.mk.injEq, ite_and, mul_ite,
      ite_mul, mul_one, one_mul, mul_zero, zero_mul, star_one, star_zero, apply_ite star, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    by_cases h1 : x = x' <;> by_cases h2 : y = y' <;> by_cases h3 : x = a <;> simp [h1, h2, h3] <;> aesop
  rw [e0, e1]
  exact h

variable (k : ℕ) (r : Fin k) (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool)

/-- The regrouping `(S ⊗ (A ⊗ A)) ⊗ S' = (S ⊗ A) ⊗ (A ⊗ S')`. -/
def glueRegroup :
    Matrix ((strType q (S₀ ++ [b]) × Fin q) × (Fin q × strType q (b' :: S₁)))
      ((strType q (S₀ ++ [b]) × (Fin q × Fin q)) × strType q (b' :: S₁)) ℂ :=
  Matrix.of fun p w => if p.1.1 = w.1.1 ∧ p.1.2 = w.1.2.1 ∧ p.2.1 = w.1.2.2 ∧ p.2.2 = w.2 then 1 else 0

theorem glueRegroup_hom :
    Carrier.Hom (glueCarrier M S₀ b b' S₁)
      ((((KK).strCarrier (S₀ ++ [b])).tensor M.AL).tensor (M.AL.tensor ((KK).strCarrier (b' :: S₁))))
      (glueRegroup (q := q) S₀ b b' S₁) := by
  have h := ((Carrier.Hom.adjoint (Carrier.Hom.assoc ((KK).strCarrier (S₀ ++ [b])) (M.AL.tensor M.AL)
      ((KK).strCarrier (b' :: S₁)))).comp
    ((Carrier.Hom.id ((KK).strCarrier (S₀ ++ [b]))).kron
      (Carrier.Hom.adjoint (Carrier.Hom.assoc M.AL M.AL ((KK).strCarrier (b' :: S₁)))))).comp
    (Carrier.Hom.assoc ((KK).strCarrier (S₀ ++ [b])) M.AL (M.AL.tensor ((KK).strCarrier (b' :: S₁))))
  convert h using 1
  ext ⟨⟨x, a⟩, ⟨a', y⟩⟩ ⟨⟨x', ⟨a₁, a₂⟩⟩, y'⟩
  simp only [glueRegroup, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.conjTranspose_apply, Carrier.assocMat, Prod.mk.injEq, ite_and, mul_ite, ite_mul,
    mul_one, one_mul, mul_zero, zero_mul, star_one, star_zero, apply_ite star, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  try (by_cases h1 : x = x' <;> by_cases h2 : a = a₁ <;> by_cases h3 : a' = a₂ <;> by_cases h4 : y = y' <;>
    simp [h1, h2, h3, h4] <;> aesop)

theorem thetaContract_eq :
    thetaContract (q := q) S₀ b b' S₁ = appendMat (q := q) (S₀ ++ [b]) (b' :: S₁) *
      (lastMul (q := q) S₀ b ⊗ₖ firstMul (q := q) b' S₁) * glueRegroup (q := q) S₀ b b' S₁ := by
  ext y ⟨⟨x, ⟨a₁, a₂⟩⟩, y'⟩
  simp only [thetaContract, appendMat, lastMul, firstMul, glueRegroup, Matrix.of_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Prod.mk.injEq, ite_and, mul_ite, ite_mul, mul_one, one_mul,
    mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  rcases hu : strAppendEquiv (S₀ ++ [b]) (b' :: S₁) y with ⟨u₁, u₂⟩
  simp only [Prod.mk.injEq, ite_and]
  by_cases h1 : u₁ = x <;> by_cases h2 : u₂ = y' <;> simp [h1, h2] <;> aesop

/-- **The contraction of the gluing map is a natural map of carriers.** -/
theorem thetaContract_hom :
    Carrier.Hom (glueCarrier M S₀ b b' S₁) ((KK).strCarrier ((S₀ ++ [b]) ++ (b' :: S₁)))
      (thetaContract (q := q) S₀ b b' S₁) := by
  rw [thetaContract_eq]
  exact (glueRegroup_hom M S₀ b b' S₁).comp
    (((lastMul_hom M b S₀).kron (firstMul_hom M b' S₁)).comp (appendMat_hom (KK) (S₀ ++ [b]) (b' :: S₁)))

/-- **(35a), the contraction**: `Q_{S S'} d = d R`. -/
theorem glue_returning_d :
    returning (KK) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) ((S₀ ++ [b]) ++ (b' :: S₁)) *
        glueD M k S₀ b b' S₁ = glueD M k S₀ b b' S₁ * glueR M k r S₀ b b' S₁ := by
  have hR := adjRight_carrierHom (listR k) (glueCarrier M S₀ b b' S₁)
    ((KK).strCarrier ((S₀ ++ [b]) ++ (b' :: S₁))) _ (thetaContract_hom M S₀ b b' S₁)
    (placeOne (OF) (listR k) r charts.right.referenceClass)
  have hL : adjLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) *
        ((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ thetaContract (q := q) S₀ b b' S₁) =
      ((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ thetaContract (q := q) S₀ b b' S₁) *
        adjLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) := by
    simp only [adjLeft, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  change adjLeft (OF) (listR k) _ * adjRight (OF) (listR k) _ _ * glueD M k S₀ b b' S₁ =
    glueD M k S₀ b b' S₁ * (adjLeft (OF) (listR k) _ * adjRight (OF) (listR k) _ _)
  rw [glueD, Matrix.mul_assoc, ← hR, ← Matrix.mul_assoc, hL, Matrix.mul_assoc]

end Corner

end SymPlGH.Paper.Section15Steps
