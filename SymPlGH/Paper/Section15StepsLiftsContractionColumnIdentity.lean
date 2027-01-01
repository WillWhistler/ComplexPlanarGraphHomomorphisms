module

public import SymPlGH.Paper.Section15StepsLiftsContractionColumnMiddle

/-!
# Section 15.11, Lemma 15.42 (8a) on the other side: the contraction identity (15.contraction)

For nonempty mirror strings `S = S₀ b` and `S' = b' S₁` the contraction `ε_{S,S'}` read through the gluing maps
`Θ_{S,Vᵛ} = gluingC S₀ b false []` and `Θ_{V,S'} = gluingFront b' S₁` is the gluing map `Θ_{S,S'}` after the middle
map `Φ` of the transfer wire: `ε (Θ_{S,Vᵛ} ⊗ Θ_{V,S'}) = Θ_{S,S'} (1 ⊗ Φ ⊗ 1)`, the factors regrouped.

* `gluingFront`, `gluingFront_normal`: `Θ_{V,S'}` in the coordinates of `V S'`;
* `midRegroup`, `midMap`, `midMap_tv`: `1 ⊗ Φ ⊗ 1` after the regrouping;
* `firstProd_adjLeft`: the left action passes the multiplication of the first letter;
* `eq_of_contractionTests`: matrices agreeing on the tensor vectors through `ε_A` agree;
* `capConcat_gluing`: **the contraction identity**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps.Corner

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "KK" => mirrorKindCharts M
local notation "εA" => concatGen (listL k) M.AR (Y := Fin q)
local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass
local notation "tv" => Evaluation.Frames.tensorVec

/-- **The gluing map `Θ_{V,S'}`** in the coordinates of the string `V S'`. -/
def gluingFront (b' : Bool) (S₁ : List Bool) :
    Matrix (ListTupC M k × strType q (true :: b' :: S₁))
      (((ListTupC M k × strType q [true]) × (ListTupC M k × (Fin q × Fin q))) × (ListTupC M k × strType q (b' :: S₁))) ℂ :=
  gluingC M k r [] true b' S₁

theorem gluingFront_normal (b' : Bool) (S₁ : List Bool) (u : ListTupC M k × strType q [true] → ℂ)
    (z₁ z₂ : ListTupC M k × Fin q → ℂ) (v : ListTupC M k × strType q (b' :: S₁) → ℂ) :
    gluingFront M k r b' S₁ *ᵥ tv (tv u (εA *ᵥ tv z₁ z₂)) v =
      returning (KK) (listL k) pR (true :: b' :: S₁) *ᵥ
        (strConcat (KK) (listL k) [true] (b' :: S₁) *ᵥ tv
          (lastProdColumn M k [] true (returning (KK) (listL k) pR [true] *ᵥ u) (adjLeft (OF) (listL k) pR *ᵥ z₁))
          (firstProdColumn M k b' S₁ (adjRight (OF) (listL k) M.AR pR *ᵥ z₂) (returning (KK) (listL k) pR (b' :: S₁) *ᵥ v))) :=
  gluing_normalColumn M k r [] true b' S₁ u z₁ z₂ v

/-- **The left action of `𝒩` passes the multiplication of the first letter.** -/
theorem firstProd_adjLeft (b' : Bool) (S₁ : List Bool) (η : ListTupC M k → ℂ) (z : ListTupC M k × Fin q → ℂ)
    (v : ListTupC M k × strType q (b' :: S₁) → ℂ) :
    firstProdColumn M k b' S₁ (adjLeft (OF) (listL k) η *ᵥ z) v =
      adjLeft (OF) (listL k) η *ᵥ firstProdColumn M k b' S₁ z v := by
  have hl := concatGen_adjLeft (sort := listL k) (Pc := M.AR) (Y := strType q (b' :: S₁)) η
  have hk : adjLeft (Y := strType q (b' :: S₁)) (OF) (listL k) η *
      ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ firstMul (q := q) b' S₁) =
      ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ firstMul (q := q) b' S₁) *
        adjLeft (Y := Fin q × strType q (b' :: S₁)) (OF) (listL k) η := by
    rw [adjLeft, adjLeft, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  rw [firstProdColumn, firstProdColumn]
  have e1 : concatGen (listL k) M.AR (Y := strType q (b' :: S₁)) *ᵥ tv (adjLeft (OF) (listL k) η *ᵥ z) v =
      adjLeft (OF) (listL k) η *ᵥ (concatGen (listL k) M.AR (Y := strType q (b' :: S₁)) *ᵥ tv z v) := by
    rw [show tv (adjLeft (OF) (listL k) η *ᵥ z) v =
        (adjLeft (Y := Fin q) (OF) (listL k) η ⊗ₖ (1 : Matrix (ListTupC M k × strType q (b' :: S₁)) _ ℂ)) *ᵥ tv z v by
      rw [kronecker_mulVec_tensorVec', Matrix.one_mulVec], Matrix.mulVec_mulVec, hl, ← Matrix.mulVec_mulVec]
  rw [e1, Matrix.mulVec_mulVec, ← hk, ← Matrix.mulVec_mulVec]

section Mid

variable (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool)

/-- The regrouping of the source of the two gluing maps beside `Vᵛ` and `V`, the middle in front of `S'`. -/
def midRegroup :
    Matrix (((ListTupC M k × strType q (S₀ ++ [b])) × ((ListTupC M k × (Fin q × Fin q)) ×
        ((ListTupC M k × strType q [false]) × ((ListTupC M k × strType q [true]) × (ListTupC M k × (Fin q × Fin q)))))) ×
        (ListTupC M k × strType q (b' :: S₁)))
      ((((ListTupC M k × strType q (S₀ ++ [b])) × (ListTupC M k × (Fin q × Fin q))) × (ListTupC M k × strType q [false])) ×
        (((ListTupC M k × strType q [true]) × (ListTupC M k × (Fin q × Fin q))) × (ListTupC M k × strType q (b' :: S₁)))) ℂ :=
  Matrix.of fun a w => if a = ((w.1.1.1, (w.1.1.2, (w.1.2, (w.2.1.1, w.2.1.2)))), w.2.2) then 1 else 0

/-- **`1 ⊗ Φ ⊗ 1` after the regrouping.** -/
def midMap :
    Matrix (((ListTupC M k × strType q (S₀ ++ [b])) × (ListTupC M k × (Fin q × Fin q))) × (ListTupC M k × strType q (b' :: S₁)))
      ((((ListTupC M k × strType q (S₀ ++ [b])) × (ListTupC M k × (Fin q × Fin q))) × (ListTupC M k × strType q [false])) ×
        (((ListTupC M k × strType q [true]) × (ListTupC M k × (Fin q × Fin q))) × (ListTupC M k × strType q (b' :: S₁)))) ℂ :=
  (((1 : Matrix (ListTupC M k × strType q (S₀ ++ [b])) _ ℂ) ⊗ₖ middleMap M k r) ⊗ₖ
    (1 : Matrix (ListTupC M k × strType q (b' :: S₁)) _ ℂ)) * midRegroup M k S₀ b b' S₁

theorem midRegroup_tv (u : ListTupC M k × strType q (S₀ ++ [b]) → ℂ) (x₁ x₂ : ListTupC M k × (Fin q × Fin q) → ℂ)
    (yb : ListTupC M k × strType q [false] → ℂ) (y : ListTupC M k × strType q [true] → ℂ)
    (v : ListTupC M k × strType q (b' :: S₁) → ℂ) :
    midRegroup M k S₀ b b' S₁ *ᵥ tv (tv (tv u x₁) yb) (tv (tv y x₂) v) =
      tv (tv u (tv x₁ (tv yb (tv y x₂)))) v := by
  funext ⟨⟨a₁, ⟨a₂, ⟨a₃, ⟨a₄, a₅⟩⟩⟩⟩, a₆⟩
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ((((a₁, a₂), a₃)), ((a₄, a₅), a₆))]
  · simp [midRegroup, Evaluation.Frames.tensorVec]; ring
  · intro w _ hw
    simp only [midRegroup, Matrix.of_apply]
    rw [if_neg]
    · simp
    · intro h
      apply hw
      obtain ⟨⟨⟨w₁, w₂⟩, w₃⟩, ⟨⟨w₄, w₅⟩, w₆⟩⟩ := w
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := h
      subst h1 h2 h3 h4 h5 h6
      rfl
  · simp

theorem midMap_tv (u : ListTupC M k × strType q (S₀ ++ [b]) → ℂ) (x₁ x₂ : ListTupC M k × (Fin q × Fin q) → ℂ)
    (yb : ListTupC M k × strType q [false] → ℂ) (y : ListTupC M k × strType q [true] → ℂ)
    (v : ListTupC M k × strType q (b' :: S₁) → ℂ) :
    midMap M k r S₀ b b' S₁ *ᵥ tv (tv (tv u x₁) yb) (tv (tv y x₂) v) =
      tv (tv u (middleMap M k r *ᵥ tv x₁ (tv yb (tv y x₂)))) v := by
  rw [midMap, ← Matrix.mulVec_mulVec, midRegroup_tv, kronecker_mulVec_tensorVec', kronecker_mulVec_tensorVec',
    Matrix.one_mulVec, Matrix.one_mulVec]

end Mid

section Tests

variable {Tt A₁ B₁ C₁ A₂ B₂ C₂ K₁ K₂ : Type} [Fintype Tt] [DecidableEq Tt] [Fintype A₁] [DecidableEq A₁]
  [Fintype B₁] [DecidableEq B₁] [Fintype C₁] [DecidableEq C₁] [Fintype A₂] [DecidableEq A₂] [Fintype B₂]
  [DecidableEq B₂] [Fintype C₂] [DecidableEq C₂] [Fintype K₁] [DecidableEq K₁] [Fintype K₂] [DecidableEq K₂]

/-- **Matrices agreeing on the tensor vectors through two coisometries agree.** -/
theorem eq_of_splitTests (e₁ : Matrix B₁ K₁ ℂ) (he₁ : e₁ * e₁ᴴ = 1) (e₂ : Matrix B₂ K₂ ℂ) (he₂ : e₂ * e₂ᴴ = 1)
    {A B : Matrix Tt (((A₁ × B₁) × C₁) × ((A₂ × B₂) × C₂)) ℂ}
    (h : ∀ (a₁ : A₁) (κ₁ : K₁) (c₁ : C₁) (a₂ : A₂) (κ₂ : K₂) (c₂ : C₂),
      A *ᵥ tv (tv (tv (Pi.single a₁ 1) (e₁ *ᵥ Pi.single κ₁ 1)) (Pi.single c₁ 1))
          (tv (tv (Pi.single a₂ 1) (e₂ *ᵥ Pi.single κ₂ 1)) (Pi.single c₂ 1)) =
        B *ᵥ tv (tv (tv (Pi.single a₁ 1) (e₁ *ᵥ Pi.single κ₁ 1)) (Pi.single c₁ 1))
          (tv (tv (Pi.single a₂ 1) (e₂ *ᵥ Pi.single κ₂ 1)) (Pi.single c₂ 1))) :
    A = B := by
  set Sp : Matrix (((A₁ × B₁) × C₁) × ((A₂ × B₂) × C₂)) (((A₁ × K₁) × C₁) × ((A₂ × K₂) × C₂)) ℂ :=
    (((1 : Matrix A₁ A₁ ℂ) ⊗ₖ e₁) ⊗ₖ (1 : Matrix C₁ C₁ ℂ)) ⊗ₖ (((1 : Matrix A₂ A₂ ℂ) ⊗ₖ e₂) ⊗ₖ (1 : Matrix C₂ C₂ ℂ))
    with hSp
  have hco : Sp * Spᴴ = 1 := by
    simp only [hSp, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, he₁, he₂,
      Matrix.one_kronecker_one]
  refine eq_of_mul_coiso hco (Matrix.ext_of_mulVec_single fun i => ?_)
  obtain ⟨⟨⟨a₁, κ₁⟩, c₁⟩, ⟨⟨a₂, κ₂⟩, c₂⟩⟩ := i
  simp only [single_pair_tensorVec]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hSp]
  simp only [kronecker_mulVec_tensorVec', Matrix.one_mulVec]
  exact h a₁ κ₁ c₁ a₂ κ₂ c₂

end Tests

section Identity

theorem returning_strConcat_front (S' : List Bool) (A : ListTupC M k × strType q [true] → ℂ)
    (B : ListTupC M k × strType q S' → ℂ) :
    returning (KK) (listL k) pR (true :: S') *ᵥ (strConcat (KK) (listL k) [true] S' *ᵥ tv A B) =
      strConcat (KK) (listL k) [true] S' *ᵥ tv (adjLeft (OF) (listL k) pR *ᵥ A)
        (adjRight (OF) (listL k) ((KK).strCarrier S') pR *ᵥ B) :=
  returning_strConcat_mulVecColumn M k r [true] S' A B

theorem adjLeft_lastProd_true (η : ListTupC M k → ℂ) (u : ListTupC M k × strType q [true] → ℂ)
    (z : ListTupC M k × Fin q → ℂ) :
    adjLeft (Y := strType q [true]) (OF) (listL k) η *ᵥ lastProdColumn M k [] true u z =
      lastProdColumn M k [] true (adjLeft (Y := strType q [true]) (OF) (listL k) η *ᵥ u) z :=
  adjLeft_lastProdColumn M k [] true η u z

theorem adjLeft_returning_mulVec (T : List Bool) (w : ListTupC M k × strType q T → ℂ) :
    adjLeft (Y := strType q T) (OF) (listL k) pR *ᵥ (returning (KK) (listL k) pR T *ᵥ w) =
      returning (KK) (listL k) pR T *ᵥ w := by
  rw [Matrix.mulVec_mulVec, adjLeft_returningColumn]

theorem adjRight_returning_mulVec (T : List Bool) (w : ListTupC M k × strType q T → ℂ) :
    adjRight (OF) (listL k) ((KK).strCarrier T) pR *ᵥ (returning (KK) (listL k) pR T *ᵥ w) =
      returning (KK) (listL k) pR T *ᵥ w := by
  rw [Matrix.mulVec_mulVec, adjRight_returningColumn]

variable (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool)

/-- **The contraction identity on tensor vectors**: both sides are
`ε_{S,S'}(l(p) (R u · l(p) z₁) ⊗ ⟨r(p) z₂ · R ȳ, R y · l(p) w₁⟩ (r(p) w₂ · R v))`. -/
theorem capConcat_gluing_tv (u : ListTupC M k × strType q (S₀ ++ [b]) → ℂ) (z₁ z₂ w₁ w₂ : ListTupC M k × Fin q → ℂ)
    (yb : ListTupC M k × strType q [false] → ℂ) (y : ListTupC M k × strType q [true] → ℂ)
    (v : ListTupC M k × strType q (b' :: S₁) → ℂ) :
    (capConcatTo M (KK) (listL k) pR (S₀ ++ [b]) (b' :: S₁) ((S₀ ++ [b]) ++ (b' :: S₁)) rfl *
        (gluingC M k r S₀ b false [] ⊗ₖ gluingFront M k r b' S₁)) *ᵥ
        tv (tv (tv u (εA *ᵥ tv z₁ z₂)) yb) (tv (tv y (εA *ᵥ tv w₁ w₂)) v) =
      (gluingC M k r S₀ b b' S₁ * midMap M k r S₀ b b' S₁) *ᵥ
        tv (tv (tv u (εA *ᵥ tv z₁ z₂)) yb) (tv (tv y (εA *ᵥ tv w₁ w₂)) v) := by
  set rA := adjRight (OF) (listL k) M.AR pR with hrA
  set A := lastProdColumn M k S₀ b (returning (KK) (listL k) pR (S₀ ++ [b]) *ᵥ u) (adjLeft (OF) (listL k) pR *ᵥ z₁) with hA
  set Dv := firstProdColumn M k b' S₁ (rA *ᵥ w₂) (returning (KK) (listL k) pR (b' :: S₁) *ᵥ v) with hDv
  set lam := junctionCap M k
    (firstProdColumn M k false [] (rA *ᵥ z₂) (returning (KK) (listL k) pR [false] *ᵥ yb))
    (lastProdColumn M k [] true (returning (KK) (listL k) pR [true] *ᵥ y) (adjLeft (OF) (listL k) pR *ᵥ w₁)) with hlam
  -- the left side
  have hL : (capConcatTo M (KK) (listL k) pR (S₀ ++ [b]) (b' :: S₁) ((S₀ ++ [b]) ++ (b' :: S₁)) rfl *
        (gluingC M k r S₀ b false [] ⊗ₖ gluingFront M k r b' S₁)) *ᵥ
        tv (tv (tv u (εA *ᵥ tv z₁ z₂)) yb) (tv (tv y (εA *ᵥ tv w₁ w₂)) v) =
      strConcat (KK) (listL k) (S₀ ++ [b]) (b' :: S₁) *ᵥ tv (adjLeft (OF) (listL k) pR *ᵥ A)
        (adjLeft (OF) (listL k) lam *ᵥ Dv) := by
    rw [← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec', gluing_normalColumn, gluingFront_normal, capConcatTo,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec',
      returning_returning_mulVecColumn, returning_returning_mulVecColumn, returning_strConcat_mulVecColumn,
      returning_strConcat_front, capJunction_concat, returning_strConcat_mulVecColumn,
      adjRight_firstProdColumn, adjRight_returning_mulVec, adjLeft_lastProd_true, adjLeft_returning_mulVec]
    congr 2
    · exact adjLeft_adjLeft_mulVecColumn M k r _
    · rw [Matrix.mulVec_mulVec, ← adjLeft_adjRight_comm, ← Matrix.mulVec_mulVec, adjRight_adjRight_mulVecColumn,
        adjRight_firstProdColumn, adjRight_returning_mulVec]
  -- the right side
  have h1 : midMap M k r S₀ b b' S₁ *ᵥ tv (tv (tv u (εA *ᵥ tv z₁ z₂)) yb) (tv (tv y (εA *ᵥ tv w₁ w₂)) v) =
      tv (tv u (εA *ᵥ tv (adjLeft (OF) (listL k) pR *ᵥ z₁) (adjLeft (OF) (listL k) lam *ᵥ (rA *ᵥ w₂)))) v := by
    rw [midMap_tv]
    congr 2
    exact middleMap_apply M k r z₁ z₂ w₁ w₂ yb y
  have h2 := gluing_normalColumn M k r S₀ b b' S₁ u (adjLeft (OF) (listL k) pR *ᵥ z₁)
    (adjLeft (OF) (listL k) lam *ᵥ (rA *ᵥ w₂)) v
  have hR : (gluingC M k r S₀ b b' S₁ * midMap M k r S₀ b b' S₁) *ᵥ
        tv (tv (tv u (εA *ᵥ tv z₁ z₂)) yb) (tv (tv y (εA *ᵥ tv w₁ w₂)) v) =
      strConcat (KK) (listL k) (S₀ ++ [b]) (b' :: S₁) *ᵥ tv (adjLeft (OF) (listL k) pR *ᵥ A)
        (adjLeft (OF) (listL k) lam *ᵥ Dv) := by
    have h3 : rA *ᵥ (adjLeft (OF) (listL k) lam *ᵥ (rA *ᵥ w₂)) = adjLeft (OF) (listL k) lam *ᵥ (rA *ᵥ w₂) := by
      rw [Matrix.mulVec_mulVec, ← adjLeft_adjRight_comm, ← Matrix.mulVec_mulVec, hrA, adjRight_adjRight_mulVecColumn]
    rw [← Matrix.mulVec_mulVec, h1, h2, returning_strConcat_mulVecColumn, adjLeft_adjLeft_mulVecColumn,
      adjRight_firstProdColumn, adjRight_returning_mulVec, h3, firstProd_adjLeft]
  rw [hL, hR]

/-- **The contraction identity (15.contraction)**: `ε_{S,S'} (Θ_{S,Vᵛ} ⊗ Θ_{V,S'}) = Θ_{S,S'} (1 ⊗ Φ ⊗ 1)`, the
factors regrouped, for `S = S₀ b` and `S' = b' S₁`. -/
theorem capConcat_gluing :
    capConcatTo M (KK) (listL k) pR (S₀ ++ [b]) (b' :: S₁) ((S₀ ++ [b]) ++ (b' :: S₁)) rfl *
        (gluingC M k r S₀ b false [] ⊗ₖ gluingFront M k r b' S₁) =
      gluingC M k r S₀ b b' S₁ * midMap M k r S₀ b b' S₁ := by
  refine eq_of_splitTests εA (concatGen_coisometry (listL k) M.AR) εA (concatGen_coisometry (listL k) M.AR)
    fun a₁ κ₁ c₁ a₂ κ₂ c₂ => ?_
  obtain ⟨κ, κ'⟩ := κ₁
  obtain ⟨μ, μ'⟩ := κ₂
  rw [single_pair_tensorVec κ κ', single_pair_tensorVec μ μ']
  exact capConcat_gluing_tv M k r S₀ b b' S₁ _ _ _ _ _ _ _ _

end Identity

end SymPlGH.Paper.Section15Steps.Corner
