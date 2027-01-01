module

public import SymPlGH.Paper.Section15StepsStringPassagesProofGlueLaws
public import SymPlGH.Paper.Section15StepsStringPassagesProofContract
public import SymPlGH.Paper.Section15StepsStringPassagesProofGlueCuts

/-!
# Section 15.11, Lemma 15.38 (7g): the cuts pass the concatenations

For a central idempotent `p` of the list algebra, the cuts `l(p) r(p)` of two factors pass the concatenation:
`ε (l(p) r(p) ⊗ l(p) r(p)) = l(p) r_X(p) r_{X Y}(p) ε`, the cut `r_X(p)` now at the junction
(`concatGen_cut`). Applied twice this gives `C P = R F G C` for the gluing map, and with `Q d = d R` the form
`Θ = d R F G C` (part of (35a)).

* `junctionGen_idem`, `junctionGen_comm_adjRight`, `concatGen_mul_left_comm`: the junction cut is a projection,
  commutes with the right actions of the whole, and passes the concatenation with a further factor.
* `concatGen_cut`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) {X Y : Type} [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] (Pc : F.Carrier X) (Qc : F.Carrier Y) (p : F.Tup sort → ℂ)

local notation "G" => F.Tup sort

theorem junctionGen_idem (hp : F.frameProd sort p p = p) :
    junctionGen sort Pc (Y := Y) p * junctionGen sort Pc (Y := Y) p = junctionGen sort Pc (Y := Y) p := by
  simp only [junctionGen]
  rw [Matrix.submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul, ← adjRight_mul, hp]

/-- **The cut at the junction commutes with the right actions of the whole.** -/
theorem junctionGen_comm_adjRight (hc : ∀ η, F.frameProd sort p η = F.frameProd sort η p) (η : G → ℂ) :
    junctionGen sort Pc (Y := Y) p * adjRight F sort (Pc.tensor Qc) η =
      adjRight F sort (Pc.tensor Qc) η * junctionGen sort Pc (Y := Y) p := by
  have co := concatGen_coisometry sort Pc (Y := Y)
  have hj := concatGen_junction (sort := sort) (Pc := Pc) (Y := Y) p hc
  have hr := concatGen_adjRight (sort := sort) (Pc := Pc) Qc η
  have key : junctionGen sort Pc (Y := Y) p * adjRight F sort (Pc.tensor Qc) η * concatGen sort Pc (Y := Y) =
      adjRight F sort (Pc.tensor Qc) η * junctionGen sort Pc (Y := Y) p * concatGen sort Pc (Y := Y) := by
    rw [Matrix.mul_assoc, ← hr, ← Matrix.mul_assoc, hj, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc, hj, ← Matrix.mul_assoc, ← hr, Matrix.mul_assoc, ← mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul]
  calc junctionGen sort Pc (Y := Y) p * adjRight F sort (Pc.tensor Qc) η
      = junctionGen sort Pc (Y := Y) p * adjRight F sort (Pc.tensor Qc) η * concatGen sort Pc (Y := Y) *
          (concatGen sort Pc (Y := Y))ᴴ := by rw [Matrix.mul_assoc _ (concatGen _ _), co, Matrix.mul_one]
    _ = _ := by rw [key, Matrix.mul_assoc _ (concatGen _ _), co, Matrix.mul_one]

/-- **A map commuting with the right actions passes the concatenation with a further factor.** -/
theorem concatGen_mul_left_comm (A : Matrix (G × X) (G × X) ℂ)
    (hA : ∀ η, adjRight F sort Pc η * A = A * adjRight F sort Pc η) :
    concatGen sort Pc (Y := Y) * (A ⊗ₖ (1 : Matrix (G × Y) (G × Y) ℂ)) =
      (A ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (genSplit sort) (genSplit sort) * concatGen sort Pc (Y := Y) := by
  rw [concatGen_submatrix_mul, submatrix_mul_concatGen, concatSplitGen_mul_left, mul_concatSplitGen_left]
  congr 1
  ext p r
  simp only [Matrix.of_apply]
  rw [hA]

/-- **The cuts of the two factors pass the concatenation**: `ε (l(p) r(p) ⊗ l(p) r(p)) = l(p) r_X(p) r_{XY}(p) ε`. -/
theorem concatGen_cut (hc : ∀ η, F.frameProd sort p η = F.frameProd sort η p) (hp : F.frameProd sort p p = p) :
    concatGen sort Pc (Y := Y) * (returnProj F sort Pc p ⊗ₖ returnProj F sort Qc p) =
      adjLeft (Y := X × Y) F sort p * junctionGen sort Pc (Y := Y) p * adjRight F sort (Pc.tensor Qc) p *
        concatGen sort Pc (Y := Y) := by
  have e : returnProj F sort Pc p ⊗ₖ returnProj F sort Qc p =
      (adjLeft (Y := X) F sort p ⊗ₖ (1 : Matrix (G × Y) (G × Y) ℂ)) *
        (adjRight F sort Pc p ⊗ₖ (1 : Matrix (G × Y) (G × Y) ℂ)) *
        ((1 : Matrix (G × X) (G × X) ℂ) ⊗ₖ adjLeft (Y := Y) F sort p) *
        ((1 : Matrix (G × X) (G × X) ℂ) ⊗ₖ adjRight F sort Qc p) := by
    simp only [returnProj, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hj := concatGen_junction (sort := sort) (Pc := Pc) (Y := Y) p hc
  have hb := concatGen_balance (sort := sort) (Pc := Pc) (Y := Y) p
  have hl := concatGen_adjLeft (sort := sort) (Pc := Pc) (Y := Y) p
  have hr := concatGen_adjRight (sort := sort) (Pc := Pc) Qc p
  rw [e]
  simp only [← Matrix.mul_assoc]
  rw [hl, Matrix.mul_assoc _ (concatGen _ _), ← hj, ← Matrix.mul_assoc, Matrix.mul_assoc _ (concatGen _ _), hb,
    ← hj, ← Matrix.mul_assoc, Matrix.mul_assoc _ (concatGen _ _), hr, ← Matrix.mul_assoc,
    Matrix.mul_assoc (adjLeft _ _ _) (junctionGen _ _ _), junctionGen_idem sort Pc p hp]

end Generic

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)
  (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "XX" => strType q (S₀ ++ [b])
local notation "YY" => strType q (b' :: S₁)
local notation "JJ" => Fin q × Fin q

theorem glueF_eq_junction :
    glueF M k r S₀ b b' S₁ =
      (junctionGen (listR k) ((shoreKindCharts M).strCarrier (S₀ ++ [b])) (Y := JJ)
          (placeOne (OF) (listR k) r charts.right.referenceClass) ⊗ₖ (1 : Matrix YY YY ℂ)).submatrix
        (genSplit (listR k)) (genSplit (listR k)) := by
  ext ⟨t, ⟨x, j⟩, y⟩ ⟨t', ⟨x', j'⟩, y'⟩
  simp only [glueF, junctionGen, genSplit, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Equiv.prodAssoc_symm_apply]
  try ring

theorem glueG_eq_junction :
    glueG M k r S₀ b b' S₁ =
      junctionGen (listR k) (glueCarrierXJ M S₀ b) (Y := YY) (placeOne (OF) (listR k) r charts.right.referenceClass) := by
  ext ⟨t, xj, y⟩ ⟨t', xj', y'⟩
  simp only [glueG, junctionGen, genSplit, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Equiv.prodAssoc_symm_apply]

/-- **(35a), the cuts**: `C P = R F G C`. -/
theorem glue_cuts :
    glueConcat M k S₀ b b' S₁ * glueSourceCut M k r S₀ b b' S₁ =
      glueR M k r S₀ b b' S₁ * glueF M k r S₀ b b' S₁ * glueG M k r S₀ b b' S₁ * glueConcat M k S₀ b b' S₁ := by
  set p := placeOne (OF) (listR k) r charts.right.referenceClass with hpdef
  have hc := pR_central M k r
  have hp := pR_idem M k r
  set PX := (shoreKindCharts M).strCarrier (S₀ ++ [b]) with hPX
  set PY := (shoreKindCharts M).strCarrier (b' :: S₁) with hPY
  set PXJ := glueCarrierXJ M S₀ b with hPXJ
  have cut1 := concatGen_cut (listR k) PX (M.AL.tensor M.AL) p hc hp
  have cut2 := concatGen_cut (listR k) PXJ PY p hc hp
  have jc1 := junctionGen_comm_adjRight (listR k) PX (M.AL.tensor M.AL) p hc
  have jc2 := junctionGen_comm_adjRight (listR k) PXJ PY p hc p
  have mlc := concatGen_mul_left_comm (listR k) PXJ (Y := YY) (junctionGen (listR k) PX (Y := JJ) p)
    (fun η => (jc1 η).symm)
  have hFG := glueF_glueG M k r S₀ b b' S₁
  have e1 : glueConcat M k S₀ b b' S₁ * glueSourceCut M k r S₀ b b' S₁ =
      concatGen (listR k) PXJ (Y := YY) *
        ((returnProj (OF) (listR k) PXJ p ⊗ₖ returnProj (OF) (listR k) PY p) *
          (junctionGen (listR k) PX (Y := JJ) p ⊗ₖ (1 : Matrix (ListTup M k × YY) (ListTup M k × YY) ℂ))) *
        (concatGen (listR k) PX (Y := JJ) ⊗ₖ (1 : Matrix (ListTup M k × YY) (ListTup M k × YY) ℂ)) := by
    have hlJr : adjLeft (Y := XX × JJ) (OF) (listR k) p * junctionGen (listR k) PX (Y := JJ) p *
        adjRight (OF) (listR k) (PX.tensor (M.AL.tensor M.AL)) p =
        returnProj (OF) (listR k) PXJ p * junctionGen (listR k) PX (Y := JJ) p := by
      rw [returnProj, Matrix.mul_assoc, Matrix.mul_assoc, jc1 p]
    rw [glueConcat_eq, glueSourceCut, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
    change concatGen (listR k) PXJ (Y := YY) * ((concatGen (listR k) PX (Y := JJ) *
      (returnProj (OF) (listR k) PX p ⊗ₖ returnProj (OF) (listR k) (M.AL.tensor M.AL) p)) ⊗ₖ
        returnProj (OF) (listR k) PY p) = _
    rw [cut1, hlJr]
    conv_rhs => rw [Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
  rw [e1, ← Matrix.mul_assoc, cut2, Matrix.mul_assoc _ (concatGen _ _), mlc, ← glueF_eq_junction M k r S₀ b b' S₁,
    ← glueG_eq_junction M k r S₀ b b' S₁]
  have hG : glueG M k r S₀ b b' S₁ * adjRight (OF) (listR k) (PXJ.tensor PY) p =
      adjRight (OF) (listR k) (PXJ.tensor PY) p * glueG M k r S₀ b b' S₁ := by
    rw [glueG_eq_junction]; exact jc2
  rw [glueConcat_eq, glueR, returnProj]
  calc adjLeft (Y := (XX × JJ) × YY) (OF) (listR k) p * glueG M k r S₀ b b' S₁ *
        adjRight (OF) (listR k) (PXJ.tensor PY) p *
        (glueF M k r S₀ b b' S₁ * concatGen (listR k) PXJ (Y := YY)) *
        (concatGen (listR k) PX (Y := JJ) ⊗ₖ (1 : Matrix (ListTup M k × YY) (ListTup M k × YY) ℂ))
      = adjLeft (Y := (XX × JJ) × YY) (OF) (listR k) p * adjRight (OF) (listR k) (PXJ.tensor PY) p *
          (glueG M k r S₀ b b' S₁ * glueF M k r S₀ b b' S₁) * concatGen (listR k) PXJ (Y := YY) *
          (concatGen (listR k) PX (Y := JJ) ⊗ₖ (1 : Matrix (ListTup M k × YY) (ListTup M k × YY) ℂ)) := by
        rw [Matrix.mul_assoc (adjLeft _ _ _) (glueG _ _ _ _ _ _ _), hG]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← hFG]; simp only [Matrix.mul_assoc]; rfl

/-- **(35a), the form of the gluing map**: `Θ = d R F G C`. -/
theorem gluing_eq :
    gluing M k r S₀ b b' S₁ =
      glueD M k S₀ b b' S₁ * glueR M k r S₀ b b' S₁ * glueF M k r S₀ b b' S₁ * glueG M k r S₀ b b' S₁ *
        glueConcat M k S₀ b b' S₁ := by
  have hR : glueR M k r S₀ b b' S₁ * glueR M k r S₀ b b' S₁ = glueR M k r S₀ b b' S₁ := by
    unfold glueR returnProj
    have hp := pR_idem M k r
    calc adjLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) *
          adjRight (OF) (listR k) (glueCarrier M S₀ b b' S₁) (placeOne (OF) (listR k) r charts.right.referenceClass) *
          (adjLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) *
            adjRight (OF) (listR k) (glueCarrier M S₀ b b' S₁) (placeOne (OF) (listR k) r charts.right.referenceClass))
        = adjLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) *
            (adjRight (OF) (listR k) (glueCarrier M S₀ b b' S₁) (placeOne (OF) (listR k) r charts.right.referenceClass) *
              adjLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass)) *
            adjRight (OF) (listR k) (glueCarrier M S₀ b b' S₁) (placeOne (OF) (listR k) r charts.right.referenceClass) := by
          simp only [Matrix.mul_assoc]
      _ = adjLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) *
            (adjLeft (OF) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass) *
              adjRight (OF) (listR k) (glueCarrier M S₀ b b' S₁) (placeOne (OF) (listR k) r charts.right.referenceClass)) *
            adjRight (OF) (listR k) (glueCarrier M S₀ b b' S₁) (placeOne (OF) (listR k) r charts.right.referenceClass) := by
          rw [adjLeft_adjRight_comm]
      _ = adjLeft (OF) (listR k) ((OF).frameProd (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass)
              (placeOne (OF) (listR k) r charts.right.referenceClass)) *
            adjRight (OF) (listR k) (glueCarrier M S₀ b b' S₁) ((OF).frameProd (listR k)
              (placeOne (OF) (listR k) r charts.right.referenceClass)
              (placeOne (OF) (listR k) r charts.right.referenceClass)) := by
          rw [adjLeft_mul, adjRight_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hp]
  calc gluing M k r S₀ b b' S₁
      = returning (shoreKindCharts M) (listR k) (placeOne (OF) (listR k) r charts.right.referenceClass)
          ((S₀ ++ [b]) ++ (b' :: S₁)) * glueD M k S₀ b b' S₁ *
          (glueConcat M k S₀ b b' S₁ * glueSourceCut M k r S₀ b b' S₁) := by
        simp only [gluing, glueD, glueConcat, glueSourceCut]
        erw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
        simp only [returning, returnProj, Matrix.mul_assoc]
    _ = _ := by
        rw [glue_returning_d, glue_cuts]
        simp only [← Matrix.mul_assoc]
        rw [Matrix.mul_assoc (glueD _ _ _ _ _ _) (glueR _ _ _ _ _ _ _), hR]

/-- **(35a)**: the five identities of the pieces of the gluing map. -/
theorem glue35a (hk : 0 < k) : Glue35a M k r S₀ b b' S₁ :=
  ⟨glueConcat_coiso M k S₀ b b' S₁, glue_cuts M k r S₀ b b' S₁, glueConcat_gram M k S₀ b b' S₁ hk,
    glue_returning_d M k r S₀ b b' S₁, gluing_eq M k r S₀ b b' S₁⟩

end Corner

end SymPlGH.Paper.Section15Steps
