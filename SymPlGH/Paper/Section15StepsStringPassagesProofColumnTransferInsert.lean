module

public import SymPlGH.Paper.Section15StepsStringPassagesProofTransferInsert
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnInduction

/-!
# Section 15.11, Lemma 15.39 (7g on the other side): the gluing map of mirror strings with the vector of the transfer wire

The two sides exchanged: the vector `w̃_𝒥' = l(p) r(p) (𝟙 ⊗ 𝟙 ⊗ 𝟙)` of the transfer wire `𝒥' = (A' A')^p` acts as
`q ⊗_𝒩 q`: inserted between `S^p` and `S'^p`, the gluing map of mirror strings becomes the concatenation,
`Θ_{S,S'} (x ⊗ w̃_𝒥' ⊗ x') = ε_{S,S'} (x ⊗ x')`. The function `𝟙` on the letters `A' A'` is transparent for the
passages of the coarse classes, the coordinate copy carrying it to the cup of `V_(R,-1) ⊗ V_(R,1)`.

* `AL_ones_transparentColumn`, `ALAL_ones_transparentColumn`: `𝟙` is transparent for every passage through `A'`
  and through `A' ⊗ A'`.
* `transferSeedColumn`: the vector `w̃_𝒥'` of the transfer wire.
* `gluing_transferSeed_mulVecColumn`: `Θ (x ⊗ w̃_𝒥' ⊗ x') = ε (R x ⊗ R x')`.
* `gluing_transferInsertColumn`: `Θ (1 ⊗ w̃_𝒥' ⊗ 1) = ε (R ⊗ R)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR

/-- **The function `𝟙` on the letters of `A'` is transparent** for every passage of the coarse classes through
`A'`: the coordinate copy carries it to the cup of `V_(R,-1) ⊗ V_(R,1)`. -/
theorem AL_ones_transparentColumn (s : Bool) : Transparent (M.AR.pass s) (fun _ => 1) := by
  have hHom := M.copyR1Rv_hom s
  have hmate : M.Rv.pass s = SymPlGH.Paper.StepsDualYB.mate (M.R1.pass s) := mirror_legMate M s
  have hcup := cup_transparent_mate_right (M.R1.magic s)
  have hcopy : (coordinateCopy (C := Fin q) *ᵥ fun _ => (1 : ℂ)) = fun p => SymPlGH.Paper.StepsDualYB.mateCup p () := by
    funext ⟨x, y⟩
    simp only [Matrix.mulVec, dotProduct, coordinateCopy, mul_one, SymPlGH.Paper.StepsDualYB.mateCup,
      Matrix.of_apply, Prod.mk.injEq]
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  intro a b
  have e : (passageBlock ((M.R1.tensor M.Rv).pass s) a b * coordinateCopy (C := Fin q)) *ᵥ (fun _ => (1 : ℂ)) =
      (coordinateCopy (C := Fin q) * passageBlock (M.AR.pass s) a b) *ᵥ (fun _ => (1 : ℂ)) := by rw [hHom a b]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hcopy, Carrier.tensor_pass, hmate, hcup a b, ← hcopy] at e
  funext x
  have ex := congrFun e (x, x)
  simp only [Matrix.mulVec, dotProduct, coordinateCopy, Prod.mk.injEq, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, and_self] at ex
  split_ifs with h
  · have hc : ∑ x_1, coordinateCopy (C := Fin q) (x, x) x_1 = 1 := by
      rw [Finset.sum_eq_single x] <;> simp [coordinateCopy]; intro y hy h'; exact hy h'.symm
    subst h
    simpa [Matrix.mulVec, dotProduct, hc] using ex.symm
  · simpa [h, Matrix.mulVec, dotProduct] using ex.symm

theorem ALAL_ones_transparentColumn (s : Bool) : Transparent ((M.AR.tensor M.AR).pass s) (fun _ => 1) := by
  have h := transparent_successiveCarrier (AL_ones_transparentColumn M s) (AL_ones_transparentColumn M s)
  rw [Carrier.tensor_pass]
  simpa only [mul_one] using h

variable (k : ℕ) (r : Fin k) (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool)

local notation "XX" => strType q (S₀ ++ [b])
local notation "YY" => strType q (b' :: S₁)
local notation "JJ" => Fin q × Fin q
local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass

/-- **The vector `w̃_𝒥 = l(p) r(p) (𝟙 ⊗ 𝟙 ⊗ 𝟙)` of the transfer wire.** -/
abbrev transferSeedColumn : ListTupC M k × JJ → ℂ := transferProjC M k r *ᵥ fun _ => 1

theorem adjRight_returningColumn (T : List Bool) :
    adjRight (OF) (listL k) ((mirrorKindCharts M).strCarrier T) pR *
        returning (mirrorKindCharts M) (listL k) pR T = returning (mirrorKindCharts M) (listL k) pR T := by
  unfold returning returnProj
  rw [← Matrix.mul_assoc, ← adjLeft_adjRight_comm, Matrix.mul_assoc, ← adjRight_mul, pR_idemColumn M k r]

theorem adjLeft_returningColumn (T : List Bool) :
    adjLeft (Y := strType q T) (OF) (listL k) pR * returning (mirrorKindCharts M) (listL k) pR T =
      returning (mirrorKindCharts M) (listL k) pR T := by
  unfold returning returnProj
  rw [← Matrix.mul_assoc, ← adjLeft_mul, pR_idemColumn M k r]

/-- **The cuts of a concatenation of strings returning to the place**: `R_{S S'} ε (R_S ⊗ R_{S'}) = ε (R_S ⊗ R_{S'})`. -/
theorem returning_strConcatColumn (S S' : List Bool) :
    returning (mirrorKindCharts M) (listL k) pR (S ++ S') * strConcat (mirrorKindCharts M) (listL k) S S' *
        (returning (mirrorKindCharts M) (listL k) pR S ⊗ₖ returning (mirrorKindCharts M) (listL k) pR S') =
      strConcat (mirrorKindCharts M) (listL k) S S' *
        (returning (mirrorKindCharts M) (listL k) pR S ⊗ₖ returning (mirrorKindCharts M) (listL k) pR S') := by
  have hL := strConcat_adjLeft (K := mirrorKindCharts M) (sort := listL k) S S' pR
  have hR := strConcat_adjRight (mirrorKindCharts M) (listL k) S S' pR
  have hT : returning (mirrorKindCharts M) (listL k) pR (S ++ S') =
      adjLeft (OF) (listL k) pR * adjRight (OF) (listL k) ((mirrorKindCharts M).strCarrier (S ++ S')) pR := rfl
  rw [hT]
  calc adjLeft (OF) (listL k) pR * adjRight (OF) (listL k) ((mirrorKindCharts M).strCarrier (S ++ S')) pR *
        strConcat (mirrorKindCharts M) (listL k) S S' *
        (returning (mirrorKindCharts M) (listL k) pR S ⊗ₖ returning (mirrorKindCharts M) (listL k) pR S')
      = adjLeft (OF) (listL k) pR * (adjRight (OF) (listL k) ((mirrorKindCharts M).strCarrier (S ++ S')) pR *
          strConcat (mirrorKindCharts M) (listL k) S S') *
          (returning (mirrorKindCharts M) (listL k) pR S ⊗ₖ returning (mirrorKindCharts M) (listL k) pR S') := by
        rw [Matrix.mul_assoc (adjLeft _ _ _)]
    _ = (adjLeft (OF) (listL k) pR * strConcat (mirrorKindCharts M) (listL k) S S') *
          ((1 : Matrix _ _ ℂ) ⊗ₖ adjRight (OF) (listL k) ((mirrorKindCharts M).strCarrier S') pR) *
          (returning (mirrorKindCharts M) (listL k) pR S ⊗ₖ returning (mirrorKindCharts M) (listL k) pR S') := by
        rw [← hR]; simp only [Matrix.mul_assoc]
    _ = strConcat (mirrorKindCharts M) (listL k) S S' * ((adjLeft (OF) (listL k) pR ⊗ₖ (1 : Matrix _ _ ℂ)) *
          ((1 : Matrix _ _ ℂ) ⊗ₖ adjRight (OF) (listL k) ((mirrorKindCharts M).strCarrier S') pR) *
          (returning (mirrorKindCharts M) (listL k) pR S ⊗ₖ returning (mirrorKindCharts M) (listL k) pR S')) := by
        rw [← hL]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, adjLeft_returningColumn,
          adjRight_returningColumn]

theorem concat1_transferSeedColumn (u : ListTupC M k × XX → ℂ) :
    concatGen (listL k) ((mirrorKindCharts M).strCarrier (S₀ ++ [b])) (Y := JJ) *ᵥ
        Evaluation.Frames.tensorVec (returning (mirrorKindCharts M) (listL k) pR (S₀ ++ [b]) *ᵥ u)
          (transferSeedColumn M k r) =
      ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ onesIns (X := XX) (J := JJ)) *ᵥ
        (returning (mirrorKindCharts M) (listL k) pR (S₀ ++ [b]) *ᵥ u) := by
  set PX := (mirrorKindCharts M).strCarrier (S₀ ++ [b])
  set u' := returning (mirrorKindCharts M) (listL k) pR (S₀ ++ [b]) *ᵥ u with hu'
  have hHom := onesIns_hom PX (M.AR.tensor M.AR) (ALAL_ones_transparentColumn M)
  have hc := adjRight_carrierHom (listL k) PX (PX.tensor (M.AR.tensor M.AR)) _ hHom pR
  have hbal := concatGen_balance (sort := listL k) (Pc := PX) (Y := JJ) pR
  have hadj := concatGen_adjRight (sort := listL k) (Pc := PX) (Y := JJ) (M.AR.tensor M.AR) pR
  have hr : adjRight (OF) (listL k) PX pR *ᵥ u' = u' := by
    rw [hu', Matrix.mulVec_mulVec, adjRight_returningColumn]
  set C1 := concatGen (listL k) PX (Y := JJ)
  set L := adjLeft (Y := JJ) (OF) (listL k) pR
  set R := adjRight (OF) (listL k) (M.AR.tensor M.AR) pR
  set o := (1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ onesIns (X := XX) (J := JJ)
  have hw : transferSeedColumn M k r = L *ᵥ (R *ᵥ fun _ => 1) := by
    rw [transferSeedColumn, Matrix.mulVec_mulVec]; rfl
  have k1 : ∀ (A : Matrix (ListTupC M k × JJ) (ListTupC M k × JJ) ℂ) (y : ListTupC M k × JJ → ℂ),
      Evaluation.Frames.tensorVec u' (A *ᵥ y) =
        ((1 : Matrix (ListTupC M k × XX) (ListTupC M k × XX) ℂ) ⊗ₖ A) *ᵥ Evaluation.Frames.tensorVec u' y := by
    intro A y; rw [kronecker_mulVec_tensorVec', Matrix.one_mulVec]
  calc C1 *ᵥ Evaluation.Frames.tensorVec u' (transferSeedColumn M k r)
      = (C1 * ((1 : Matrix (ListTupC M k × XX) (ListTupC M k × XX) ℂ) ⊗ₖ L)) *ᵥ
          Evaluation.Frames.tensorVec u' (R *ᵥ fun _ => 1) := by
        rw [hw, k1, Matrix.mulVec_mulVec]
    _ = C1 *ᵥ ((adjRight (OF) (listL k) PX pR ⊗ₖ (1 : Matrix (ListTupC M k × JJ) (ListTupC M k × JJ) ℂ)) *ᵥ
          Evaluation.Frames.tensorVec u' (R *ᵥ fun _ => 1)) := by
        rw [hbal, Matrix.mulVec_mulVec]
    _ = (C1 * ((1 : Matrix (ListTupC M k × XX) (ListTupC M k × XX) ℂ) ⊗ₖ R)) *ᵥ
          Evaluation.Frames.tensorVec u' (fun _ => 1) := by
        rw [kronecker_mulVec_tensorVec', Matrix.one_mulVec, hr, k1, Matrix.mulVec_mulVec]
    _ = adjRight (OF) (listL k) (PX.tensor (M.AR.tensor M.AR)) pR *ᵥ (o *ᵥ u') := by
        rw [hadj, ← Matrix.mulVec_mulVec, concatGen_unit_mulVec]
    _ = o *ᵥ u' := by
        rw [Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec, hr]

/-- **`Θ_{S,S'} (x ⊗ w̃_𝒥 ⊗ x') = ε_{S,S'} (R x ⊗ R x')`**: the vector of the transfer wire acts as
`q ⊗_𝒩 q` (Lemma 15.39, the junction). -/
theorem gluing_transferSeed_mulVecColumn (u : ListTupC M k × XX → ℂ) (v : ListTupC M k × YY → ℂ) :
    gluingC M k r S₀ b b' S₁ *ᵥ
        Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec u (transferSeedColumn M k r)) v =
      strConcat (mirrorKindCharts M) (listL k) (S₀ ++ [b]) (b' :: S₁) *ᵥ
        Evaluation.Frames.tensorVec (returning (mirrorKindCharts M) (listL k) pR (S₀ ++ [b]) *ᵥ u)
          (returning (mirrorKindCharts M) (listL k) pR (b' :: S₁) *ᵥ v) := by
  set PX := (mirrorKindCharts M).strCarrier (S₀ ++ [b])
  set RX := returning (mirrorKindCharts M) (listL k) pR (S₀ ++ [b])
  set RY := returning (mirrorKindCharts M) (listL k) pR (b' :: S₁)
  have hHom := onesIns_hom PX (M.AR.tensor M.AR) (ALAL_ones_transparentColumn M)
  have hJ : transferProjC M k r *ᵥ transferSeedColumn M k r = transferSeedColumn M k r := by
    rw [transferSeedColumn, Matrix.mulVec_mulVec, transferProj_idemC]
  have hP : glueSourceCutColumn M k r S₀ b b' S₁ *ᵥ
      Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec u (transferSeedColumn M k r)) v =
      Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec (RX *ᵥ u) (transferSeedColumn M k r)) (RY *ᵥ v) := by
    rw [glueSourceCutColumn, kronecker_mulVec_tensorVec', kronecker_mulVec_tensorVec', hJ]
  have hD : glueDColumn M k S₀ b b' S₁ *
      ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ (onesIns (X := XX) (J := JJ) ⊗ₖ (1 : Matrix YY YY ℂ))) =
      (1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ appendRelabel (q := q) (S₀ ++ [b]) (b' :: S₁) := by
    rw [glueDColumn, ← mul_kronecker_mul, Matrix.one_mul, thetaContract_onesIns]
  have hR := returning_strConcatColumn M k r (S₀ ++ [b]) (b' :: S₁)
  set Rt := returning (mirrorKindCharts M) (listL k) pR ((S₀ ++ [b]) ++ (b' :: S₁))
  set C2 := concatGen (listL k) (glueCarrierXJColumn M S₀ b) (Y := YY)
  set C1 := concatGen (listL k) PX (Y := JJ)
  set o := (1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ onesIns (X := XX) (J := JJ)
  have hC : glueConcatColumn M k S₀ b b' S₁ *ᵥ
      Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec (RX *ᵥ u) (transferSeedColumn M k r)) (RY *ᵥ v) =
      ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ (onesIns (X := XX) (J := JJ) ⊗ₖ (1 : Matrix YY YY ℂ))) *ᵥ
        (concatGen (listL k) PX (Y := YY) *ᵥ Evaluation.Frames.tensorVec (RX *ᵥ u) (RY *ᵥ v)) := by
    rw [glueConcat_eqColumn, ← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec', Matrix.one_mulVec,
      concat1_transferSeedColumn]
    exact concatGen_hom_left_mulVec (listL k) _ hHom _ _
  calc gluingC M k r S₀ b b' S₁ *ᵥ
        Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec u (transferSeedColumn M k r)) v
      = Rt *ᵥ (glueDColumn M k S₀ b b' S₁ *ᵥ (glueConcatColumn M k S₀ b b' S₁ *ᵥ (glueSourceCutColumn M k r S₀ b b' S₁ *ᵥ
          Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec u (transferSeedColumn M k r)) v))) := by
        rw [gluing_eq_piecesColumn]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]; rfl
    _ = Rt *ᵥ (((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ appendRelabel (q := q) (S₀ ++ [b]) (b' :: S₁)) *ᵥ
          (concatGen (listL k) PX (Y := YY) *ᵥ Evaluation.Frames.tensorVec (RX *ᵥ u) (RY *ᵥ v))) := by
        rw [hP, hC, Matrix.mulVec_mulVec _ (glueDColumn M k S₀ b b' S₁), hD]
    _ = Rt *ᵥ (strConcat (mirrorKindCharts M) (listL k) (S₀ ++ [b]) (b' :: S₁) *ᵥ
          Evaluation.Frames.tensorVec (RX *ᵥ u) (RY *ᵥ v)) := by
        rw [strConcat_eq_appendRelabel, ← Matrix.mulVec_mulVec]
    _ = (Rt * strConcat (mirrorKindCharts M) (listL k) (S₀ ++ [b]) (b' :: S₁) * (RX ⊗ₖ RY)) *ᵥ
          Evaluation.Frames.tensorVec u v := by
        rw [← kronecker_mulVec_tensorVec', Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = _ := by
        rw [hR, ← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec']

/-- **The insertion of `w̃_𝒥'`** at the middle of `S^p ⊗ 𝒥 ⊗ S'^p`. -/
def transferInsertColumn :
    Matrix (((ListTupC M k × XX) × (ListTupC M k × JJ)) × (ListTupC M k × YY)) ((ListTupC M k × XX) × (ListTupC M k × YY)) ℂ :=
  Matrix.of fun a c => (if a.1.1 = c.1 then 1 else 0) * transferSeedColumn M k r a.1.2 * (if a.2 = c.2 then 1 else 0)

theorem transferInsert_mulVec_tensorVecColumn (u : ListTupC M k × XX → ℂ) (v : ListTupC M k × YY → ℂ) :
    transferInsertColumn M k r S₀ b b' S₁ *ᵥ Evaluation.Frames.tensorVec u v =
      Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec u (transferSeedColumn M k r)) v := by
  funext ⟨⟨x, j⟩, y⟩
  simp only [transferInsertColumn, Matrix.mulVec, dotProduct, Matrix.of_apply, Evaluation.Frames.tensorVec]
  rw [Finset.sum_eq_single (x, y)]
  · simp; ring
  · rintro ⟨x', y'⟩ _ h
    by_cases h1 : x = x'
    · have h2 : y ≠ y' := fun h2 => h (by rw [h1, h2])
      simp [h2]
    · simp [h1]
  · simp

/-- **`Θ_{S,S'} (1 ⊗ w̃_𝒥 ⊗ 1) = ε_{S,S'} (R ⊗ R)`.** -/
theorem gluing_transferInsertColumn :
    gluingC M k r S₀ b b' S₁ * transferInsertColumn M k r S₀ b b' S₁ =
      strConcat (mirrorKindCharts M) (listL k) (S₀ ++ [b]) (b' :: S₁) *
        (returning (mirrorKindCharts M) (listL k) pR (S₀ ++ [b]) ⊗ₖ returning (mirrorKindCharts M) (listL k) pR (b' :: S₁)) := by
  refine Matrix.ext_of_mulVec_single fun ⟨x, y⟩ => ?_
  have e : (Pi.single (x, y) (1 : ℂ) : (ListTupC M k × XX) × (ListTupC M k × YY) → ℂ) =
      Evaluation.Frames.tensorVec (Pi.single x 1) (Pi.single y 1) := by
    funext ⟨x', y'⟩
    simp only [Evaluation.Frames.tensorVec, Pi.single_apply, Prod.mk.injEq]
    by_cases h1 : x' = x <;> by_cases h2 : y' = y <;> simp [h1, h2]
  rw [e, ← Matrix.mulVec_mulVec, transferInsert_mulVec_tensorVecColumn, gluing_transferSeed_mulVecColumn,
    ← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec']

end Corner

end SymPlGH.Paper.Section15Steps
