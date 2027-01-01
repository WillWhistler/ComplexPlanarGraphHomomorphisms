module

public import SymPlGH.Paper.Section15StepsCapsUncutColsKappa
public import SymPlGH.Paper.Section15StepsCapsUncutColsCarry

/-!
# Section 15.11, Lemma 15.52 ((10h)) on the other side: the uncut cap of `V Vᵛ` on glued strings

For mirror strings `S = S₀ a`, `S' = a' S₃` the string `S V Vᵛ S'` is glued from `S`, the transfer wire, the host
`(V Vᵛ)^p`, the transfer wire and `S'`. On such glued vectors the uncut cap of the two middle letters is the gluing
of `S` and `S'` with the trace of the host element, its letters multiplied by the neighbouring letters of the transfer
wires, multiplying `S'` from the left.

* `mirrorCap'_hom`, `capStr_homMirror`, `uncutCap_returningMirror`: the uncut cap is a map of carriers of the mirror
  strings;
* `hostTr`, `frontCapTrue_strConcat`: the trace of a host element and the uncut cap at the front of `V Vᵛ S'`;
* `uncutCapTrue_gluing_tv`: the uncut cap on glued vectors.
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
local notation "NN" => ListTupC M k
local notation "εA" => concatGen (listL k) M.AR (Y := Fin q)
local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass
local notation "tv" => Evaluation.Frames.tensorVec

/-- **The cap of the mirror leg in the order `V Vᵛ` is a map of carriers.** -/
theorem mirrorCap'_hom :
    Carrier.Hom ((KK).strCarrier [true, false]) ((KK).strCarrier []) (capLeg q true) := by
  have h := M.cupR_hom.adjoint
  rw [conjTranspose_mul, conjTranspose_conjTranspose] at h
  show Carrier.Hom _ _ (legCapVec q)
  rw [legCapVec_eq]
  exact (Carrier.Hom.kron (Carrier.Hom.id M.R1) (Carrier.hom_rightUnitor M.Rv)).comp h

/-- **The uncut cap is a map of carriers of the mirror strings.** -/
theorem capStr_homMirror (S S' : List Bool) (b : Bool) :
    Carrier.Hom ((KK).strCarrier (S ++ ([b, !b] ++ S'))) ((KK).strCarrier (S ++ S')) (capStr (q := q) S S' b) := by
  have hc : Carrier.Hom ((KK).strCarrier [b, !b]) ((KK).strCarrier []) (capLeg q b) := by
    cases b
    · exact mirrorCap_hom M
    · exact mirrorCap'_hom M
  exact appendRightMap_hom (KK) S _ (appendLeftMap_hom (KK) S' _ hc)

/-- **The uncut cap keeps the mirror strings returning to the place.** -/
theorem uncutCap_returningMirror (S S' : List Bool) (b : Bool) :
    ((1 : Matrix NN NN ℂ) ⊗ₖ capStr (q := q) S S' b) * returning (KK) (listL k) pR (S ++ ([b, !b] ++ S')) =
      returning (KK) (listL k) pR (S ++ S') * ((1 : Matrix NN NN ℂ) ⊗ₖ capStr (q := q) S S' b) := by
  have hl := adjLeft_kron_comm (F := OF) (listL k) (capStr (q := q) S S' b) pR
  have hr := adjRight_carrierHom (listL k) _ _ _ (capStr_homMirror M S S' b) pR
  change ((1 : Matrix NN NN ℂ) ⊗ₖ capStr (q := q) S S' b) * (adjLeft (OF) (listL k) pR *
      adjRight (OF) (listL k) ((KK).strCarrier (S ++ ([b, !b] ++ S'))) pR) =
    adjLeft (OF) (listL k) pR * adjRight (OF) (listL k) ((KK).strCarrier (S ++ S')) pR *
      ((1 : Matrix NN NN ℂ) ⊗ₖ capStr (q := q) S S' b)
  rw [← Matrix.mul_assoc, hl, Matrix.mul_assoc, hr, Matrix.mul_assoc]

/-- **The trace of a host element**: the cap of its two letters `V Vᵛ`, the list kept. -/
def hostTr (X : NN × strType q [true, false] → ℂ) : NN → ℂ :=
  fun g => (((1 : Matrix NN NN ℂ) ⊗ₖ capLeg q true) *ᵥ X) (g, ())

/-- **The uncut cap at the front of `V Vᵛ S'`** on a concatenation: the trace of the first factor multiplies the
second from the left. -/
theorem frontCapTrue_strConcat (S' : List Bool) (L : NN × strType q [true, false] → ℂ)
    (F : NN × strType q S' → ℂ) :
    ((1 : Matrix NN NN ℂ) ⊗ₖ appendLeftMap (S := [true, false]) (S' := []) S' (capLeg q true)) *ᵥ
        (strConcat (KK) (listL k) [true, false] S' *ᵥ tv L F) =
      adjLeft (OF) (listL k) (hostTr M k L) *ᵥ F := by
  have hm := strConcat_mapFirst (KK) (listL k) (S := [true, false]) (S' := []) S' (capLeg q true) (mirrorCap'_hom M)
  rw [Matrix.mulVec_mulVec, hm, ← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec', Matrix.one_mulVec]
  have e : tv (((1 : Matrix NN NN ℂ) ⊗ₖ capLeg q true) *ᵥ L) F = fun p => hostTr M k L p.1.1 * F p.2 := by
    funext ⟨⟨g, u⟩, y⟩
    cases u
    rfl
  rw [e]
  exact strConcat_nil_mulVec (KK) (listL k) S' (hostTr M k L) F

/-- **The uncut cap of `V Vᵛ` on glued vectors**: on
`Θ_{S, V Vᵛ S'}(u ⊗ ε(z₁ ⊗ z₂) ⊗ Θ_{V Vᵛ, S'}(W ⊗ ε(w₁ ⊗ w₂) ⊗ v))` it is
`R ε_{S,S'}(R u · l(p) z₁ ⊗ tr(r(p) z₂ · l(p)(R W · l(p) w₁)) (r(p) w₂ · R v))`. -/
theorem uncutCapTrue_gluing_tv (S₀ : List Bool) (a a' : Bool) (S₃ : List Bool)
    (u : NN × strType q (S₀ ++ [a]) → ℂ) (z₁ z₂ w₁ w₂ : NN × Fin q → ℂ) (W : NN × strType q [true, false] → ℂ)
    (v : NN × strType q (a' :: S₃) → ℂ) :
    ((1 : Matrix NN NN ℂ) ⊗ₖ capStr (q := q) (S₀ ++ [a]) (a' :: S₃) true) *ᵥ
        (gluingC M k r S₀ a true (false :: a' :: S₃) *ᵥ tv (tv u (εA *ᵥ tv z₁ z₂))
          (gluingC M k r [true] false a' S₃ *ᵥ tv (tv W (εA *ᵥ tv w₁ w₂)) v)) =
      returning (KK) (listL k) pR ((S₀ ++ [a]) ++ (a' :: S₃)) *ᵥ
        (strConcat (KK) (listL k) (S₀ ++ [a]) (a' :: S₃) *ᵥ tv
          (lastProdColumn M k S₀ a (returning (KK) (listL k) pR (S₀ ++ [a]) *ᵥ u) (adjLeft (OF) (listL k) pR *ᵥ z₁))
          (adjLeft (OF) (listL k) (hostTr M k (firstProdColumn M k true [false]
              (adjRight (OF) (listL k) M.AR pR *ᵥ z₂)
              (adjLeft (OF) (listL k) pR *ᵥ lastProdColumn M k [true] false
                (returning (KK) (listL k) pR [true, false] *ᵥ W) (adjLeft (OF) (listL k) pR *ᵥ w₁)))) *ᵥ
            firstProdColumn M k a' S₃ (adjRight (OF) (listL k) M.AR pR *ᵥ w₂)
              (returning (KK) (listL k) pR (a' :: S₃) *ᵥ v))) := by
  set rA := adjRight (OF) (listL k) M.AR pR with hrA
  set L := lastProdColumn M k [true] false (returning (KK) (listL k) pR [true, false] *ᵥ W)
    (adjLeft (OF) (listL k) pR *ᵥ w₁) with hL
  set F := firstProdColumn M k a' S₃ (rA *ᵥ w₂) (returning (KK) (listL k) pR (a' :: S₃) *ᵥ v) with hF
  set A := lastProdColumn M k S₀ a (returning (KK) (listL k) pR (S₀ ++ [a]) *ᵥ u) (adjLeft (OF) (listL k) pR *ᵥ z₁)
    with hA
  have hY : gluingC M k r [true] false a' S₃ *ᵥ tv (tv W (εA *ᵥ tv w₁ w₂)) v =
      strConcat (KK) (listL k) [true, false] (a' :: S₃) *ᵥ tv (adjLeft (OF) (listL k) pR *ᵥ L) F := by
    rw [gluing_normalColumn, returning_strConcat_mulVecColumn]
    congr 2
    rw [hF, adjRight_firstProdColumn, Matrix.mulVec_mulVec, adjRight_returningColumn]
  have hRY : returning (KK) (listL k) pR (true :: false :: a' :: S₃) *ᵥ
      (gluingC M k r [true] false a' S₃ *ᵥ tv (tv W (εA *ᵥ tv w₁ w₂)) v) =
      gluingC M k r [true] false a' S₃ *ᵥ tv (tv W (εA *ᵥ tv w₁ w₂)) v := by
    rw [gluing_normalColumn]
    exact returning_returning_mulVecColumn M k r _ _
  rw [gluing_normalColumn, hRY, hY]
  erw [firstProd_strConcatColumn M k true [false] (a' :: S₃)]
  rw [Matrix.mulVec_mulVec]
  erw [uncutCap_returningMirror M k r (S₀ ++ [a]) (a' :: S₃) true]
  rw [← Matrix.mulVec_mulVec]
  congr 1
  have hm := strConcat_mapSecond (KK) (listL k) (S₀ ++ [a]) (S := true :: false :: a' :: S₃) (S' := a' :: S₃)
    (appendLeftMap (S := [true, false]) (S' := []) (a' :: S₃) (capLeg q true))
  rw [Matrix.mulVec_mulVec]
  erw [hm]
  rw [← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec', Matrix.one_mulVec]
  congr 2
  exact frontCapTrue_strConcat M k (a' :: S₃) _ F

end SymPlGH.Paper.Section15Steps.Corner
