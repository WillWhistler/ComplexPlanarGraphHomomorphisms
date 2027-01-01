module

public import SymPlGH.Paper.Section15StepsLiftsContractionRowsCore
public import SymPlGH.Paper.Section15DualLegContraction

/-!
# Lemma 15.42 (8a) for the dual leg at one number: the contraction read through the gluing maps

At the charts `K′ = dualLegCharts M` the contraction `ε_{S,S'}` is, in the letters of the shore, the contraction `ε′`
of `(S V)^p ⊗ (Vᵛ S')^p` with the cap of `V Vᵛ` in the middle (`capConcatToK'`). On the strings at one number, read
through the gluing maps `Θ_{S,V}` and `Θ_{Vᵛ,S'}`, it is the gluing map `Θ_{S,S'}` after a map `χ′` of the middle
factors: `ε′ (Θ_{S,V} ⊗ Θ_{Vᵛ,S'}) = Θ_{S,S'} (1 ⊗ χ′ ⊗ 1)`, where `χ′ : 𝒥 ⊗ V ⊗ Vᵛ ⊗ 𝒥 → 𝒥` contracts the second
letter of the first `𝒥`, the two legs and the first letter of the second `𝒥`, cut by the place.

* `capCast_applyK'`, `capAppK'`, `capPickK'`, `capApp_eq_sumK'`: the cap of `V Vᵛ` at the junction of two strings,
  letter by letter;
* `middleContractK'`, `middleCutK'`: the map `χ′` without and with the cuts;
* `capApp_thetaContractK'`: the identity of the coordinates;
* `stripCap_gluingK'`: **`ε′ (Θ_{S,V} ⊗ Θ_{Vᵛ,S'}) = Θ_{S,S'} ((1 ⊗ χ′) ⊗ 1) R`**;
* `strip_capConcatK'`: at one number, `ε′` stripped of the list coordinate is `B_U cap′ (B ⊗ B)`.

Paper: Lemma 15.42; Lemma 15.17(a).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Coords

variable {q : ℕ}

/-- **The coordinates of `S V` and `Vᵛ S'` read from those of `S V Vᵛ S'`**, at a point with equal middle letters. -/
theorem capCast_applyK' (S S' : List Bool) (z₁ : strType q S) (x : Fin q) (z₂ : strType q S') :
    strAppendEquiv (S ++ [true]) (false :: S') (Equiv.cast (congrArg (strType q) (append_cap_junctionK' S S').symm)
        ((strAppendEquiv S (true :: false :: S')).symm (z₁, (x, (x, z₂))))) =
      ((strAppendEquiv S [true]).symm (z₁, (x, ())), (x, z₂)) := by
  have h := strAppendEquiv_assocCast S [true] (false :: S')
    ((strAppendEquiv S (true :: false :: S')).symm (z₁, (x, (x, z₂))))
  refine h.trans ?_
  change ((strAppendEquiv S [true]).symm
      (((strAppendEquiv S (true :: false :: S')) ((strAppendEquiv S (true :: false :: S')).symm (z₁, (x, (x, z₂))))).1,
        ((strAppendEquiv [true] (false :: S'))
          ((strAppendEquiv S (true :: false :: S')) ((strAppendEquiv S (true :: false :: S')).symm
            (z₁, (x, (x, z₂))))).2).1),
      ((strAppendEquiv [true] (false :: S'))
        ((strAppendEquiv S (true :: false :: S')) ((strAppendEquiv S (true :: false :: S')).symm
          (z₁, (x, (x, z₂))))).2).2) = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem capLettersK'_mk (S' : List Bool) (c c' : Fin q) (y : strType q S') :
    capLettersK' S' ((c, (c', y)) : strType q (true :: false :: S')) = (c, (c', y)) := rfl

/-- The cap of `V Vᵛ` at the junction of `S V` and `Vᵛ S'`, onto `S S'`. -/
abbrev capAppK' (S S' : List Bool) : Matrix (strType q (S ++ S')) (strType q (S ++ [true]) × strType q (false :: S')) ℂ :=
  capCoreK' (q := q) S S' (S ++ S') rfl * appendCore (q := q) (S ++ [true]) (false :: S') (S ++ (true :: false :: S'))
    (append_cap_junctionK' S S')

/-- The pair of strings that the cap reads at a letter `c`: `(u c, c u')` for `u u'`. -/
def capPickK' (S S' : List Bool) (c : Fin q) (a : strType q (S ++ S')) :
    strType q (S ++ [true]) × strType q (false :: S') :=
  ((strAppendEquiv S [true]).symm ((strAppendEquiv S S' a).1, (c, ())), (c, (strAppendEquiv S S' a).2))

theorem capApp_mulVecK' (S S' : List Bool) (g : strType q (S ++ [true]) × strType q (false :: S') → ℂ)
    (a : strType q (S ++ S')) :
    (capAppK' (q := q) S S' *ᵥ g) a = ∑ c : Fin q, g (capPickK' S S' c a) := by
  rw [← Matrix.mulVec_mulVec]
  have hA : ∀ w : strType q (S ++ (true :: false :: S')),
      (appendCore (q := q) (S ++ [true]) (false :: S') (S ++ (true :: false :: S')) (append_cap_junctionK' S S') *ᵥ g) w =
        g (strAppendEquiv (S ++ [true]) (false :: S')
          (Equiv.cast (congrArg (strType q) (append_cap_junctionK' S S').symm) w)) := by
    intro w
    simp only [appendCore, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [Matrix.mulVec, dotProduct] at hA ⊢
  simp only [hA]
  rw [← (strAppendEquiv S (true :: false :: S')).symm.sum_comp]
  simp only [Fintype.sum_prod_type, capCoreK', Matrix.of_apply, Equiv.apply_symm_apply, Equiv.cast_apply, cast_eq]
  rw [Finset.sum_eq_single (strAppendEquiv S S' a).1]
  · show ∑ x : Fin q × (Fin q × strType q S'), _ = _
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single c, Finset.sum_eq_single (strAppendEquiv S S' a).2]
    · rw [if_pos ⟨rfl, rfl, rfl⟩, one_mul]
      erw [capCast_applyK']
      rfl
    · intro y _ hy
      rw [if_neg (fun h => hy h.2.2.symm), zero_mul]
    · simp
    · intro c' _ hc
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [if_neg (fun h => hc h.2.1.symm), zero_mul]
    · simp
  · intro y _ hy
    refine Finset.sum_eq_zero fun x _ => ?_
    simp [Ne.symm hy]
  · simp

theorem capApp_eq_sumK' (S S' : List Bool) :
    capAppK' (q := q) S S' = ∑ c : Fin q, funMat (capPickK' (q := q) S S' c) := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  funext a
  rw [capApp_mulVecK', Matrix.sum_mulVec, Finset.sum_apply]
  simp only [funMat_mulVec]

/-- The contraction of the gluing map `Θ_{Vᵛ,S'}`, in the coordinates of the string `Vᵛ S'`. -/
abbrev thetaContractFirstK' (b' : Bool) (L₁ : List Bool) :
    Matrix (strType q (false :: b' :: L₁)) ((strType q [false] × (Fin q × Fin q)) × strType q (b' :: L₁)) ℂ :=
  Corner.thetaContract (q := q) [] false b' L₁

/-- **The middle contraction for the dual leg** `𝒥 ⊗ V ⊗ Vᵛ ⊗ 𝒥 → 𝒥`, on the coordinates: the second letter of the first `𝒥`, the
two legs and the first letter of the second `𝒥` equal, the first and the last letters kept. -/
def middleContractK' : Matrix (Fin q × Fin q) (((Fin q × Fin q) × strType q [true]) × (strType q [false] × (Fin q × Fin q))) ℂ :=
  ∑ c : Fin q, funMat (fun j : Fin q × Fin q =>
    (((j.1, c), ((c, ()) : strType q [true])), (((c, ()) : strType q [false]), (c, j.2))))

/-- **The coordinates of the contraction `ε′` read through the gluing maps** (15.contraction for the dual leg, without
the cuts). -/
theorem capApp_thetaContractK' (L₀ : List Bool) (b b' : Bool) (L₁ : List Bool) :
    capAppK' (q := q) (L₀ ++ [b]) (b' :: L₁) *
        (Corner.thetaContract (q := q) L₀ b true [] ⊗ₖ thetaContractFirstK' (q := q) b' L₁) =
      Corner.thetaContract (q := q) L₀ b b' L₁ *
        ((((1 : Matrix (strType q (L₀ ++ [b])) (strType q (L₀ ++ [b])) ℂ) ⊗ₖ middleContractK' (q := q)) ⊗ₖ
          (1 : Matrix (strType q (b' :: L₁)) (strType q (b' :: L₁)) ℂ)) * regroupSix) := by
  rw [capApp_eq_sumK', thetaContractFirstK', thetaContract_eq_funMat, thetaContract_eq_funMat, thetaContract_eq_funMat,
    funMat_kron,
    middleContractK', kronecker_sum_right, kronecker_sum_left_gen, regroupSix_eq, Matrix.sum_mul, Matrix.sum_mul,
    Matrix.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [one_eq_funMat, one_eq_funMat, funMat_kron, funMat_kron, funMat_mul, funMat_mul, funMat_mul]
  congr 1
  funext a
  simp only [Function.comp_apply, Prod.map, capPickK', regroupSixEquiv, Equiv.coe_fn_mk, id_eq]
  simp only [Corner.glueEmb, Equiv.apply_symm_apply]
  rfl

end Coords

section Strip

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)

namespace Corner

local notation "JJ" => Fin q × Fin q
local notation "p1" => placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass

/-- **The middle contraction cut by the place**: `χ′ = B_{AA} χ′₀ ((B_{AA} ⊗ B_V) ⊗ (B_{Vᵛ} ⊗ B_{AA}))`. -/
def middleCutK' : Matrix JJ ((JJ × strType q [true]) × (strType q [false] × JJ)) ℂ :=
  blockAA M * middleContractK' (q := q) * ((blockAA M ⊗ₖ refBlock M [true]) ⊗ₖ (refBlock M [false] ⊗ₖ blockAA M))

theorem blockAA_middleCutK' : blockAA M * middleCutK' M = middleCutK' M := by
  rw [middleCutK', ← Matrix.mul_assoc, ← Matrix.mul_assoc, blockAA_idem]

/-- **The contraction at the place for the dual leg, on the strings**: `ε′_{S,S'} = B_{S S'} cap′ (B_{S V} ⊗ B_{Vᵛ S'})`. -/
abbrev stripCapK' (S₁ S₂ : List Bool) :
    Matrix (strType q (S₁ ++ S₂)) (strType q (S₁ ++ [true]) × strType q (false :: S₂)) ℂ :=
  refBlock M (S₁ ++ S₂) * (capAppK' (q := q) S₁ S₂ * (refBlock M (S₁ ++ [true]) ⊗ₖ refBlock M (false :: S₂)))

/-- The gluing map `Θ_{Vᵛ,S'}` on the strings, in the coordinates of `Vᵛ S'`. -/
abbrev stripGluingFirstK' (b' : Bool) (L₁ : List Bool) :
    Matrix (strType q (false :: b' :: L₁)) ((strType q [false] × JJ) × strType q (b' :: L₁)) ℂ :=
  stripGluing M [] false b' L₁

/-- **(15.contraction) for the dual leg, on the strings**: `ε′_{S,S'} (Θ_{S,V} ⊗ Θ_{Vᵛ,S'}) = Θ_{S,S'} ((1 ⊗ χ′) ⊗ 1) R`,
`R` the regrouping. -/
theorem stripCap_gluingK' (L₀ : List Bool) (b b' : Bool) (L₁ : List Bool) :
    stripCapK' M (L₀ ++ [b]) (b' :: L₁) * (stripGluing M L₀ b true [] ⊗ₖ stripGluingFirstK' M b' L₁) =
      stripGluing M L₀ b b' L₁ *
        ((((1 : Matrix (strType q (L₀ ++ [b])) (strType q (L₀ ++ [b])) ℂ) ⊗ₖ middleCutK' M) ⊗ₖ
          (1 : Matrix (strType q (b' :: L₁)) (strType q (b' :: L₁)) ℂ)) * regroupSix) := by
  have h1 := refBlock_stripGluing M L₀ b true []
  have h2 : refBlock M (false :: b' :: L₁) * stripGluingFirstK' M b' L₁ = stripGluingFirstK' M b' L₁ :=
    refBlock_stripGluing M [] false b' L₁
  have e1 := stripGluing_eq M L₀ b true []
  have e2 : stripGluingFirstK' M b' L₁ = thetaContractFirstK' (q := q) b' L₁ *
      ((refBlock M [false] ⊗ₖ blockAA M) ⊗ₖ refBlock M (b' :: L₁)) := stripGluing_eq M [] false b' L₁
  have e3 := stripGluing_eq M L₀ b b' L₁
  have hcap := capApp_thetaContractK' (q := q) L₀ b b' L₁
  have ePG : (glueCarrier M L₀ b b' L₁).pass true = successiveCarrierPassage (successiveCarrierPassage
      (((shoreKindCharts M).strCarrier (L₀ ++ [b])).pass true) ((M.AL.tensor M.AL).pass true))
      (((shoreKindCharts M).strCarrier (b' :: L₁)).pass true) := rfl
  have hom : refBlock M ((L₀ ++ [b]) ++ (b' :: L₁)) * thetaContract (q := q) L₀ b b' L₁ =
      thetaContract (q := q) L₀ b b' L₁ * passageBlock ((glueCarrier M L₀ b b' L₁).pass true) (refC M) (refC M) := by
    rw [refBlock_eq]; exact thetaContract_hom M L₀ b b' L₁ true (refC M) (refC M)
  have b3 : ∀ {Y' : Type} [Fintype Y'] [DecidableEq Y'] (W : Matrix JJ Y' ℂ), passageBlock ((glueCarrier M L₀ b b' L₁).pass true) (refC M) (refC M) *
      ((refBlock M (L₀ ++ [b]) ⊗ₖ W) ⊗ₖ refBlock M (b' :: L₁)) =
      (refBlock M (L₀ ++ [b]) ⊗ₖ (blockAA M * W)) ⊗ₖ refBlock M (b' :: L₁) := fun W => by
    rw [ePG, refBlock_eq, refBlock_eq, block_three_absorb (((shoreKindCharts M).strCarrier (L₀ ++ [b])).magic true)
      (((shoreKindCharts M).strCarrier (b' :: L₁)).magic true)]
  have hmid : (((1 : Matrix (strType q (L₀ ++ [b])) (strType q (L₀ ++ [b])) ℂ) ⊗ₖ middleContractK' (q := q)) ⊗ₖ
        (1 : Matrix (strType q (b' :: L₁)) (strType q (b' :: L₁)) ℂ)) *
      ((refBlock M (L₀ ++ [b]) ⊗ₖ ((blockAA M ⊗ₖ refBlock M [true]) ⊗ₖ (refBlock M [false] ⊗ₖ blockAA M))) ⊗ₖ
        refBlock M (b' :: L₁)) =
      (refBlock M (L₀ ++ [b]) ⊗ₖ (middleContractK' (q := q) *
        ((blockAA M ⊗ₖ refBlock M [true]) ⊗ₖ (refBlock M [false] ⊗ₖ blockAA M)))) ⊗ₖ refBlock M (b' :: L₁) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  have hcut : (((1 : Matrix (strType q (L₀ ++ [b])) (strType q (L₀ ++ [b])) ℂ) ⊗ₖ middleCutK' M) ⊗ₖ
        (1 : Matrix (strType q (b' :: L₁)) (strType q (b' :: L₁)) ℂ)) =
      ((1 : Matrix (strType q (L₀ ++ [b])) (strType q (L₀ ++ [b])) ℂ) ⊗ₖ middleCutK' M) ⊗ₖ
        (1 : Matrix (strType q (b' :: L₁)) (strType q (b' :: L₁)) ℂ) := rfl
  have hmid' : ∀ Rg : Matrix ((strType q (L₀ ++ [b]) × ((JJ × strType q [true]) × (strType q [false] × JJ))) ×
      strType q (b' :: L₁)) ((((strType q (L₀ ++ [b])) × JJ) × strType q [true]) ×
        ((strType q [false] × JJ) × strType q (b' :: L₁))) ℂ,
      (((1 : Matrix (strType q (L₀ ++ [b])) (strType q (L₀ ++ [b])) ℂ) ⊗ₖ middleContractK' (q := q)) ⊗ₖ
        (1 : Matrix (strType q (b' :: L₁)) (strType q (b' :: L₁)) ℂ)) *
      (((refBlock M (L₀ ++ [b]) ⊗ₖ ((blockAA M ⊗ₖ refBlock M [true]) ⊗ₖ (refBlock M [false] ⊗ₖ blockAA M))) ⊗ₖ
        refBlock M (b' :: L₁)) * Rg) =
      ((refBlock M (L₀ ++ [b]) ⊗ₖ (middleContractK' (q := q) *
        ((blockAA M ⊗ₖ refBlock M [true]) ⊗ₖ (refBlock M [false] ⊗ₖ blockAA M)))) ⊗ₖ refBlock M (b' :: L₁)) * Rg :=
    fun Rg => by rw [← Matrix.mul_assoc, hmid]
  have hom' : ∀ {Z : Type} [Fintype Z] (X : Matrix ((strType q (L₀ ++ [b]) × JJ) × strType q (b' :: L₁)) Z ℂ),
      refBlock M ((L₀ ++ [b]) ++ (b' :: L₁)) * (thetaContract (q := q) L₀ b b' L₁ * X) =
      thetaContract (q := q) L₀ b b' L₁ * (passageBlock ((glueCarrier M L₀ b b' L₁).pass true) (refC M) (refC M) * X) :=
    fun X => by rw [← Matrix.mul_assoc, hom, Matrix.mul_assoc]
  have b3' : ∀ {Y' Z : Type} [Fintype Y'] [DecidableEq Y'] [Fintype Z] (W : Matrix JJ Y' ℂ)
      (X : Matrix ((strType q (L₀ ++ [b]) × Y') × strType q (b' :: L₁)) Z ℂ),
      passageBlock ((glueCarrier M L₀ b b' L₁).pass true) (refC M) (refC M) *
        (((refBlock M (L₀ ++ [b]) ⊗ₖ W) ⊗ₖ refBlock M (b' :: L₁)) * X) =
      ((refBlock M (L₀ ++ [b]) ⊗ₖ (blockAA M * W)) ⊗ₖ refBlock M (b' :: L₁)) * X :=
    fun W X => by rw [← Matrix.mul_assoc, b3]
  have lhs : stripCapK' M (L₀ ++ [b]) (b' :: L₁) * (stripGluing M L₀ b true [] ⊗ₖ stripGluingFirstK' M b' L₁) =
      thetaContract (q := q) L₀ b b' L₁ *
        (((refBlock M (L₀ ++ [b]) ⊗ₖ middleCutK' M) ⊗ₖ refBlock M (b' :: L₁)) * regroupSix) := by
    rw [stripCapK', Matrix.mul_assoc, Matrix.mul_assoc, ← mul_kronecker_mul, h1, h2, e1, e2, mul_kronecker_mul,
      ← Matrix.mul_assoc (capAppK' _ _), hcap]
    simp only [Matrix.mul_assoc]
    rw [regroupSix_kron, hmid', hom', b3', middleCutK', Matrix.mul_assoc]
  have rhs : ((refBlock M (L₀ ++ [b]) ⊗ₖ blockAA M) ⊗ₖ refBlock M (b' :: L₁)) *
      ((((1 : Matrix (strType q (L₀ ++ [b])) (strType q (L₀ ++ [b])) ℂ) ⊗ₖ middleCutK' M) ⊗ₖ
        (1 : Matrix (strType q (b' :: L₁)) (strType q (b' :: L₁)) ℂ)) * regroupSix (A := strType q (L₀ ++ [b]))
          (B := JJ) (C := strType q [true]) (E := strType q [false]) (F := JJ) (G := strType q (b' :: L₁))) =
      ((refBlock M (L₀ ++ [b]) ⊗ₖ middleCutK' M) ⊗ₖ refBlock M (b' :: L₁)) * regroupSix := by
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one,
      blockAA_middleCutK']
  rw [lhs, e3, Matrix.mul_assoc, rhs]


/-- **The contraction for the dual leg at one number, stripped of the list coordinate**:
`Θ_U ε′ (Θ^* ⊗ Θ^*) = B_U cap′ (B ⊗ B)`. -/
theorem strip_capConcatK' (S₁ S₂ U : List Bool) (h : S₁ ++ S₂ = U) :
    stripTheta M U * capConcatToK' M (shoreKindCharts M) (listR 1) p1 S₁ S₂ U h *
        ((stripTheta M (S₁ ++ [true]))ᴴ ⊗ₖ (stripTheta M (false :: S₂))ᴴ) =
      refBlock M U * ((capCoreK' (q := q) S₁ S₂ U h * appendCore (q := q) (S₁ ++ [true]) (false :: S₂)
        (S₁ ++ (true :: false :: S₂)) (append_cap_junctionK' S₁ S₂) :
          Matrix (strType q U) (strType q (S₁ ++ [true]) × strType q (false :: S₂)) ℂ) *
        (refBlock M (S₁ ++ [true]) ⊗ₖ refBlock M (false :: S₂))) := by
  set X := S₁ ++ [true]
  set Y := false :: S₂
  set W := S₁ ++ (true :: false :: S₂)
  have iX := listPlaceIns_iso M (strType q X)
  have iY := listPlaceIns_iso M (strType q Y)
  have iU := listPlaceIns_iso M (strType q U)
  have rX : returning (shoreKindCharts M) (listR 1) p1 X * ((listPlaceIns M 0 0 (strType q X)) * refBlock M X) = (listPlaceIns M 0 0 (strType q X)) * refBlock M X := by
    rw [returning_one, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (listPlaceIns M 0 0 (strType q X))ᴴ, iX, Matrix.one_mul, refBlock_idem]
  have rY : returning (shoreKindCharts M) (listR 1) p1 Y * ((listPlaceIns M 0 0 (strType q Y)) * refBlock M Y) = (listPlaceIns M 0 0 (strType q Y)) * refBlock M Y := by
    rw [returning_one, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (listPlaceIns M 0 0 (strType q Y))ᴴ, iY, Matrix.one_mul, refBlock_idem]
  have rU : (listPlaceIns M 0 0 (strType q U))ᴴ * returning (shoreKindCharts M) (listR 1) p1 U * (listPlaceIns M 0 0 (strType q U)) = refBlock M U := by
    rw [returning_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, iU, Matrix.one_mul, Matrix.mul_assoc, iU,
      Matrix.mul_one]
  have hc := concatGen_one_ins M X (strType q Y)
  have hcap := kron_one_listPlaceIns M (capCoreK' (q := q) S₁ S₂ U h)
  have happ := kron_one_listPlaceIns M (appendCore (q := q) X Y W (append_cap_junctionK' S₁ S₂))
  have eT : ∀ T : List Bool, (stripTheta M T)ᴴ = listPlaceIns M 0 0 (strType q T) * refBlock M T := fun T => by
    rw [stripTheta, conjTranspose_mul, conjTranspose_conjTranspose, refBlock_herm]
  have hB : (refBlock M X ⊗ₖ (1 : Matrix (strType q Y) (strType q Y) ℂ)) * (refBlock M X ⊗ₖ refBlock M Y) =
      refBlock M X ⊗ₖ refBlock M Y := by
    rw [← mul_kronecker_mul, refBlock_idem, Matrix.one_mul]
  unfold capConcatToK'
  rw [capJunctionK'_eq_kron, strConcatTo_eq_appendCore, eT, eT, stripTheta]
  simp only [Matrix.mul_assoc]
  rw [← mul_kronecker_mul, rX, rY, mul_kronecker_mul, ← Matrix.mul_assoc (concatGen _ _), hc, Matrix.mul_assoc,
    ← Matrix.mul_assoc (_ ⊗ₖ appendCore X Y W _), happ, Matrix.mul_assoc,
    ← Matrix.mul_assoc (_ ⊗ₖ capCoreK' S₁ S₂ U h), hcap, Matrix.mul_assoc,
    ← Matrix.mul_assoc (returning _ _ _ U)]
  rw [returning_one M U]
  simp only [Matrix.mul_assoc]
  have kJ : ∀ {Z : Type} (Zm : Matrix (strType q U) Z ℂ),
      (listPlaceIns M 0 0 (strType q U))ᴴ * (listPlaceIns M 0 0 (strType q U) * Zm) = Zm := fun Zm => by
    rw [← Matrix.mul_assoc, iU, Matrix.one_mul]
  rw [kJ, ← Matrix.mul_assoc (refBlock M U), refBlock_idem, hB, kJ]

end Corner

end Strip

end SymPlGH.Paper.Section15Steps

