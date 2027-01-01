module

public import SymPlGH.Structure.Primary.MomentLaws
public import SymPlGH.Problem.Native.NativeOriginalBankRoots

/-!
# The cyclic entrance with a conjugation and square roots in the frame's field

Theorem 11.1 and Section 14: the even and odd
cyclic evaluators read a conjugation of the coefficient field compatible with
the complex embedding, and the square roots `√n` for `n` up to the order of
the datum. The field of the frame is the overfield of the framing step
(`exists_fixed_powerExtension_withConjugation`); adjoining the square roots
to the source field first (`exists_conjugateExtension_sqrtThrough`) puts them
in the same overfield. The links of the entrance are restated with this one
change, each with the roots as an extra conclusion:

* `exists_fixed_powerExtension_withConjugation_atRoots`;
* `exists_overfieldFraming_of_normalizedShifts_atRoots`,
  `exists_overfieldDyadicFraming_of_finite_unmarkedUnaryRays_atRoots`,
  `exists_paidDyadicProductCyclicFrame_atRoots`,
  `exists_cyclicEntrance_of_twoPrimaryQuery_atRoots`,
  `exists_paidCyclicEntrance_of_momentLaws_atRoots` (proofs as in the
  statements without `_atRoots`); the last three also conclude that the
  framed orders divide the entry period `2^s` of the cyclic presentation
  (Theorem 41.3: `m = 2^s` is the entry and field exponent);
* `FramedProductData.ConjugationRoots`: the conjugation and the roots on the
  field of a frame.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

open SymPlGH.CopyPartition

namespace PlanarCounting.Statement.ExactFieldPresentation

/-- Two fixed families of power equations in a common exact extension with a
conjugation, containing `√k` for every `k ≤ N`. -/
theorem exists_fixed_powerExtension_withConjugation_atRoots (F : ExactFieldPresentation) (N : ℕ)
    {S T : Type} [Fintype S] [Fintype T]
    {a b : ℕ} (aPositive : 0 < a) (bPositive : 0 < b)
    (u : S → F.K) (v : T → F.K) :
    ∃ (L : ExactFieldPresentation) (embed : F.K →ₐ[ℚ] L.K),
      (∀ x, L.intoQbar (embed x) = F.intoQbar x) ∧
      (∃ conj : L.K →+* L.K, ∀ z, L.complexEmbedding (conj z) = star (L.complexEmbedding z)) ∧
      (∀ k ≤ N, ∃ root : L.K, L.complexEmbedding root =
        SymPlGH.CopyPartition.balancedCopyScale k) ∧
      ∃ (liftU : S → L.K) (liftV : T → L.K),
        (∀ x, liftU x ^ a = embed (u x)) ∧ (∀ y, liftV y ^ b = embed (v y)) := by
  obtain ⟨F₁, lift₁, keep₁, _, roots₁⟩ := F.exists_conjugateExtension_sqrtThrough N
  obtain ⟨L, embed, keep, conj, liftU, liftV, hu, hv⟩ :=
    F₁.exists_fixed_powerExtension_withConjugation aPositive bPositive
      (fun x => lift₁ (u x)) (fun y => lift₁ (v y))
  refine ⟨L, embed.comp lift₁, fun x => (keep _).trans (keep₁ x), conj, fun k hk => ?_,
    liftU, liftV, hu, hv⟩
  obtain ⟨root, hroot⟩ := roots₁ k hk
  refine ⟨embed root, ?_⟩
  rw [← hroot]
  change SymPlGH.Bridge.qbarComplexEmbedding (L.intoQbar (embed root)) =
    SymPlGH.Bridge.qbarComplexEmbedding (F₁.intoQbar root)
  rw [keep]

end PlanarCounting.Statement.ExactFieldPresentation

namespace SymPlGH.TwoSorted

/-- A conjugation of the field of a frame compatible with the complex
embedding, and the square roots `√n` for every `n ≤ q ^ 2` in it (Section 14 and Lemma 15.17 use `√m` for `m ≤ q
^ 2`). -/
def FramedProductData.ConjugationRoots {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    (D : FramedProductData P R) : Prop :=
  (∃ conj : D.presentation.field.K →+* D.presentation.field.K,
    ∀ z, D.presentation.field.complexEmbedding (conj z) =
      star (D.presentation.field.complexEmbedding z)) ∧
  ∀ n ≤ q ^ 2, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n

/-- **A conjugation and the square roots `√n`, `n ≤ q`**, from those of `ConjugationRoots`. -/
theorem FramedProductData.ConjugationRoots.lower {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    {D : FramedProductData P R} (h : D.ConjugationRoots) :
    (∃ conj : D.presentation.field.K →+* D.presentation.field.K,
      ∀ z, D.presentation.field.complexEmbedding (conj z) =
        star (D.presentation.field.complexEmbedding z)) ∧
    ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n :=
  ⟨h.1, fun n hn => h.2 n (hn.trans ((Nat.le_mul_self q).trans_eq (pow_two q).symm))⟩

end SymPlGH.TwoSorted

namespace SymPlGH.TwoSorted

open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open SymPlGH.TwoSorted.ResidueBoundaryGadget
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Classical

section Framing
variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}


/-- Exact gauge roots of supplied shifts over one fixed number
field. The gauge equations also retain the periods of the shifts. -/
theorem exists_overfieldFraming_of_normalizedShifts_atRoots (N : ℕ)
    (roots : ProductRootResources P) {a b : ℕ}
    (aPositive : 0 < a) (aDivides : a ∣ R.leftOrder)
    (bPositive : 0 < b) (bDivides : b ∣ R.rightOrder)
    (left : NormalizedEffectiveShift R false (a : ZMod R.leftOrder))
    (right : NormalizedEffectiveShift R true (b : ZMod R.rightOrder)) :
    ∃ (L : ExactFieldPresentation) (includeField : P.field.K →ₐ[ℚ] L.K),
      (∀ z, L.intoQbar (includeField z) = P.field.intoQbar z) ∧
      (∃ conj : L.K →+* L.K, ∀ z, L.complexEmbedding (conj z) = star (L.complexEmbedding z)) ∧
      (∀ k ≤ N, ∃ root : L.K, L.complexEmbedding root = balancedCopyScale k) ∧
      ∃ D : FramedProductData (P.coefficientExtend includeField.toRingHom)
          (R.coefficientExtend includeField.toRingHom),
        D.leftFramedOrder = a ∧ D.rightFramedOrder = b ∧
        (∀ x, D.leftGauge x ^ a = includeField (left.table ⟨.inl x,rfl⟩)) ∧
        (∀ y, D.rightGauge y ^ b = includeField (right.table ⟨.inr y,rfl⟩)) ∧
        Nonempty (LeftFramedPendantShift D) ∧ Nonempty (RightFramedPendantShift D) ∧
        ∀ p, (∀ x y, D.presentation.block x y ^ p = 1) → ∀ n (word : Fin n → Bool),
          (∀ charge : ChargeWord (D.residuePalette.phaseLoosened p) word,
            (unmarkedRaysAt (D.residuePalette.phaseLoosened p) word charge).Finite) ↔
          (unmarkedRays R word).Finite := by
  obtain ⟨L,includeField,denotes,conjugation,sqrts,v,w,leftPower,rightPower⟩ :=
    P.field.exists_fixed_powerExtension_withConjugation_atRoots N aPositive bPositive
      (fun x : Fin l => left.table ⟨.inl x,rfl⟩)
      (fun y : Fin r => right.table ⟨.inr y,rfl⟩)
  let φ := includeField.toRingHom
  let lifted := roots.coefficientExtend φ
  have leftRead x : v x ^ a = (left.coefficientExtend φ).table ⟨.inl x,rfl⟩ :=
    (leftPower x).trans (left.table_coefficientExtend φ _).symm
  have rightRead y : w y ^ b = (right.coefficientExtend φ).table ⟨.inr y,rfl⟩ :=
    (rightPower y).trans (right.table_coefficientExtend φ _).symm
  obtain ⟨D,aFrame,bFrame,leftGauge,rightGauge,⟨V⟩,⟨W⟩⟩ :=
    exists_actualFraming_of_normalizedShifts lifted.leftOrder lifted.leftPositive lifted.leftRootOrZero
      lifted.rightOrder lifted.rightPositive lifted.rightRootOrZero aPositive aDivides bPositive bDivides
      (left.coefficientExtend φ) (right.coefficientExtend φ) v w leftRead rightRead
  refine ⟨L,includeField,denotes,conjugation,sqrts,D,aFrame,bFrame,leftGauge ▸ leftPower,
    rightGauge ▸ rightPower,⟨V⟩,⟨W⟩,fun p fixedPeriod n word => ?_⟩
  exact (D.finite_localUnmarkedRays_iff_of_actualPendantShifts V W p fixedPeriod).trans
    (finite_unmarkedRays_coefficientExtend_iff (R := R) (word := word) φ)

private theorem gauge_pow_twoPrimary' {K : Type*} [CommMonoid K]
    {v : K} {a n t : ℕ} (aDivides : a ∣ 2 ^ t) (read : (v ^ a) ^ (2 ^ n : ℕ) = 1) :
    v ^ (2 ^ (t+n) : ℕ) = 1 := by
  have divides : a * 2 ^ n ∣ 2 ^ (t+n) := by
    rw [pow_add]
    exact Nat.mul_dvd_mul_right aDivides _
  rw [← pow_mul] at read
  exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one read).trans divides)

set_option backward.isDefEq.respectTransparency false in
/-- The framed quotient and its two shift indices keep a common
two-power period over the fixed overfield. The same actual pendant
witnesses give local transport for every ordered boundary. -/
theorem exists_overfieldDyadicFraming_of_finite_unmarkedUnaryRays_atRoots (N : ℕ)
    (roots : ProductRootResources P) (x₀ : Fin l) (y₀ : Fin r)
    (leftFinite : (unmarkedRays R (fun _ : Fin 1 => false)).Finite)
    (rightFinite : (unmarkedRays R (fun _ : Fin 1 => true)).Finite)
    (t : ℕ) (left_grade : R.leftOrder ∣ 2 ^ t) (right_grade : R.rightOrder ∣ 2 ^ t)
    (periodic : ∀ x y, P.block x y ^ (2 ^ t : ℕ) = 1) :
    ∃ (L : ExactFieldPresentation) (includeField : P.field.K →ₐ[ℚ] L.K),
      (∀ z, L.intoQbar (includeField z) = P.field.intoQbar z) ∧
      (∃ conj : L.K →+* L.K, ∀ z, L.complexEmbedding (conj z) = star (L.complexEmbedding z)) ∧
      (∀ k ≤ N, ∃ root : L.K, L.complexEmbedding root = balancedCopyScale k) ∧
      ∃ (D : FramedProductData (P.coefficientExtend includeField.toRingHom)
          (R.coefficientExtend includeField.toRingHom)) (s : ℕ),
        (∀ x y, D.presentation.block x y ^ (2 ^ s : ℕ) = 1) ∧
        D.leftFramedOrder ∣ 2 ^ s ∧ D.rightFramedOrder ∣ 2 ^ s ∧
        (∀ m : ℤ, (m : ZMod R.leftOrder) ∈ shiftResidues R false ↔ (D.leftFramedOrder : ℤ) ∣ m) ∧
        (∀ m : ℤ, (m : ZMod R.rightOrder) ∈ shiftResidues R true ↔ (D.rightFramedOrder : ℤ) ∣ m) ∧
        Nonempty (LeftFramedPendantShift D) ∧ Nonempty (RightFramedPendantShift D) ∧
        ∀ n (word : Fin n → Bool),
          (∀ charge : ChargeWord (D.residuePalette.phaseLoosened (2 ^ s)) word,
            (unmarkedRaysAt (D.residuePalette.phaseLoosened (2 ^ s)) word charge).Finite) ↔
          (unmarkedRays R word).Finite := by
  obtain ⟨a,aPositive,aDivides,asub,⟨left⟩⟩ :=
    exists_normalizedEffectiveShift_generator leftFinite roots.leftPositive
      (shoreMarkRoots_left roots.leftRootOrZero) ⟨.inl x₀,rfl⟩
  obtain ⟨b,bPositive,bDivides,bsub,⟨right⟩⟩ :=
    exists_normalizedEffectiveShift_generator rightFinite roots.rightPositive
      (shoreMarkRoots_right roots.rightRootOrZero) ⟨.inr y₀,rfl⟩
  obtain ⟨left,n,leftShape⟩ := left.exists_twoPrimary left_grade
  obtain ⟨right,m,rightShape⟩ := right.exists_twoPrimary right_grade
  obtain ⟨L,includeField,denotes,conjugation,sqrts,D,aFrame,bFrame,leftPower,rightPower,V,W,transfer⟩ :=
    exists_overfieldFraming_of_normalizedShifts_atRoots N roots aPositive aDivides bPositive bDivides left right
  let s := t + n + m
  have extendedPeriodic (x : Fin l) (y : Fin r) :
      includeField (P.block x y) ^ (2 ^ t : ℕ) = 1 := by
    rw [← map_pow,periodic,map_one]
  have leftPow (x : Fin l) : D.leftGauge x ^ (2 ^ (t+n) : ℕ) = 1 := by
    apply gauge_pow_twoPrimary' (aDivides.trans left_grade)
    have read : left.table ⟨.inl x,rfl⟩ ^ (2 ^ n : ℕ) = 1 := by
      rw [← leftShape]
      exact left.periodic _
    rw [leftPower,← map_pow,read,map_one]
  have rightPow (y : Fin r) : D.rightGauge y ^ (2 ^ (t+m) : ℕ) = 1 := by
    apply gauge_pow_twoPrimary' (bDivides.trans right_grade)
    have read : right.table ⟨.inr y,rfl⟩ ^ (2 ^ m : ℕ) = 1 := by
      rw [← rightShape]
      exact right.periodic _
    rw [rightPower,← map_pow,read,map_one]
  have extendOrder {z : L.K} {u : ℕ} (le : u ≤ s) (h : z ^ (2 ^ u : ℕ) = 1) :
      z ^ (2 ^ s : ℕ) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one h).trans (Nat.pow_dvd_pow 2 le))
  have entryPeriod (x : Fin l) (y : Fin r) : D.presentation.block x y ^ (2 ^ s : ℕ) = 1 := by
    change (D.leftGauge x * includeField (P.block x y) * D.rightGauge y) ^ (2 ^ s : ℕ) = 1
    rw [mul_pow,mul_pow,extendOrder (by dsimp [s]; omega) (leftPow x),
      extendOrder (by dsimp [s]; omega) (extendedPeriodic x y),
      extendOrder (by dsimp [s]; omega) (rightPow y),mul_one,mul_one]
  refine ⟨L,includeField,denotes,conjugation,sqrts,D,s,entryPeriod,?_,?_,?_,?_,V,W,transfer _ entryPeriod⟩
  · rw [aFrame]
    exact (aDivides.trans left_grade).trans (Nat.pow_dvd_pow 2 (by dsimp [s]; omega))
  · rw [bFrame]
    exact (bDivides.trans right_grade).trans (Nat.pow_dvd_pow 2 (by dsimp [s]; omega))
  · intro k
    rw [aFrame]
    exact asub k
  · intro k
    rw [bFrame]
    exact bsub k


end Framing

section Dyadic

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement SymPlGH.TwoSorted.ResidueBoundaryGadget SymPlGH.Bridge SymPlGH.Reduction.Exact
open SymPlGH.TwoSorted.TwinPhaseCompletionData
open scoped Matrix

abbrev V_rootedEntrance (F : ExactFieldPresentation) := valueBitEncoding F.toValueCodecPresentation

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (roots : ProductRootResources P)

local notation "ProductPalette" => productOneTablePresentation P R roots
local notation "ProductGrades" => productOneTableResiduePalette P R roots

set_option backward.isDefEq.respectTransparency false in
private def ProductRootResources.oneTable' : ProductRootResources ProductPalette := by
  refine ⟨roots.leftOrder,roots.leftPositive,?_,roots.rightOrder,roots.rightPositive,?_⟩
  · intro label x
    obtain ⟨_,_,_,_,leftValue,_⟩ := exists_productOneTableWords P R roots
    have value := congrFun (leftValue label) x
    rw [← value]
    exact gradedProductTable_rootOrZero _ _ roots.leftRootOrZero _ _
  · intro label y
    obtain ⟨_,_,_,_,_,rightValue⟩ := exists_productOneTableWords P R roots
    have value := congrFun (rightValue label) y
    rw [← value]
    exact gradedProductTable_rootOrZero _ _ roots.rightRootOrZero _ _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4500000 in
/-- A square dyadic Hadamard palette of finite raw type has a paid
finite-type cyclic chart. Actual product labels do not add boundary
rays. The alternative uses the physical odd outlet of this chart. The
framed orders divide the entry period of the chart. -/
theorem exists_paidDyadicProductCyclicFrame_atRoots
    (positive : 0 < q)
    (hadamard : (show Matrix (Fin q) (Fin q) ℂ from fun i j =>
      P.field.complexEmbedding (P.block i j)).IsHadamard)
    (finite : ∀ n (word : Fin n → Bool), (unmarkedRays R word).Finite)
    (t : ℕ) (leftDivides : R.leftOrder ∣ 2 ^ t) (rightDivides : R.rightOrder ∣ 2 ^ t)
    (periodic : ∀ i j, P.block i j ^ (2 ^ t : ℕ) = 1) :
    ∃ (L : ExactFieldPresentation) (embed : P.field.K →ₐ[ℚ] L.K),
      (∀ z, L.intoQbar (embed z) = P.field.intoQbar z) ∧
      (∃ conjugate : L.K →+* L.K, ∀ z, L.complexEmbedding (conjugate z) = star (L.complexEmbedding z)) ∧
      (∀ k ≤ q ^ 2, ∃ root : L.K, L.complexEmbedding root = balancedCopyScale k) ∧
      ∃ (frame : FramedProductData (Presentation.coefficientExtend ProductPalette embed.toRingHom)
          (ResiduePalette.coefficientExtend (P := ProductPalette) embed.toRingHom ProductGrades)) (s : ℕ)
        (cyclic : FramedCyclicPresentation frame (2 ^ s)),
        let palette := FramedCyclicPresentation.localPalette frame (2 ^ s)
        (frame.leftFramedOrder ∣ 2 ^ s ∧ frame.rightFramedOrder ∣ 2 ^ s) ∧
        cyclic.HasFiniteRawType ∧
        Nonempty (StructuredFiniteQuery (residueInputBits R) cyclic.inputBits
          (V_rootedEntrance P.field) (V_rootedEntrance cyclic.field) (residueValue R) cyclic.value) ∧
        ((HasLocalTagOneWord palette ∧ HasUnmarkedOddLeaf palette) ∨
          FramedCyclicPresentation.IsEvenDatum frame (2 ^ s)) := by
  have finiteProduct (n : ℕ) (word : Fin n → Bool) : (unmarkedRays (P := ProductPalette) ProductGrades word).Finite :=
    (finite n word).subset (unmarkedRays_productOneTable_subset P R roots word)
  obtain ⟨L,embed,denotes,conjugate,sqrts,frame,s,framePeriodic,leftFrame,rightFrame,_,_,_,_,transfer⟩ :=
    exists_overfieldDyadicFraming_of_finite_unmarkedUnaryRays_atRoots (q ^ 2)
      (ProductRootResources.oneTable' (R := R) roots)
      ⟨0,positive⟩ ⟨0,positive⟩ (finiteProduct 1 (fun _ => false)) (finiteProduct 1 (fun _ => true))
      t leftDivides rightDivides periodic
  have framedHadamard : (show Matrix (Fin q) (Fin q) ℂ from fun i j =>
      L.complexEmbedding (frame.presentation.block i j)).IsHadamard := by
    apply frame.complex_isHadamard positive
    change (show Matrix (Fin q) (Fin q) ℂ from fun i j =>
      L.complexEmbedding (embed (P.block i j))).IsHadamard
    have reads : (fun i j : Fin q => L.complexEmbedding (embed (P.block i j))) =
        (fun i j : Fin q => P.field.complexEmbedding (P.block i j)) := by
      funext i j
      exact congrArg qbarComplexEmbedding (denotes (P.block i j))
    rw [reads]
    exact hadamard
  obtain ⟨cyclic⟩ := frame.exists_cyclicPresentation (2 ^ s) positive (by positivity) framePeriodic framedHadamard
  exact ⟨L,embed,denotes,conjugate,sqrts,frame,s,cyclic,⟨leftFrame,rightFrame⟩,
    cyclic.finiteRawType_iff_local.mpr (fun n word => (transfer n word).mpr (finiteProduct n word)),
    exists_productWordToCyclicFiniteQuery roots embed frame _ cyclic,
    dyadicLocal_odd_or_even frame positive s framePeriodic framedHadamard leftFrame rightFrame⟩

end Dyadic

end SymPlGH.TwoSorted

namespace SymPlGH.TwoSorted.TwoPrimaryMarkLift

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement SymPlGH.TwoSorted.ResidueBoundaryGadget SymPlGH.Bridge SymPlGH.Reduction.Exact
open SymPlGH.TwoSorted.TwinPhaseCompletionData
open scoped BigOperators Matrix

abbrev V_rootedEntrance (F : ExactFieldPresentation) := valueBitEncoding F.toValueCodecPresentation

variable {q m n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : TwoPrimaryMarkLift (m := m) (n := n) P R}

set_option maxHeartbeats 5200000 in
/-- Compose the paid projection with the retained dyadic frame
construction. The output is an even datum or has an actual odd outlet;
its framed orders divide its entry period. -/
theorem exists_cyclicEntrance_of_twoPrimaryQuery_atRoots
    (projection : StructuredFiniteQuery (residueInputBits R) (residueInputBits D.inducedGrading)
      (V_rootedEntrance P.field) (V_rootedEntrance P.field) (residueValue R) (residueValue (P := D.inducedPalette) D.inducedGrading))
    (roots : ∀ side, ShoreMarkRoots P side D.period.fullPeriod) (positive : 0 < q)
    (finite : ∀ arity (word : Fin arity → Bool), (unmarkedRays R word).Finite) :
    let rootResources := D.inducedProductRoots roots
    ∃ (L : ExactFieldPresentation) (embed : P.field.K →ₐ[ℚ] L.K),
      (∀ z, L.intoQbar (embed z) = P.field.intoQbar z) ∧
      (∃ conjugate : L.K →+* L.K, ∀ z, L.complexEmbedding (conjugate z) = star (L.complexEmbedding z)) ∧
      (∀ k ≤ n ^ 2, ∃ root : L.K, L.complexEmbedding root = balancedCopyScale k) ∧
      ∃ (frame : FramedProductData ((D.productPresentation rootResources).coefficientExtend embed.toRingHom)
          (ResiduePalette.coefficientExtend (P := D.productPresentation rootResources) embed.toRingHom
            (D.productGrading rootResources))) (s : ℕ)
        (cyclic : FramedCyclicPresentation frame (2 ^ s)),
        let palette := FramedCyclicPresentation.localPalette frame (2 ^ s)
        (frame.leftFramedOrder ∣ 2 ^ s ∧ frame.rightFramedOrder ∣ 2 ^ s) ∧
        cyclic.HasFiniteRawType ∧
        Nonempty (StructuredFiniteQuery (residueInputBits R) cyclic.inputBits
          (V_rootedEntrance P.field) (V_rootedEntrance cyclic.field) (residueValue R) cyclic.value) ∧
        ((HasLocalTagOneWord palette ∧ HasUnmarkedOddLeaf palette) ∨
          FramedCyclicPresentation.IsEvenDatum frame (2 ^ s)) := by
  let rootResources := D.inducedProductRoots roots
  have targetPositive : 0 < n := Nat.zero_lt_of_lt (D.powered.rowNumber ⟨0,positive⟩).2.isLt
  have entryDivides : 2 ^ D.entryExponent ∣ D.period.twoPeriod := Nat.pow_dvd_pow _ D.entryExponent_le
  have periodic (i j : Fin n) : D.inducedPalette.block i j ^ D.period.twoPeriod = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one (D.projectedBlock_entryRoot i j)).trans entryDivides)
  have targetFinite (arity : ℕ) (word : Fin arity → Bool) :
      (unmarkedRays D.inducedGrading word).Finite :=
    Open.finite_unmarkedRays_of_source D positive (finite arity word)
  have leftDivides : D.inducedGrading.leftOrder ∣ D.period.twoPeriod :=
    D.period.projectedOrder_dvd_twoPeriod _
  have rightDivides : D.inducedGrading.rightOrder ∣ D.period.twoPeriod :=
    D.period.projectedOrder_dvd_twoPeriod _
  obtain ⟨L,embed,denotes,star,sqrts,frame,s,cyclic,orders,raw,⟨forward⟩,shape⟩ :=
    exists_paidDyadicProductCyclicFrame_atRoots rootResources targetPositive
      (D.projectedBlock_isHadamard targetPositive) targetFinite D.period.twoExponent leftDivides rightDivides periodic
  exact ⟨L,embed,denotes,star,sqrts,frame,s,cyclic,orders,raw,⟨forward.comp projection⟩,shape⟩

end SymPlGH.TwoSorted.TwoPrimaryMarkLift

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement (ghFieldAnswerToPublic ghPublicAnswerReader
  ghFieldAnswerToPublic_run ghPublicAnswerReader_run)
open SymPlGH.TwoSorted.DerivativeCube.Tied SymPlGH.Core SymPlGH.TwoSorted.TwoPrimaryMarkLift
open SymPlGH.TwoSorted.ResidueBoundaryGadget SymPlGH.Bridge SymPlGH.Reduction.Exact
open scoped Classical Matrix

variable {F : ExactFieldPresentation} {l r q m n : ℕ}
  (D : TwinPhaseCompletionData F l r q q)
  (A : Matrix (Fin m) (Fin m) F.K) (C : Matrix (Fin n) (Fin n) F.K)
  (row column : Fin q ≃ Fin m × Fin n)
  {G : Type} [CommGroup G] [Fintype G]

local notation "P" => D.normalizedCompletedPresentation
local notation "R" => D.normalizedCompletedPalette


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4100000 in
/-- The primary entrance of Section 11 under finite raw type alone:
the moment laws of Theorem 10.1, the split of Theorem 9.2 with nontrivial odd
part, and finite unmarked rays of the normalized palette give a two-power
cyclic presentation with finite raw type whose framed orders divide its entry
period, a query from the public block, and the odd/even alternative
(Lemma 15.5 and Section 14). -/
theorem exists_paidCyclicEntrance_of_momentLaws_atRoots
    (positive : 0 < q)
    (oddPeriod : ℕ) (oddPeriodOdd : Odd oddPeriod) (t : ℕ)
    (tensor : ∀ i j, D.core i j = A (row i).1 (column j).1 * C (row i).2 (column j).2)
    (outerRoots : ∀ i j, A i j ^ oddPeriod = 1)
    (innerRoots : ∀ i j, C i j ^ (2 ^ t : ℕ) = 1)
    (hadC : (C.map F.complexEmbedding).IsHadamard)
    (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ))
    (odd : Odd (Nat.card G))
    (read : ∀ i j, F.complexEmbedding (A i j) = (oddColumns j (oddRows i) : ℂ))
    (parentPeriod : D.period ∣ oddPeriod * 2 ^ t)
    (roots : ∀ side d i, D.normalizedMomentAt side d i = 0 ∨
      D.normalizedMomentAt side d i ^ (oddPeriod * 2 ^ t) = 1)
    (laws : D.MomentLaws row column oddRows oddColumns oddPeriod t)
    (wide : 1 < oddPeriod)
    (finite : ∀ arity (word : Fin arity → Bool), (unmarkedRays R word).Finite) :
    ∃ (q' : ℕ) (P' : Presentation q' q') (R' : ResiduePalette P') (frame : FramedProductData P' R')
      (s : ℕ) (cyclic : FramedCyclicPresentation frame (2 ^ s)),
        FramedProductData.ConjugationRoots frame ∧
        (frame.leftFramedOrder ∣ 2 ^ s ∧ frame.rightFramedOrder ∣ 2 ^ s) ∧
        cyclic.HasFiniteRawType ∧
        Nonempty (StructuredFiniteQuery SymPlGH.GHStatement.publicInputBits.toFinEncoding cyclic.inputBits
          (V_rootedEntrance F) (V_rootedEntrance cyclic.field)
          (SymPlGH.GHStatement.value D.originalPresentation.symmetricBlockPresentation) cyclic.value) ∧
        ((HasLocalTagOneWord (FramedCyclicPresentation.localPalette frame (2 ^ s)) ∧
            HasUnmarkedOddLeaf (FramedCyclicPresentation.localPalette frame (2 ^ s))) ∨
          FramedCyclicPresentation.IsEvenDatum frame (2 ^ s)) := by
  obtain ⟨lift, original, fields, marks, two, part, _, oddBlock, -, -, -, wholeRoots, markRoots,
      wordRead, left, right⟩ :=
    D.exists_twoPrimaryOddWordCertificates_of_momentLaws A C row column positive oddPeriod oddPeriodOdd t
      tensor outerRoots innerRoots hadC oddRows oddColumns odd read parentPeriod roots laws wide
      (fun side => finite 2 (fun _ => side))
  have edgeRead (a b : Fin m) :
      F.complexEmbedding (original.oddBlock a b) = (oddColumns b (oddRows a) : ℂ) := by
    rw [oddBlock, read]
  have edgeRoots (a b : Fin m) : original.oddBlock a b ^ lift.period.oddPart = 1 := by
    rw [oddBlock, part, outerRoots]
  have markPeriod (side : Bool) (mark : ShoreMark P side) (a : Fin m) :
      marks side mark a = 0 ∨ marks side mark a ^ lift.period.oddPart = 1 := by
    rw [part]
    exact markRoots side mark a
  obtain ⟨query, _⟩ := exists_reverseFiniteQuery_of_characterMarks fields oddRows oddColumns
    (part.symm ▸ wide) edgeRead edgeRoots wholeRoots marks markPeriod wordRead left right
  obtain ⟨L, embed, preserves, adjoint, sqrts, frame, s, cyclic, orders, raw, ⟨paid⟩, branch⟩ :=
    exists_cyclicEntrance_of_twoPrimaryQuery_atRoots query wholeRoots positive finite
  let source := D.publicToNormalizedCompletionFiniteQuery.recodeValues
    (ghFieldAnswerToPublic F) (ghPublicAnswerReader F) (ghFieldAnswerToPublic_run F) (ghPublicAnswerReader_run F)
  let words := (singleToWordResidueFiniteQuery P R).recodeValues
    (ghFieldAnswerToPublic F) (ghPublicAnswerReader F) (ghFieldAnswerToPublic_run F) (ghPublicAnswerReader_run F)
  exact ⟨_, _, _, frame, s, cyclic, ⟨adjoint, sqrts⟩, orders, raw, ⟨paid.comp (words.comp source)⟩, branch⟩

end SymPlGH.TwoSorted.TwinPhaseCompletionData
