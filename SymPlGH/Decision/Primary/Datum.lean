module

public import SymPlGH.Structure.Primary.MomentLaws
public import SymPlGH.Problem.Cyclic.CyclicFramedPresentation

/-!
# The cyclic datum of Theorem 11.1

Theorem 11.1 (its output): the cyclic datum `D` with edge `C` and the fields `f_j` of the
generated pairs, with no gauge and no shift.

* `trivialFrame`, `productTrivialFrame`, `trivialFrame_leftRoots`, `trivialFrame_rightRoots`: the
  frame with unit gauges and framed orders equal to the grade orders; its fields keep the root
  order of the palette.
* `numberedMarkTable_eq_momentAt`, `projectedField_eq_pow`, `projectedField_eq_zero`,
  `inducedGrading_shoreOrder`, `inducedGrading_shoreGrade`: for every lift with unit gauges numbered
  by the split, the induced palette is determined by the moments: its block is `C`, the projected
  field of a mark is `W(a, x)^p` at any nonzero moment entry (`p ≡ 0` modulo the odd period,
  `p ≡ 1` modulo `2^t`) and `0` where the moment column vanishes, and its grades are the degree
  residues modulo `gcd(gradeOrder, 2^t)`.
* `primaryLift`, `primaryOriginal`, `primaryLift_spec`, `primaryLift_number`, `primaryLift_gauge`:
  the lift of `exists_twoPrimaryMarkLift_of_momentLaws` at the moment-law data.
* `primaryProductRoots`, `primaryFrame`, `primaryFrame_block`: the trivial frame of the one-table
  product palette of the induced palette; its block is `C`.
* `primaryField`, `primaryEmbed`, `primaryRoot`, `primaryCyclic`: the cyclic presentation over
  `primaryFrame` at entry period `2^t` and tag period `2^(t+1)`, read in an exact extension
  containing `√n`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Primary

open SymPlGH.TwoSorted PlanarCounting.Statement
open scoped Classical

section Trivial

variable {l r : ℕ} (P : Presentation l r) (R : ResiduePalette P)

/-- **The trivial frame**: unit gauges, framed orders equal to the grade orders. -/
def trivialFrame (leftRootOrder : ℕ) (leftRootPositive : 0 < leftRootOrder)
    (leftRootOrZero : ∀ mark : Fin P.leftFields.length, ∀ x : Fin l,
      P.leftFields.get mark x = 0 ∨ P.leftFields.get mark x ^ leftRootOrder = 1)
    (rightRootOrder : ℕ) (rightRootPositive : 0 < rightRootOrder)
    (rightRootOrZero : ∀ mark : Fin P.rightFields.length, ∀ y : Fin r,
      P.rightFields.get mark y = 0 ∨ P.rightFields.get mark y ^ rightRootOrder = 1) :
    FramedProductData P R where
  leftRootOrder := leftRootOrder
  leftRootPositive := leftRootPositive
  leftRootOrZero := leftRootOrZero
  rightRootOrder := rightRootOrder
  rightRootPositive := rightRootPositive
  rightRootOrZero := rightRootOrZero
  leftGauge := fun _ => 1
  rightGauge := fun _ => 1
  leftPeriod := R.leftOrder
  rightPeriod := R.rightOrder
  leftPeriodPositive := R.leftPositive
  rightPeriodPositive := R.rightPositive
  leftOriginalPeriod := dvd_refl _
  rightOriginalPeriod := dvd_refl _
  leftGaugeOrder := fun _ => one_pow _
  rightGaugeOrder := fun _ => one_pow _
  leftFramedOrder := R.leftOrder
  rightFramedOrder := R.rightOrder
  leftFramedPositive := R.leftPositive
  rightFramedPositive := R.rightPositive
  leftFramedDivides := dvd_refl _
  rightFramedDivides := dvd_refl _

end Trivial

section Product

variable {l r : ℕ} (P : Presentation l r) (R : ResiduePalette P) (H : ProductRootResources P)

/-- Every left field of the product-one table is zero or a root of unity at each row. -/
theorem productOneTable_leftRootOrZero (mark : Fin (productOneTablePresentation P R H).leftFields.length)
    (x : Fin l) : (productOneTablePresentation P R H).leftFields.get mark x = 0 ∨
      (productOneTablePresentation P R H).leftFields.get mark x ^ H.leftOrder = 1 := by
  obtain ⟨leftWord, _, _, _, leftValue, _⟩ := exists_productOneTableWords P R H
  rw [← congrFun (leftValue mark) x]
  exact gradedProductTable_rootOrZero _ _ H.leftRootOrZero _ _

/-- Every right field of the product-one table is zero or a root of unity at each column. -/
theorem productOneTable_rightRootOrZero (mark : Fin (productOneTablePresentation P R H).rightFields.length)
    (y : Fin r) : (productOneTablePresentation P R H).rightFields.get mark y = 0 ∨
      (productOneTablePresentation P R H).rightFields.get mark y ^ H.rightOrder = 1 := by
  obtain ⟨_, rightWord, _, _, _, rightValue⟩ := exists_productOneTableWords P R H
  rw [← congrFun (rightValue mark) y]
  exact gradedProductTable_rootOrZero _ _ H.rightRootOrZero _ _

/-- The trivial frame of a one-table product palette. -/
def productTrivialFrame :
    FramedProductData (productOneTablePresentation P R H) (productOneTableResiduePalette P R H) :=
  trivialFrame _ _ H.leftOrder H.leftPositive (productOneTable_leftRootOrZero P R H)
    H.rightOrder H.rightPositive (productOneTable_rightRootOrZero P R H)

set_option backward.isDefEq.respectTransparency false in
/-- The fields of a trivially framed palette are roots of unity of the original root order, or
zero. -/
theorem trivialFrame_leftRoots {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    (lo : ℕ) (lp : 0 < lo) (lroots : ∀ mark : Fin P.leftFields.length, ∀ x : Fin l,
      P.leftFields.get mark x = 0 ∨ P.leftFields.get mark x ^ lo = 1)
    (ro : ℕ) (rp : 0 < ro) (rroots : ∀ mark : Fin P.rightFields.length, ∀ y : Fin r,
      P.rightFields.get mark y = 0 ∨ P.rightFields.get mark y ^ ro = 1)
    (mark : Fin (trivialFrame P R lo lp lroots ro rp rroots).presentation.leftFields.length)
    (x : Fin l) :
    (trivialFrame P R lo lp lroots ro rp rroots).presentation.leftFields.get mark x = 0 ∨
      (trivialFrame P R lo lp lroots ro rp rroots).presentation.leftFields.get mark x ^ lo = 1 := by
  obtain ⟨degree, word, _, _, read⟩ := framedProductFieldLabel_hasWordWitness P.leftFields
    R.leftOrder R.leftPositive (fun mark => ⟨R.left_grade mark, R.leftGrade_lt mark⟩) lo lp lroots
    (fun _ => (1 : P.field.K)) R.leftOrder R.leftOrder mark
  have hval : (trivialFrame P R lo lp lroots ro rp rroots).presentation.leftFields.get mark x =
      gradedProductTable P.leftFields word x := by
    have := congrFun read x
    simp only [framedNormalizedTable, inv_one, one_pow, one_mul] at this
    exact this
  rw [hval]
  exact gradedProductTable_rootOrZero _ _ lroots _ _

set_option backward.isDefEq.respectTransparency false in
/-- The right fields of the trivial frame are zero or roots of unity of order dividing `ro`. -/
theorem trivialFrame_rightRoots {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    (lo : ℕ) (lp : 0 < lo) (lroots : ∀ mark : Fin P.leftFields.length, ∀ x : Fin l,
      P.leftFields.get mark x = 0 ∨ P.leftFields.get mark x ^ lo = 1)
    (ro : ℕ) (rp : 0 < ro) (rroots : ∀ mark : Fin P.rightFields.length, ∀ y : Fin r,
      P.rightFields.get mark y = 0 ∨ P.rightFields.get mark y ^ ro = 1)
    (mark : Fin (trivialFrame P R lo lp lroots ro rp rroots).presentation.rightFields.length)
    (y : Fin r) :
    (trivialFrame P R lo lp lroots ro rp rroots).presentation.rightFields.get mark y = 0 ∨
      (trivialFrame P R lo lp lroots ro rp rroots).presentation.rightFields.get mark y ^ ro = 1 := by
  obtain ⟨degree, word, _, _, read⟩ := framedProductFieldLabel_hasWordWitness P.rightFields
    R.rightOrder R.rightPositive (fun mark => ⟨R.right_grade mark, R.rightGrade_lt mark⟩) ro rp rroots
    (fun _ => (1 : P.field.K)) R.rightOrder R.rightOrder mark
  have hval : (trivialFrame P R lo lp lroots ro rp rroots).presentation.rightFields.get mark y =
      gradedProductTable P.rightFields word y := by
    have := congrFun read y
    simp only [framedNormalizedTable, inv_one, one_pow, one_mul] at this
    exact this
  rw [hval]
  exact gradedProductTable_rootOrZero _ _ rroots _ _

end Product

section Pinned

variable {F : ExactFieldPresentation} {l r q m n : ℕ}
  (D : TwinPhaseCompletionData F l r q q)
  (L : TwoPrimaryMarkLift (m := m) (n := n) D.normalizedCompletedPresentation
    D.normalizedCompletedPalette)

/-- The degree residue named by a mark of the normalized palette. -/
def momentMarkDegree : (side : Bool) → ShoreMark D.normalizedCompletedPresentation side → ℕ
  | false, mark => mark.val
  | true, mark => mark.val

set_option backward.isDefEq.respectTransparency false in
/-- A mark of the normalized palette is the normalized moment at its degree residue. -/
theorem numberedMarkTable_eq_momentAt (side : Bool)
    (mark : ShoreMark D.normalizedCompletedPresentation side) (i : Fin q) :
    numberedMarkTable D.normalizedCompletedPresentation side mark i =
      D.normalizedMomentAt side (momentMarkDegree D side mark) i := by
  cases side
  · let d := Fin.cast D.normalizedCompleted_leftFields_length mark
    change (List.ofFn D.normalizedLeftMoment).get (Fin.cast List.length_ofFn.symm d) i =
      D.normalizedLeftMoment (D.degreeResidue d.val) i
    rw [List.get_ofFn]
    congr 1
    exact Fin.ext ((Nat.mod_eq_of_lt d.isLt).symm)
  · let d := Fin.cast D.normalizedCompleted_rightFields_length mark
    change (List.ofFn D.normalizedRightMoment).get (Fin.cast List.length_ofFn.symm d) i =
      D.normalizedRightMoment (D.degreeResidue d.val) i
    rw [List.get_ofFn]
    congr 1
    exact Fin.ext ((Nat.mod_eq_of_lt d.isLt).symm)

variable {row column : Fin q ≃ Fin m × Fin n} {oddPeriod t : ℕ}

/-- **The projected fields are the two-power factors of the moments**, for every lift with unit
gauges numbered by the split: at a nonzero moment entry `W(a, x)`, the projected field at `x` is
`W(a, x)^p` for any `p ≡ 0` modulo the odd period and `p ≡ 1` modulo `2^t`. -/
theorem projectedField_eq_pow
    (number : ∀ side, (L.powered.onShore side).rowNumber = if side then column else row)
    (gauge : ∀ side i, L.gauge side i = 1)
    (two : L.period.twoExponent = t) (oddEq : L.period.oddPart = oddPeriod)
    (roots : ∀ side d i, D.normalizedMomentAt side d i = 0 ∨
      D.normalizedMomentAt side d i ^ (oddPeriod * 2 ^ t) = 1)
    {p : ℕ} (oddDvd : oddPeriod ∣ p) (twoMod : p ≡ 1 [MOD 2 ^ t])
    (side : Bool) (mark : ShoreMark D.normalizedCompletedPresentation side) (a : Fin m) (x : Fin n)
    (live : D.normalizedMomentAt side (momentMarkDegree D side mark)
      ((if side then column else row).symm (a, x)) ≠ 0) :
    L.projectedField side mark x = D.normalizedMomentAt side (momentMarkDegree D side mark)
      ((if side then column else row).symm (a, x)) ^ p := by
  have hW := numberedMarkTable_eq_momentAt D side mark ((if side then column else row).symm (a, x))
  have liveW : numberedMarkTable D.normalizedCompletedPresentation side mark
      ((if side then column else row).symm (a, x)) ≠ 0 := fun z => live (hW ▸ z)
  have rootW : numberedMarkTable D.normalizedCompletedPresentation side mark
      ((if side then column else row).symm (a, x)) ^ (oddPeriod * 2 ^ t) = 1 :=
    hW ▸ (roots side _ _).resolve_left live
  have h := L.fieldRead side mark a x
  rw [number side] at h
  have g1 := gauge side ((if side then column else row).symm (a, x))
  simp only [TwoPrimaryMarkLift.gauge] at g1
  rw [g1, one_pow, mul_one] at h
  have phaseOne : L.phase side x = 1 := gauge side _
  simp only [TwoPrimaryMarkLift.phase] at phaseOne
  have inSupp : a ∈ L.discardedSupport side mark := by
    by_contra out
    rw [ite_eq_right out] at h
    exact liveW (pow_eq_zero_iff L.period.power_pos.ne' |>.mp h)
  rw [ite_eq_left inSupp, phaseOne, one_pow, mul_one] at h
  have coprime : Nat.Coprime oddPeriod (2 ^ t) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_comm.mp (Nat.prime_two.coprime_iff_not_dvd.mpr
      (oddEq ▸ L.period.odd).not_two_dvd_nat)))
  have modeq : L.period.power ≡ p [MOD oddPeriod * 2 ^ t] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul coprime).mp
    constructor
    · have h1 : L.period.power ≡ 0 [MOD oddPeriod] :=
        Nat.modEq_zero_iff_dvd.mpr (oddEq ▸ L.period.odd_dvd_power)
      exact h1.trans (Nat.modEq_zero_iff_dvd.mpr oddDvd).symm
    · exact (two ▸ L.period.power_mod_two).trans twoMod.symm
  have e2 := pow_eq_pow_of_modEq modeq rootW
  exact h.symm.trans (e2.trans (congrArg (· ^ p) hW))

/-- At a two-power label with no nonzero moment entry the projected field vanishes. -/
theorem projectedField_eq_zero
    (number : ∀ side, (L.powered.onShore side).rowNumber = if side then column else row)
    (gauge : ∀ side i, L.gauge side i = 1)
    (side : Bool) (mark : ShoreMark D.normalizedCompletedPresentation side) (x : Fin n)
    (dead : ∀ a, D.normalizedMomentAt side (momentMarkDegree D side mark)
      ((if side then column else row).symm (a, x)) = 0) :
    L.projectedField side mark x = 0 := by
  obtain ⟨a, ha⟩ := L.discardedNonempty side mark
  have deadW : numberedMarkTable D.normalizedCompletedPresentation side mark
      ((if side then column else row).symm (a, x)) = 0 :=
    (numberedMarkTable_eq_momentAt D side mark _).trans (dead a)
  have h := L.fieldRead side mark a x
  rw [number side] at h
  have g1 := gauge side ((if side then column else row).symm (a, x))
  simp only [TwoPrimaryMarkLift.gauge] at g1
  have phaseOne : L.phase side x = 1 := gauge side _
  simp only [TwoPrimaryMarkLift.phase] at phaseOne
  rw [g1, one_pow, mul_one, deadW, zero_pow L.period.power_pos.ne', ite_eq_left ha, phaseOne,
    one_pow, mul_one] at h
  exact h.symm

/-- **The grades of the induced palette**: the order is `gcd(gradeOrder, 2^t)` on both shores and a
generator has the degree residue of its mark reduced modulo that order. -/
theorem inducedGrading_shoreOrder (two : L.period.twoExponent = t) (side : Bool) :
    L.inducedGrading.shoreOrder side = Nat.gcd D.gradeOrder (2 ^ t) := by
  cases side <;>
  · change Nat.gcd _ (2 ^ L.period.twoExponent) = _
    rw [two]
    rfl

/-- The induced grade of a shore mark is its moment degree modulo the grade order. -/
theorem inducedGrading_shoreGrade (side : Bool)
    (mark : ShoreMark L.inducedPalette side) :
    L.inducedGrading.shoreGrade side mark =
      momentMarkDegree D side (L.sourceLabel side mark) % D.gradeOrder %
        L.inducedGrading.shoreOrder side := by
  cases side <;> rfl

end Pinned

section Lift

variable {F : ExactFieldPresentation} {l r q m n : ℕ}
  (D : TwinPhaseCompletionData F l r q q)
  (A : Matrix (Fin m) (Fin m) F.K) (C : Matrix (Fin n) (Fin n) F.K)
  (row column : Fin q ≃ Fin m × Fin n)
  {G : Type} [CommGroup G]
  (positive : 0 < q) (oddPeriod : ℕ) (oddPeriodOdd : Odd oddPeriod) (t : ℕ)
  (tensor : ∀ i j, D.core i j = A (row i).1 (column j).1 * C (row i).2 (column j).2)
  (outerRoots : ∀ i j, A i j ^ oddPeriod = 1)
  (innerRoots : ∀ i j, C i j ^ (2 ^ t : ℕ) = 1)
  (hadC : (C.map F.complexEmbedding).IsHadamard)
  (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ))
  (parentPeriod : D.period ∣ oddPeriod * 2 ^ t)
  (roots : ∀ side d i, D.normalizedMomentAt side d i = 0 ∨
    D.normalizedMomentAt side d i ^ (oddPeriod * 2 ^ t) = 1)
  (laws : D.MomentLaws row column oddRows oddColumns oddPeriod t)

include positive oddPeriodOdd tensor outerRoots innerRoots hadC parentPeriod roots laws

/-- The completed data have a primary lift with the given period, blocks and splits. -/
theorem exists_primaryLift :
    ∃ (lift : TwoPrimaryMarkLift (m := m) (n := n) D.normalizedCompletedPresentation
        D.normalizedCompletedPalette) (original : TwoPrimaryOriginalBlock lift),
      lift.period.twoExponent = t ∧ lift.period.oddPart = oddPeriod ∧
      lift.projectedBlock = C ∧ original.oddBlock = A ∧
      (∀ side i, lift.discarded side i = ((if side then column else row) i).1) ∧
      (∀ side i, lift.retained side i = ((if side then column else row) i).2) ∧
      (∀ side i, original.gauge side i = 1) ∧
      ∀ side, ShoreMarkRoots D.normalizedCompletedPresentation side lift.period.fullPeriod :=
  D.exists_twoPrimaryMarkLift_of_momentLaws A C row column positive oddPeriod oddPeriodOdd t
    tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws

/-- **The lift of the moment-law data** (Theorem 11.1). -/
def primaryLift : TwoPrimaryMarkLift (m := m) (n := n) D.normalizedCompletedPresentation
    D.normalizedCompletedPalette :=
  Classical.choose (exists_primaryLift D A C row column positive oddPeriod oddPeriodOdd t
    tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws)

/-- The original block of the lift. -/
def primaryOriginal : TwoPrimaryOriginalBlock
    (primaryLift D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots
      hadC oddRows oddColumns parentPeriod roots laws) :=
  Classical.choose (Classical.choose_spec (exists_primaryLift D A C row column positive oddPeriod
    oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws))

/-- The primary lift has two-exponent `t` and odd part `oddPeriod`, projected block `C`, original
    odd block `A`, discarded and retained coordinates given by the splits `row` and `column`, unit
    gauges on the original, and shore marks that are roots of unity of the full period. -/
theorem primaryLift_spec :
    let lift := primaryLift D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots
      innerRoots hadC oddRows oddColumns parentPeriod roots laws
    let original := primaryOriginal D A C row column positive oddPeriod oddPeriodOdd t tensor
      outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws
    lift.period.twoExponent = t ∧ lift.period.oddPart = oddPeriod ∧
      lift.projectedBlock = C ∧ original.oddBlock = A ∧
      (∀ side i, lift.discarded side i = ((if side then column else row) i).1) ∧
      (∀ side i, lift.retained side i = ((if side then column else row) i).2) ∧
      (∀ side i, original.gauge side i = 1) ∧
      ∀ side, ShoreMarkRoots D.normalizedCompletedPresentation side lift.period.fullPeriod :=
  Classical.choose_spec (Classical.choose_spec (exists_primaryLift D A C row column positive
    oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod
    roots laws))

/-- The lift is numbered by the split on both shores. -/
theorem primaryLift_number (side : Bool) :
    ((primaryLift D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws).powered.onShore side).rowNumber = if side then column else row :=
  Equiv.ext fun i => Prod.ext ((primaryLift_spec D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws).2.2.2.2.1 side i)
    ((primaryLift_spec D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws).2.2.2.2.2.1 side i)

/-- The lift has unit gauges on both shores. -/
theorem primaryLift_gauge (side : Bool) (i : Fin q) :
    (primaryLift D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws).gauge side i = 1 := by
  rw [← (primaryOriginal D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws).gauge_projection side i,
    (primaryLift_spec D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws).2.2.2.2.2.2.1 side i, one_pow]

/-- The root bounds of the induced palette of the lift. -/
def primaryProductRoots : ProductRootResources (primaryLift D A C row column positive oddPeriod
    oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots
    laws).inducedPalette :=
  (primaryLift D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots
    hadC oddRows oddColumns parentPeriod roots laws).inducedProductRoots
    (primaryLift_spec D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots
      innerRoots hadC oddRows oddColumns parentPeriod roots laws).2.2.2.2.2.2.2

/-- **The frame of the cyclic datum**: the trivial frame of the one-table product palette of the
induced palette of the lift. -/
def primaryFrame :=
  productTrivialFrame _ (primaryLift D A C row column positive oddPeriod oddPeriodOdd t tensor
    outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws).inducedGrading
    (primaryProductRoots D A C row column positive oddPeriod oddPeriodOdd t
    tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws)

/-- The blocks of the primary frame are the listed products of roots and Hadamard entries. -/
theorem primaryFrame_block (i j : Fin n) :
    (primaryFrame D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots
      hadC oddRows oddColumns parentPeriod roots laws).presentation.block i j = C i j := by
  have h := (primaryLift_spec D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots
    innerRoots hadC oddRows oddColumns parentPeriod roots laws).2.2.1
  change 1 * (primaryLift D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots
    innerRoots hadC oddRows oddColumns parentPeriod roots laws).projectedBlock i j * 1 = C i j
  rw [h]
  change (1 : F.K) * C i j * 1 = C i j
  ring

/-- The block of the primary frame is Hadamard. -/
theorem primaryFrame_hadamard :
    (show Matrix (Fin n) (Fin n) ℂ from fun i j =>
      F.complexEmbedding ((primaryFrame D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws).presentation.block i j)).IsHadamard := by
  convert hadC using 1
  funext i j
  exact congrArg F.complexEmbedding (primaryFrame_block D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws i j)

/-- The two-period of the primary lift is `2^t`. -/
theorem primary_two_period :
    (primaryLift D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws).period.twoPeriod = 2 ^ t := by
  change 2 ^ _ = _
  rw [(primaryLift_spec D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws).1]

/-- The primary frame has a normalization over an extension containing `√n` with unitary normalized
    block. -/
theorem exists_primaryNormalization :
    ∃ (L : ExactFieldPresentation)
      (embed : (primaryFrame D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws).presentation.field.K →ₐ[ℚ] L.K) (root : L.K),
      (∀ x, L.intoQbar (embed x) = F.intoQbar x) ∧
      L.complexEmbedding root = (Real.sqrt (n : ℝ) : ℂ) ∧
      (show Matrix (Fin n) (Fin n) ℂ from fun i j =>
        L.complexEmbedding ((((primaryFrame D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws).presentation.coefficientExtend
          embed.toRingHom).edgeScaled root⁻¹).block i j)) ∈ unitary (Matrix (Fin n) (Fin n) ℂ) := by
  have npos : 0 < n := Nat.zero_lt_of_lt (row ⟨0, positive⟩).2.isLt
  obtain ⟨L, embed, root, preserve, read, unitary, _, _⟩ :=
    ((primaryFrame D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws).residuePalette.phaseLoosened (2 ^ t)).exists_cyclicUnitaryNormalization
      npos (primaryFrame_hadamard D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws)
  exact ⟨L, embed, root, preserve, read, unitary⟩

/-- The field of the cyclic datum: an exact extension containing `√n`. -/
def primaryField : ExactFieldPresentation :=
  Classical.choose (exists_primaryNormalization D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws)

/-- The embedding into the field of the cyclic datum. -/
def primaryEmbed : (primaryFrame D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws).presentation.field.K →ₐ[ℚ]
    (primaryField D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws).K :=
  Classical.choose (Classical.choose_spec (exists_primaryNormalization D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws))

/-- The square root of `n` in the field of the cyclic datum. -/
def primaryRoot : (primaryField D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws).K :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    (exists_primaryNormalization D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws)))

/-- The chosen normalization is compatible with the embedding, sends the root to `√n` and has
    unitary normalized block. -/
theorem primaryNormalization_spec :
    (∀ x, (primaryField D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws).intoQbar (primaryEmbed D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws x) = F.intoQbar x) ∧
      (primaryField D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws).complexEmbedding (primaryRoot D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws) = (Real.sqrt (n : ℝ) : ℂ) ∧
      (show Matrix (Fin n) (Fin n) ℂ from fun i j =>
        (primaryField D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws).complexEmbedding ((((primaryFrame D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws).presentation.coefficientExtend
          (primaryEmbed D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws).toRingHom).edgeScaled (primaryRoot D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws)⁻¹).block i j)) ∈
        unitary (Matrix (Fin n) (Fin n) ℂ) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (exists_primaryNormalization D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws)))

/-- **The cyclic datum of Theorem 11.1** (its output): the trivially framed
product palette of the lift, entry period `2^t`, tag period `2^(t+1)`, read in an exact extension
containing `√n`. -/
def primaryCyclic : FramedCyclicPresentation (primaryFrame D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws) (2 ^ t) where
  entryPositive := by positivity
  entryPeriodic i j := by
    rw [primaryFrame_block]
    exact innerRoots i j
  tagPeriod := 2 ^ (t + 1)
  two_le := by
    have : 2 ^ 1 ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa only [pow_one] using this
  even := ⟨2 ^ t, by ring⟩
  entryDivides := Nat.pow_dvd_pow 2 (Nat.le_succ t)
  leftDivides := by
    change Nat.gcd _ (primaryLift D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws).period.twoPeriod ∣ _
    rw [primary_two_period]
    exact (Nat.gcd_dvd_right _ _).trans (Nat.pow_dvd_pow 2 (Nat.le_succ t))
  rightDivides := by
    change Nat.gcd _ (primaryLift D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws).period.twoPeriod ∣ _
    rw [primary_two_period]
    exact (Nat.gcd_dvd_right _ _).trans (Nat.pow_dvd_pow 2 (Nat.le_succ t))
  leftRoots mark x := by
    have h := trivialFrame_leftRoots (R := (primaryLift D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws).productGrading
      (primaryProductRoots D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws)) _ _ _ _ _ _ mark x
    rcases h with z | p
    · exact .inl z
    · right
      change _ ^ (primaryLift D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws).period.twoPeriod = 1 at p
      rw [primary_two_period] at p
      have p' : (primaryFrame D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws).presentation.leftFields.get mark x ^ 2 ^ t = 1 := p
      rw [pow_succ, pow_mul, p', one_pow]
  rightRoots mark y := by
    have h := trivialFrame_rightRoots (R := (primaryLift D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws).productGrading
      (primaryProductRoots D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws)) _ _ _ _ _ _ mark y
    rcases h with z | p
    · exact .inl z
    · right
      change _ ^ (primaryLift D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws).period.twoPeriod = 1 at p
      rw [primary_two_period] at p
      have p' : (primaryFrame D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws).presentation.rightFields.get mark y ^ 2 ^ t = 1 := p
      rw [pow_succ, pow_mul, p', one_pow]
  field := primaryField D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws
  embed := primaryEmbed D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws
  preserve := (primaryNormalization_spec D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws).1
  root := primaryRoot D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws
  rootNonzero := by
    intro zero
    have read := (primaryNormalization_spec D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws).2.1
    rw [zero, map_zero] at read
    have npos : 0 < n := Nat.zero_lt_of_lt (row ⟨0, positive⟩).2.isLt
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr npos)).ne' read.symm
  readRoot := (primaryNormalization_spec D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws).2.1
  unitary := (primaryNormalization_spec D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws).2.2

end Lift

end SymPlGH.Decision.Primary
