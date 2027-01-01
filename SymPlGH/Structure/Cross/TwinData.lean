module

public import SymPlGH.Structure.Lift.Tests
public import SymPlGH.Problem.PhasedCoreNativeData
public import SymPlGH.Problem.Actual.ActualCrossAdjoint
public import SymPlGH.Problem.EdgeScaledFiniteQuery
public import SymPlGH.Problem.Public.PublicFiniteQueryHardnessTransfer
public import SymPlGH.Problem.TwoSorted.TwoSortedBareBridgeTransport

@[expose] public section

attribute [local simp] Function.swap

/-!
# A lifted sorted edge as twin-phase completion data

Section 22: the hypotheses are a zero-free
rectangular matrix whose proportional classes have uniform sizes, with
invertible class quotient, twin ratios that are roots of unity and entry
phases that are roots of unity up to an overall scalar. This file puts such
an edge `B` (`LiftedTable` of its complex table) in the form consumed by the
cross library (`TwinPhaseCompletionData`): one class map per shore,
a reduced zero-free invertible core on representatives and root-of-unity
phases, after dividing `B` by one of its entries. The division is harmless
for nonhardness (`edgeScaledToOriginalStructuredFiniteQuery`).
-/

noncomputable section

namespace SymPlGH.Structure.Cross

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open SymPlGH.Structure
open scoped BigOperators

section Classes

variable {l r : ℕ} (A : Fin l → Fin r → ℂ)

open Classical in
/-- The canonical representatives of the proportional row classes. -/
def repSet : Finset (Fin l) := Finset.univ.image (rowRep A)

/-- Each row representative is in the representative set. -/
theorem mem_repSet (x : Fin l) : rowRep A x ∈ repSet A := by
  classical
  exact Finset.mem_image_of_mem _ (Finset.mem_univ x)

/-- The index of the class of a row. -/
def classIndex (x : Fin l) : Fin (repSet A).card :=
  (repSet A).equivFin ⟨rowRep A x, mem_repSet A x⟩

/-- The representative of a class index. -/
def classRep (i : Fin (repSet A).card) : Fin l :=
  ((repSet A).equivFin.symm i).val

/-- The representative of the class index of a row is its row representative. -/
theorem classRep_classIndex (x : Fin l) : classRep A (classIndex A x) = rowRep A x := by
  simp [classRep, classIndex]

/-- Row representatives are idempotent. -/
theorem rowRep_rowRep (x : Fin l) : rowRep A (rowRep A x) = rowRep A x :=
  rowRep_eq_of_proportional (rowsProportional_symm (rowsProportional_rowRep A x))

/-- Class representatives are their own row representatives. -/
theorem rowRep_classRep (i : Fin (repSet A).card) : rowRep A (classRep A i) = classRep A i := by
  classical
  have mem := ((repSet A).equivFin.symm i).property
  obtain ⟨x, -, hx⟩ := Finset.mem_image.mp mem
  unfold classRep
  rw [← hx, rowRep_rowRep]

/-- The class index of a class representative is the class. -/
theorem classIndex_classRep (i : Fin (repSet A).card) : classIndex A (classRep A i) = i := by
  have h : (⟨rowRep A (classRep A i), mem_repSet A _⟩ : repSet A) = (repSet A).equivFin.symm i :=
    Subtype.ext (rowRep_classRep A i)
  unfold classIndex
  rw [h, Equiv.apply_symm_apply]

/-- Two rows have the same class index exactly when they are proportional. -/
theorem classIndex_eq_iff (x x' : Fin l) :
    classIndex A x = classIndex A x' ↔ RowsProportional A x x' := by
  rw [rowsProportional_iff_rowRep_eq]
  unfold classIndex
  rw [(repSet A).equivFin.injective.eq_iff, Subtype.mk.injEq]

/-- There is one representative per row class. -/
theorem card_repSet : (repSet A).card = rowClassCount A := by
  classical
  unfold repSet rowClassCount
  congr 1

/-- Proportional rows of a zero-free table differ by the ratio at any one column. -/
theorem eq_ratio_mul_of_proportional {x x' : Fin l} (h : RowsProportional A x x')
    (zeroFree : ∀ x y, A x y ≠ 0) (y₀ y : Fin r) :
    A x y = A x y₀ / A x' y₀ * A x' y := by
  obtain ⟨c, -, hc⟩ := h
  rw [hc y, hc y₀, mul_div_assoc, div_self (zeroFree x' y₀), mul_one]

end Classes

section Field

variable (F : ExactFieldPresentation) {l r : ℕ} (B : Fin l → Fin r → F.K)

/-- The complex table of a sorted edge. -/
def complexTable : Fin l → Fin r → ℂ := fun x y => F.complexEmbedding (B x y)

/-- The transposed field table. -/
def transposeField : Fin r → Fin l → F.K := fun y x => B x y

variable {F B}

/-- Proportional rows of the complex table are proportional in the field, by
the ratio at any one column. -/
theorem field_eq_ratio_mul {x x' : Fin l} (h : RowsProportional (complexTable F B) x x')
    (zeroFree : ∀ x y, complexTable F B x y ≠ 0) (y₀ y : Fin r) :
    B x y = B x y₀ / B x' y₀ * B x' y := by
  apply F.complexEmbedding_injective
  rw [map_mul, map_div₀]
  exact eq_ratio_mul_of_proportional _ h zeroFree y₀ y

/-- The ratio of a row to its representative. -/
def rowPhaseK (B : Fin l → Fin r → F.K) (y₀ : Fin r) (x : Fin l) : F.K :=
  B x y₀ / B (rowRep (complexTable F B) x) y₀

/-- Each row is its row phase times its representative row. -/
theorem rowPhaseK_spec (zeroFree : ∀ x y, complexTable F B x y ≠ 0) (y₀ : Fin r) (x : Fin l)
    (y : Fin r) : B x y = rowPhaseK B y₀ x * B (rowRep (complexTable F B) x) y :=
  field_eq_ratio_mul (rowsProportional_rowRep _ x) zeroFree y₀ y

/-- An element with finite-order complex image has finite order. -/
theorem isOfFinOrder_of_complex {z : F.K} (h : IsOfFinOrder (F.complexEmbedding z)) :
    IsOfFinOrder z := by
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, F.complexEmbedding_injective ?_⟩
  rw [map_pow, hpow, map_one]

/-- Row phases have finite order. -/
theorem rowPhaseK_finiteOrder (zeroFree : ∀ x y, complexTable F B x y ≠ 0)
    (twins : RowTwinRatiosTorsion (complexTable F B)) (y₀ : Fin r) (x : Fin l) :
    IsOfFinOrder (rowPhaseK B y₀ x) := by
  apply isOfFinOrder_of_complex
  apply twins x (rowRep (complexTable F B) x)
  intro y
  have := congrArg F.complexEmbedding (rowPhaseK_spec zeroFree y₀ x y)
  rwa [map_mul] at this

end Field

section Assemble

variable {F : ExactFieldPresentation} {l r : ℕ} {B : Fin l → Fin r → F.K}

private theorem pow_period {ι : Type} [Fintype ι] {M : Type} [Monoid M] (f : ι → M) (k : ℕ)
    (i : ι) : f i ^ ((∏ j, orderOf (f j)) * k) = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp
    (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) k)

private theorem symmetricBlock_smul {K : Type} [CommRing K] {l r : ℕ} (c : K)
    (B : Fin l → Fin r → K) (i j : Fin (l + r)) :
    symmetricBlock (fun x y => c * B x y) i j = c * symmetricBlock B i j := by
  unfold symmetricBlock
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp

/-- Nonhardness passes from a sorted edge to its multiple by a nonzero scalar. -/
theorem not_hard_scaled (c : F.K) (hc : c ≠ 0)
    (notHard : ¬ IsTuringHard (unmarkedPresentation F B).symmetricBlockPresentation) :
    ¬ IsTuringHard (unmarkedPresentation F (fun x y => c * B x y)).symmetricBlockPresentation := by
  intro hard
  apply notHard
  let P := (unmarkedPresentation F B).symmetricBlockPresentation
  have same : (unmarkedPresentation F (fun x y => c * B x y)).symmetricBlockPresentation =
      P.edgeScale c := by
    unfold SymPlGH.TwoSorted.Presentation.symmetricBlockPresentation Presentation.edgeScale
      SymmetricInteraction.edgeScale unmarkedPresentation
    congr 1
    congr 1
    funext i j
    exact symmetricBlock_smul c B i j
  rw [same] at hard
  have _ := hc
  exact isTuringHard_of_publicFiniteQuery _ _
    (edgeScaledToOriginalStructuredFiniteQuery P c (value (P.edgeScale c)) (value P)
      (value_edgeScale P c)) hard

/-- The unit phase `z / |z|` of a complex number. -/
def unitPhase (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

/-- The unit phase of a quotient is the quotient of the unit phases. -/
theorem unitPhase_div {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    unitPhase (z / w) = unitPhase z / unitPhase w := by
  unfold unitPhase
  have hz' : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hw' : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
  rw [norm_div, Complex.ofReal_div]
  field_simp

/-- Quotients of finite-order elements have finite order. -/
theorem isOfFinOrder_div {M : Type} [CommGroupWithZero M] {a b : M}
    (ha : IsOfFinOrder a) (hb : IsOfFinOrder b) : IsOfFinOrder (a / b) := by
  obtain ⟨n, hn, han⟩ := isOfFinOrder_iff_pow_eq_one.mp ha
  obtain ⟨m, hm, hbm⟩ := isOfFinOrder_iff_pow_eq_one.mp hb
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n * m, Nat.mul_pos hn hm, ?_⟩
  rw [div_pow, pow_mul, han, mul_comm, pow_mul, hbm, one_pow, one_pow, div_one]

/-- **(for Theorem 22.8)** for a lifted sorted edge: twin-phase completion data whose
original presentation is the edge divided by one of its entries, with a
reduced zero-free invertible core and entry phases of finite order. -/
theorem exists_twinPhaseData (lifted : LiftedTable (complexTable F B)) :
    ∃ (q : ℕ) (D : TwinPhaseCompletionData F l r q q) (c : F.K), c ≠ 0 ∧
      D.originalPresentation = unmarkedPresentation F (fun x y => c⁻¹ * B x y) ∧
      (∀ x y, D.originalPresentation.block x y = c⁻¹ * B x y) ∧ D.HasReducedCore ∧ (∀ i j, D.core i j ≠ 0) ∧
      IsUnit (Matrix.of fun i j => F.complexEmbedding (D.core i j)) ∧
      ∀ x y, IsOfFinOrder (unitPhase (F.complexEmbedding (c⁻¹ * B x y))) := by
  obtain ⟨lpos, rpos, zeroFree, -, -, rank, twinsRow, twinsCol, c₀, hc₀, phases⟩ := lifted
  set A := complexTable F B with hA
  let AT := transposeTable A
  have hq : (repSet AT).card = (repSet A).card := by
    rw [card_repSet, card_repSet]
    exact rank.1.symm
  let q := (repSet A).card
  let x₀ : Fin l := ⟨0, lpos⟩
  let y₀ : Fin r := ⟨0, rpos⟩
  have Bne : ∀ x y, B x y ≠ 0 := fun x y h => zeroFree x y (by simp [hA, complexTable, h])
  let c : F.K := B x₀ y₀
  have hc : c ≠ 0 := Bne x₀ y₀
  let leftClass : Fin l → Fin q := classIndex A
  let rightClass : Fin r → Fin q := fun y => Fin.cast hq (classIndex AT y)
  let leftRep : Fin q → Fin l := classRep A
  let rightRep : Fin q → Fin r := fun j => classRep AT (Fin.cast hq.symm j)
  let lp : Fin l → F.K := rowPhaseK B y₀
  let rp : Fin r → F.K := rowPhaseK (transposeField F B) x₀
  let core : Fin q → Fin q → F.K := fun i j => c⁻¹ * B (leftRep i) (rightRep j)
  have zeroFreeT : ∀ y x, complexTable F (transposeField F B) y x ≠ 0 := fun y x => zeroFree x y
  have rowSpec : ∀ x y, B x y = lp x * B (leftRep (leftClass x)) y := by
    intro x y
    rw [show leftRep (leftClass x) = rowRep A x from classRep_classIndex A x]
    exact rowPhaseK_spec zeroFree y₀ x y
  have colSpec : ∀ x y, B x y = rp y * B x (rightRep (rightClass y)) := by
    intro x y
    have h : rightRep (rightClass y) = rowRep AT y := by
      simp only [rightRep, rightClass, Fin.cast_cast, Fin.cast_eq_self]
      exact classRep_classIndex AT y
    rw [h]
    exact rowPhaseK_spec (B := transposeField F B) zeroFreeT x₀ y x
  have factor : ∀ x y, B x y = c * (lp x * core (leftClass x) (rightClass y) * rp y) := by
    intro x y
    simp only [core]
    rw [rowSpec x y, colSpec (leftRep (leftClass x)) y]
    field_simp
  have lpOrder : ∀ x, IsOfFinOrder (lp x) := rowPhaseK_finiteOrder zeroFree twinsRow y₀
  have rpOrder : ∀ y, IsOfFinOrder (rp y) :=
    rowPhaseK_finiteOrder (B := transposeField F B) zeroFreeT twinsCol x₀
  let period := (∏ x, orderOf (lp x)) * ∏ y, orderOf (rp y)
  have period_pos : 0 < period :=
    Nat.mul_pos (Finset.prod_pos fun x _ => (lpOrder x).orderOf_pos)
      (Finset.prod_pos fun y _ => (rpOrder y).orderOf_pos)
  let D : TwinPhaseCompletionData F l r q q :=
    { leftClass := leftClass
      rightClass := rightClass
      core := core
      leftPhase := lp
      rightPhase := rp
      period := period
      period_pos := period_pos
      leftPhase_pow := fun x => pow_period lp _ x
      rightPhase_pow := fun y => by
        change rp y ^ ((∏ x, orderOf (lp x)) * ∏ y, orderOf (rp y)) = 1
        rw [mul_comm]
        exact pow_period rp _ y
      couponExponent := 0 }
  have coreNe : ∀ i j, core i j ≠ 0 := fun i j => mul_ne_zero (inv_ne_zero hc) (Bne _ _)
  have leftRep_class : ∀ i, leftClass (leftRep i) = i := classIndex_classRep A
  have rightRep_class : ∀ j, rightClass (rightRep j) = j := by
    intro j
    simp only [rightClass, rightRep, classIndex_classRep, Fin.cast_cast, Fin.cast_eq_self]
  have reduced : D.HasReducedCore := by
    apply D.hasReducedCore_of_shores
    · exact fun i => ⟨leftRep i, leftRep_class i⟩
    · exact fun j => ⟨rightRep j, rightRep_class j⟩
    · exact fun i => ⟨i, coreNe i i⟩
    · exact fun j => ⟨j, coreNe j j⟩
    · intro i j s hs rows
      have prop : RowsProportional A (leftRep i) (leftRep j) := by
        refine ⟨F.complexEmbedding s, (map_ne_zero _).mpr hs, fun y => ?_⟩
        simp only [hA, complexTable]
        rw [← map_mul]
        congr 1
        rw [factor (leftRep i) y, factor (leftRep j) y, leftRep_class, leftRep_class]
        change c * (lp _ * D.core i (rightClass y) * rp y) =
          s * (c * (lp _ * D.core j (rightClass y) * rp y))
        rw [rows (rightClass y)]
        have l1 : lp (leftRep i) = 1 := by
          simp only [lp, rowPhaseK]
          rw [show rowRep (complexTable F B) (leftRep i) = leftRep i from rowRep_classRep A i]
          exact div_self (Bne _ _)
        have l2 : lp (leftRep j) = 1 := by
          simp only [lp, rowPhaseK]
          rw [show rowRep (complexTable F B) (leftRep j) = leftRep j from rowRep_classRep A j]
          exact div_self (Bne _ _)
        rw [l1, l2]
        ring
      have := (classIndex_eq_iff A _ _).mpr prop
      rwa [classIndex_classRep, classIndex_classRep] at this
    · intro i j s hs cols
      have prop : RowsProportional AT (rightRep i) (rightRep j) := by
        refine ⟨F.complexEmbedding s, (map_ne_zero _).mpr hs, fun x => ?_⟩
        simp only [AT, transposeTable, hA, complexTable]
        rw [← map_mul]
        congr 1
        rw [factor x (rightRep i), factor x (rightRep j), rightRep_class, rightRep_class]
        change c * (lp x * D.core (leftClass x) i * rp _) =
          s * (c * (lp x * D.core (leftClass x) j * rp _))
        rw [cols (leftClass x)]
        have r1 : ∀ k, rp (rightRep k) = 1 := by
          intro k
          simp only [rp, rowPhaseK]
          rw [show rowRep (complexTable F (transposeField F B)) (rightRep k) = rightRep k from
            rowRep_classRep AT _]
          exact div_self (Bne _ _)
        rw [r1 i, r1 j]
        ring
      have := (classIndex_eq_iff AT _ _).mpr prop
      rw [classIndex_classRep, classIndex_classRep] at this
      exact (Fin.cast_injective hq.symm) this
  refine ⟨q, D, c, hc, ?_, fun x y => ?_, reduced, coreNe, ?_, ?_⟩
  · unfold TwinPhaseCompletionData.originalPresentation phasedPresentation unmarkedPresentation
    congr 1
    funext x y
    change lp x * core (leftClass x) (rightClass y) * rp y = c⁻¹ * B x y
    rw [factor x y]
    field_simp
  · change lp x * core (leftClass x) (rightClass y) * rp y = c⁻¹ * B x y
    rw [factor x y]
    field_simp
  · -- the class quotient is invertible: the rank of the table is the class count
    let C : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i j => F.complexEmbedding (core i j)
    let L : Matrix (Fin l) (Fin q) ℂ := Matrix.of fun x i =>
      if leftClass x = i then F.complexEmbedding (c * lp x) else 0
    let R : Matrix (Fin q) (Fin r) ℂ := Matrix.of fun j y =>
      if rightClass y = j then F.complexEmbedding (rp y) else 0
    have prod : Matrix.of A = L * C * R := by
      ext x y
      rw [Matrix.mul_apply, Finset.sum_eq_single (rightClass y)]
      · rw [Matrix.mul_apply, Finset.sum_eq_single (leftClass x)]
        · simp only [L, R, C, Matrix.of_apply, hA, complexTable, ite_true]
          rw [factor x y]
          simp only [map_mul]
          ring
        · intro b _ hb
          simp [L, Matrix.of_apply, Ne.symm hb]
        · simp
      · intro b _ hb
        simp [R, Matrix.of_apply, Ne.symm hb]
      · simp
    have rankC : C.rank = q := by
      apply le_antisymm (by simpa using Matrix.rank_le_width C)
      have h1 : (Matrix.of A).rank ≤ C.rank := by
        rw [prod]
        exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
      have h2 : (Matrix.of A).rank = q := by
        rw [rank.2, ← card_repSet]
      omega
    exact Matrix.mulVec_surjective_iff_isUnit.mp
      (Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using rankC))
  · intro x y
    have hc₀' : c₀ ≠ 0 := hc₀
    have read : F.complexEmbedding (c⁻¹ * B x y) = (A x y / c₀) / (A x₀ y₀ / c₀) := by
      simp only [hA, complexTable, map_mul, map_inv₀, c]
      field_simp
    rw [read, unitPhase_div (div_ne_zero (zeroFree x y) hc₀') (div_ne_zero (zeroFree x₀ y₀) hc₀')]
    exact isOfFinOrder_div (phases x y) (phases x₀ y₀)

end Assemble

end SymPlGH.Structure.Cross
