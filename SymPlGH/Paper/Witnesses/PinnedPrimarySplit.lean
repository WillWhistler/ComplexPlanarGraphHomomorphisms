module

public import SymPlGH.Paper.Witnesses.PinnedPrimaryQuery
public import SymPlGH.Paper.Witnesses.PinnedPrimaryLift

/-!
# The pinned primary split

Lemma 11.4 with terminals, as used for Theorem 48.2 (sorted sheets):
keep the terminal twin phases at the pins, take the scalars of the moment
splitting only at free vertices, and evaluate the odd quadratic sum with fixed
boundary values. What remains is the value of the two-power datum, with the
original degree fields at the free vertices and a point indicator at every pin.

`pinned_primary_split`: under the conclusions of Theorem 11.1, the pinned
value of the phased block (pins anywhere, at most one per vertex) reduces by
one structured query to the residue value of the induced two-power
presentation of the lift of the pinned completed palette. The induced pin
field of a colour is a nonzero scalar times the point indicator of the
two-power label of its class (`projectedField_leftPin`,
`projectedField_rightPin`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.TwoSorted SymPlGH.TwoSorted.TwoPrimaryMarkLift
open SymPlGH SymPlGH.Core SymPlGH.Bridge SymPlGH.Reduction.Exact
open scoped Classical BigOperators

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)

local notation "PP" => pinnedPresentation D
local notation "RR" => pinnedPalette D

abbrev V_pinnedPrimarySplit (K : ExactFieldPresentation) := valueBitEncoding K.toValueCodecPresentation

section PinField

variable {m n : ℕ} (row column : Fin q ≃ Fin m × Fin n)

/-- The induced field of a mark supported at the single colour `i₀`, with
trivial gauge: the power of its value at `i₀` at the two-power label of `i₀`,
and zero elsewhere. -/
theorem projectedField_of_point (L : TwoPrimaryMarkLift (m := m) (n := n) PP RR)
    (O : TwoPrimaryOriginalBlock L) (gauge : ∀ side i, O.gauge side i = 1)
    (discarded : ∀ side i, L.discarded side i = ((if side then column else row) i).1)
    (retained : ∀ side i, L.retained side i = ((if side then column else row) i).2)
    (side : Bool) (mark : ShoreMark PP side) (i₀ : Fin q)
    (point : ∀ i, i ≠ i₀ → numberedMarkTable PP side mark i = 0)
    (live : numberedMarkTable PP side mark i₀ ≠ 0) (y : Fin n) :
    L.projectedField side mark y =
      if y = ((if side then column else row) i₀).2 then numberedMarkTable PP side mark i₀ ^
          L.period.power
      else 0 := by
  set e := if side then column else row
  have number : (L.powered.onShore side).rowNumber = e :=
    Equiv.ext fun i => Prod.ext (discarded side i) (retained side i)
  have actualGauge (i : Fin q) : L.gauge side i = 1 := by
    rw [← O.gauge_projection side i, gauge, one_pow]
  have phase (x : Fin n) : L.phase side x = 1 := actualGauge _
  have readAt (a : Fin m) (x : Fin n) :
      numberedMarkTable PP side mark (e.symm (a, x)) ^ L.period.power =
        if a ∈ L.discardedSupport side mark then L.projectedField side mark x else 0 := by
    have h := L.fieldRead side mark a x
    rw [number] at h
    change _ * L.gauge side _ ^ _ = if _ then _ * L.phase side x ^ _ else _ at h
    simp only [actualGauge, phase, one_pow, mul_one] at h
    exact h
  have mem : (e i₀).1 ∈ L.discardedSupport side mark := by
    by_contra out
    have h := readAt (e i₀).1 (e i₀).2
    rw [Prod.mk.eta, Equiv.symm_apply_apply] at h
    simp only [out, ite_false] at h
    exact pow_ne_zero _ live h
  have h := readAt (e i₀).1 y
  simp only [mem, ite_true] at h
  rw [← h]
  by_cases hy : y = (e i₀).2
  · simp only [hy, ite_true]
    rw [Prod.mk.eta, Equiv.symm_apply_apply]
  · simp only [hy, ite_false]
    rw [point, zero_pow L.period.power_pos.ne']
    intro hi
    apply hy
    have := congrArg (fun i => (e i).2) hi
    simpa using this

end PinField

variable {m n : ℕ} (A : Matrix (Fin m) (Fin m) F.K) (C : Matrix (Fin n) (Fin n) F.K)
  (row column : Fin q ≃ Fin m × Fin n) {G : Type} [CommGroup G] [Fintype G]

theorem leftPin_table (x : Fin l) (j : Fin D.period) (i : Fin q) :
    numberedMarkTable PP false (leftMark D x.succ j) i =
        pinPhaseTable D.leftClass D.leftPhase x j.val i := by
  change (PP).leftFields.get _ i = _
  rw [pinned_leftFields_get, leftCode_leftMark]
  rfl

theorem rightPin_table (y : Fin r) (j : Fin D.period) (i : Fin q) :
    numberedMarkTable PP true (rightMark D y.succ j) i =
        pinPhaseTable D.rightClass D.rightPhase y j.val i := by
  change (PP).rightFields.get _ i = _
  rw [pinned_rightFields_get, rightCode_rightMark]
  rfl

theorem phase_pow_ne_zero {n h : ℕ} (phase : Fin n → F.K) (hpos : 0 < h)
    (hphase : ∀ a, phase a ^ h = 1)
    (x : Fin n) (j : ℕ) : phase x ^ j ≠ 0 := by
  apply pow_ne_zero
  intro zero
  have := hphase x
  rw [zero, zero_pow hpos.ne'] at this
  exact zero_ne_one this

set_option backward.isDefEq.respectTransparency false in
/-- The lift behind the pinned primary split: under the conclusions of Theorem 11.1 at the
dephased split `K = χ ⊗ C`, a two-primary lift of the pinned completed palette with retained block
`C`, its point pin fields, and the odd character data (odd marks, odd block, easy odd weights) that
the odd quadratic sum is read from. -/
theorem exists_pinnedPrimarySplitLift
    (positive : 0 < q) (oddPeriod : ℕ) (oddPeriodOdd : Odd oddPeriod) (t : ℕ)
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
    (finite : ∀ arity (word : Fin arity → Bool),
      (ResidueBoundaryGadget.unmarkedRays D.normalizedCompletedPalette word).Finite) :
    ∃ (lift : TwoPrimaryMarkLift (m := m) (n := n) PP RR) (original : TwoPrimaryOriginalBlock lift)
      (fields : WholeWordOddFields original)
      (oddMark : (side : Bool) → ShoreMark PP side → Fin m → F.K),
      lift.projectedBlock = C ∧ (∀ side, ShoreMarkRoots PP side lift.period.fullPeriod) ∧
      (∀ (x : Fin l) (j : Fin D.period) (y : Fin n),
        lift.projectedField false (leftMark D x.succ j) y =
          if y = (row (D.leftClass x)).2 then (D.leftPhase x ^ j.val) ^ lift.period.power else 0) ∧
      (∀ (x : Fin r) (j : Fin D.period) (y : Fin n),
        lift.projectedField true (rightMark D x.succ j) y =
          if y = (column (D.rightClass x)).2 then (D.rightPhase x ^ j.val) ^ lift.period.power else
              0) ∧
      1 < lift.period.oddPart ∧
      (∀ a b, F.complexEmbedding (original.oddBlock a b) = (oddColumns b (oddRows a) : ℂ)) ∧
      (∀ a b, original.oddBlock a b ^ lift.period.oddPart = 1) ∧
      (∀ side mark a, oddMark side mark a = 0 ∨ oddMark side mark a ^ lift.period.oddPart = 1) ∧
      (∀ side word degree a, fields.localWeight side word degree a =
        (word.map (fun mark => oddMark side mark a)).prod) ∧
      (∀ (word : List (Fin (PP).leftFields.length)) degree,
        GroupCopyEasyMark (fun a : Additive G => F.complexEmbedding
            (fields.weight false word degree (oddRows.symm a.toMul)))) ∧
      ∀ (word : List (Fin (PP).rightFields.length)) degree,
        GroupCopyEasyMark (fun a : Additive (G →* ℂˣ) =>
            F.complexEmbedding (fields.weight true word degree (oddColumns.symm a.toMul))) := by
  have threeOdd : Odd (oddPeriod * 3) := oddPeriodOdd.mul (by decide)
  have wide : 1 < oddPeriod * 3 := by have := oddPeriodOdd.pos; omega
  have outer3 (i j : Fin m) : A i j ^ (oddPeriod * 3) = 1 := by
    rw [pow_mul, outerRoots, one_pow]
  have parent3 : D.period ∣ oddPeriod * 3 * 2 ^ t := parentPeriod.trans ⟨3, by ring⟩
  have roots3 (side : Bool) (d : ℕ) (i : Fin q) : D.normalizedMomentAt side d i = 0 ∨
      D.normalizedMomentAt side d i ^ (oddPeriod * 3 * 2 ^ t) = 1 := by
    rcases roots side d i with zero | one
    · exact .inl zero
    · exact .inr (by
        rw [show oddPeriod * 3 * 2 ^ t = oddPeriod * 2 ^ t * 3 by ring, pow_mul, one, one_pow])
  obtain ⟨lift, original, fields, oddMark, _, oddPart, core, oddBlock, discarded, retained, gauge,
      fullRoots, markRoots, wordRead, left, right⟩ :=
    exists_pinnedLift D A C row column positive
        (oddPeriod * 3) threeOdd t tensor outer3 innerRoots hadC
      oddRows oddColumns odd read parent3 roots3 (laws.mul D row column 3) wide
          (fun side => finite 2 _)
  refine ⟨lift, original, fields, oddMark, core, fullRoots, fun x j y => ?_, fun x j y => ?_,
    oddPart.symm ▸ wide, fun a b => by rw [oddBlock, read],
    fun a b => by rw [oddBlock, oddPart, outer3],
    fun side mark a => by rw [oddPart]; exact markRoots side mark a, wordRead, left, right⟩
  · have h := projectedField_of_point D row column lift original gauge discarded retained false
      (leftMark D x.succ j) (D.leftClass x) (fun i hi => by
        rw [leftPin_table]; unfold pinPhaseTable; simp [Ne.symm hi])
      (by rw [leftPin_table]; unfold pinPhaseTable; simp only [ite_true]
          exact phase_pow_ne_zero D.leftPhase D.period_pos D.leftPhase_pow x _) y
    rw [h, leftPin_table]
    unfold pinPhaseTable
    simp only [ite_true]
    rfl
  · have h := projectedField_of_point D row column lift original gauge discarded retained true
      (rightMark D x.succ j) (D.rightClass x) (fun i hi => by
        rw [rightPin_table]; unfold pinPhaseTable; simp [Ne.symm hi])
      (by rw [rightPin_table]; unfold pinPhaseTable; simp only [ite_true]
          exact phase_pow_ne_zero D.rightPhase D.period_pos D.rightPhase_pow x _) y
    rw [h, rightPin_table]
    unfold pinPhaseTable
    simp only [ite_true]

/-- **The pinned primary split** (Lemma 11.4 with terminals, for Theorem 48.2 on sorted sheets).
Under the conclusions of Theorem 11.1 at the
dephased split `K = χ ⊗ C`, there is a two-primary lift of the pinned
completed palette with retained block `C`, such that:

* the induced pin field of a left colour `x` at residue `j` is the nonzero
  scalar `(ξ_x^j)^k` at the two-power label of the class of `x` and zero
  elsewhere, and likewise on the right;
* the pinned value of the phased block, with pins at arbitrary vertices and at
  most one per vertex, reduces by one structured query to the residue value
  of the induced two-power presentation. The odd quadratic sum, with the pinned
  odd labels as fixed boundary values, and the twin phases at the pins are
  paid inside the reduction. -/
theorem pinned_primary_split
    (positive : 0 < q) (oddPeriod : ℕ) (oddPeriodOdd : Odd oddPeriod) (t : ℕ)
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
    (finite : ∀ arity (word : Fin arity → Bool),
      (ResidueBoundaryGadget.unmarkedRays D.normalizedCompletedPalette word).Finite) :
    ∃ lift : TwoPrimaryMarkLift (m := m) (n := n) PP RR,
      lift.projectedBlock = C ∧ (∀ side, ShoreMarkRoots PP side lift.period.fullPeriod) ∧
      (∀ (x : Fin l) (j : Fin D.period) (y : Fin n),
        lift.projectedField false (leftMark D x.succ j) y =
          if y = (row (D.leftClass x)).2 then (D.leftPhase x ^ j.val) ^ lift.period.power else 0) ∧
      (∀ (x : Fin r) (j : Fin D.period) (y : Fin n),
        lift.projectedField true (rightMark D x.succ j) y =
          if y = (column (D.rightClass x)).2 then (D.rightPhase x ^ j.val) ^ lift.period.power else
              0) ∧
      Nonempty (StructuredFiniteQuery (pinnedInputBits D) (residueInputBits lift.inducedGrading)
        (V_pinnedPrimarySplit F) (V_pinnedPrimarySplit F) (pinnedPhysicalValue D) (residueValue lift.inducedGrading)) := by
  obtain ⟨lift, original, fields, oddMark, core, fullRoots, leftField, rightField, wide, entry,
      entryRoots, markPeriod, wordRead, left, right⟩ :=
    exists_pinnedPrimarySplitLift D A C row column positive oddPeriod oddPeriodOdd t tensor
      outerRoots innerRoots hadC oddRows oddColumns odd read parentPeriod roots laws finite
  obtain ⟨query, _⟩ := exists_reverseFiniteQuery_of_characterMarks fields oddRows oddColumns wide
    entry entryRoots fullRoots oddMark markPeriod wordRead left right
  exact ⟨lift, core, fullRoots, leftField, rightField, ⟨query.comp (pinnedToResidueFiniteQuery D)⟩⟩

end SymPlGH.Paper.Witnesses
