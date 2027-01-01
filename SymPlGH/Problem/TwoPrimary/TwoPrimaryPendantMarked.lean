module

public import SymPlGH.Problem.TwoPrimary.TwoPrimaryPendantValue
public import SymPlGH.Problem.TwoSorted.TwoSortedRootedMacroThicken

/-!
# Literal source marks in the two-primary chart

The source palette supplies the original edge table and its literal mark
indices. This construction places only original marks, uses two neutral
junctions of the opposite shore, and retains one correction per projected
mark occurrence.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarHom SymPlGH.TwoSorted.ProductPendant
open scoped Classical BigOperators

noncomputable section

/-- Read a numbered mark on its declared shore. -/
def numberedMarkTable {q : ℕ} (P : Presentation q q) :
    (side : Bool) → ShoreMark P side → Fin q → P.field.K
  | false, mark => P.leftFields.get mark
  | true, mark => P.rightFields.get mark

/-- The reference odd colour defines the gauge on the retained shore. -/
def TwoPrimaryPoweredBlock.referencePhase {K : Type} [Field K] {q m n order : ℕ}
    {block : Fin q → Fin q → K} (D : TwoPrimaryPoweredBlock m n order block)
    (side : Bool) (ref : Fin m) (x : Fin n) : K :=
  (D.onShore side).leftGauge ((D.onShore side).rowNumber.symm (ref,x))

/-- The field projections carry their original grades and the retained
gauge. Each discarded support comes from the corresponding source label. -/
structure TwoPrimaryMarkLift {q m n : ℕ} (P : Presentation q q) (R : ResiduePalette P) where
  period : TwoPrimaryProjectionPeriod
  powered : TwoPrimaryPoweredBlock m n period.twoPeriod (fun i j => P.block i j ^ period.power)
  entryExponent : ℕ
  entryExponent_le : entryExponent ≤ period.twoExponent
  coreRoot : ∀ x y, powered.core x y ^ (2 ^ entryExponent) = 1
  gaugeRoot : ∀ side i, (powered.onShore side).leftGauge i ^ (2 ^ entryExponent) = 1
  orderDivides : ∀ side, R.shoreOrder side ∣ period.fullPeriod
  reference : Bool → Fin m
  gaugeRatioRoot : ∀ side i,
    ((powered.onShore side).leftGauge i /
      (powered.referencePhase side (reference side) ((powered.onShore side).rowNumber i).2)) ^
      (period.projectedOrder (R.shoreOrder side)) = 1
  discardedSupport : (side : Bool) → ShoreMark P side → Finset (Fin m)
  discardedNonempty : ∀ side mark, (discardedSupport side mark).Nonempty
  projectedField : (side : Bool) → ShoreMark P side → Fin n → P.field.K
  fieldRead : ∀ side mark a x,
    (numberedMarkTable P side mark ((powered.onShore side).rowNumber.symm (a,x))) ^ period.power *
      (powered.onShore side).leftGauge ((powered.onShore side).rowNumber.symm (a,x)) ^
        (R.shoreGrade side mark) =
      if a ∈ discardedSupport side mark then
        projectedField side mark x *
          (powered.referencePhase side (reference side) x) ^ (R.shoreGrade side mark)
      else 0

namespace TwoPrimaryMarkLift

variable {q m n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : TwoPrimaryMarkLift (m := m) (n := n) P R)

/-- The retained colour of a colour on a shore. -/
abbrev retained (side : Bool) (colour : Fin q) : Fin n :=
  ((D.powered.onShore side).rowNumber colour).2

/-- The gauge of a colour on a shore. -/
abbrev gauge (side : Bool) (colour : Fin q) : P.field.K :=
  (D.powered.onShore side).leftGauge colour

/-- The reference phase of a retained colour on a shore. -/
abbrev phase (side : Bool) (x : Fin n) : P.field.K :=
  D.powered.referencePhase side (D.reference side) x

/-- The projected order on a shore. -/
abbrev projectedOrder (side : Bool) : ℕ :=
  D.period.projectedOrder (R.shoreOrder side)

/-- The induced grade is read in the projected shore order. -/
def projectedGrade (side : Bool) (mark : ShoreMark P side) : ℕ :=
  R.shoreGrade side mark % D.projectedOrder side

/-- Absorb the two reference phases into the retained interaction. -/
def projectedBlock (x y : Fin n) : P.field.K :=
  D.phase false x * D.powered.core x y * D.phase true y

/-- Every projected block entry is a `2^e`-th root of unity for the entry exponent `e`. -/
theorem projectedBlock_entryRoot (x y : Fin n) :
    D.projectedBlock x y ^ (2 ^ D.entryExponent) = 1 := by
  simp only [projectedBlock,mul_pow,TwoPrimaryPoweredBlock.referencePhase,
    D.gaugeRoot,D.coreRoot,one_mul]

/-- Every phase is a root of unity of order dividing the two-power period. -/
theorem phase_root (side : Bool) (x : Fin n) : D.phase side x ^ D.period.twoPeriod = 1 :=
  (D.powered.onShore side).leftRoot _

/-- Every phase is nonzero. -/
theorem phase_ne_zero (side : Bool) (x : Fin n) : D.phase side x ≠ 0 := by
  intro zero
  have root := D.phase_root side x
  rw [zero, zero_pow D.period.twoPeriod_pos.ne'] at root
  exact zero_ne_one root

/-- The scalar needed to read one projected mark. -/
def markScale (side : Bool) (mark : ShoreMark P side) : ℕ :=
  q ^ 2 * (D.discardedSupport side mark).card

/-- Mark scales are positive. -/
theorem markScale_pos (side : Bool) (mark : ShoreMark P side) (positive : 0 < q) :
    0 < D.markScale side mark :=
  Nat.mul_pos (pow_pos positive _) (Finset.card_pos.mpr (D.discardedNonempty side mark))

/-- A parsed source attachment uses a list of exactly k copies of the
original mark label. The host and midpoint fields are empty. -/
def markedPendant (side : Bool) (mark : ShoreMark P side) : MarkedRootedMacro R side 1 2 where
  code := ⟨_, (TwoPrimaryPendant.markCode D.period (R.shoreGrade side mark)).repeatEdges D.period.power⟩
  rootMarks := []
  sameMarks _ := List.replicate D.period.power mark
  oppositeMarks _ := []
  plane := RootedBipartiteMacro.repeatEdges_plane _ _ _
    (TwoPrimaryPendant.markCode_plane D.period (R.shoreGrade side mark) side)
  sameLegal := by
    intro i
    have number : i = 0 := Subsingleton.elim _ _
    subst i
    rw [RootedBipartiteMacro.repeatEdges_degree]
    simp only [EffectiveProduct.markGrade, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
    exact ((TwoPrimaryPendant.markClone_fullPeriod D.period (R.shoreGrade side mark) side).of_dvd
      (D.orderDivides side)).symm
  oppositeLegal := by
    intro i
    rw [RootedBipartiteMacro.repeatEdges_degree]
    simp only [EffectiveProduct.markGrade, List.map_nil, List.sum_nil, Nat.zero_mod]
    exact (Nat.mod_eq_zero_of_dvd ((D.orderDivides (!side)).trans
      (TwoPrimaryPendant.midpoint_fullPeriod D.period (R.shoreGrade side mark) side i))).symm

/-- A literal placement in a numbered marked macro, with zero on the
other shore at each of its private vertices. -/
def numberedMacroWeight {side : Bool} {same opposite : ℕ} (M : MarkedRootedMacro R side same opposite)
    (site : Fin same ⊕ Fin opposite) (colour : Fin (q+q)) : P.field.K :=
  match site, (numberedColour q side).symm colour with
  | .inl i, .inl x => ((M.sameMarks i).map (fun mark => numberedMarkTable P side mark x)).prod
  | .inr i, .inr x => ((M.oppositeMarks i).map (fun mark => numberedMarkTable P (!side) mark x)).prod
  | _, _ => 0

/-- The marked pendant weight is the numbered field of the powered mark table. -/
theorem markedPendant_weight (side : Bool) (mark : ShoreMark P side) :
    numberedMacroWeight (D.markedPendant side mark) =
      numberedField side (fun i => (numberedMarkTable P side mark i) ^ D.period.power) := by
  funext site colour
  unfold numberedMacroWeight numberedField
  cases site <;> cases (numberedColour q side).symm colour <;>
    simp [privateField,markedPendant]

private theorem symmetricBlock_power (A : Fin q → Fin q → P.field.K)
    {copies : ℕ} (positive : 0 < copies) (a b : Fin (q+q)) :
    symmetricBlock A a b ^ copies = symmetricBlock (fun i j => A i j ^ copies) a b := by
  unfold symmetricBlock
  cases finSumFinEquiv.symm a <;> cases finSumFinEquiv.symm b <;>
    simp [zero_pow positive.ne']

/-- This exact value uses the original interaction and the actual
private source mark placement on the thickened planar attachment. -/
theorem markedPendant_read (side : Bool) (mark : ShoreMark P side) (root : Fin q) :
    rootedWeightedValue ((D.markedPendant side mark).code.oriented side)
      (symmetricBlock P.block) (numberedMacroWeight (D.markedPendant side mark))
      (numberedColour q side (.inl root)) =
      (D.markScale side mark : P.field.K) *
        D.gauge side root ^ (1 + TwoPrimaryPendant.front D.period.twoPeriod (R.shoreGrade side mark)) *
        (D.projectedField side mark (D.retained side root) *
          D.phase side (D.retained side root) ^ (R.shoreGrade side mark)) := by
  rw [D.markedPendant_weight]
  change rootedWeightedValue
    (VariableRootedBipartiteMacro.oriented ⟨_,
      (TwoPrimaryPendant.markCode D.period (R.shoreGrade side mark)).repeatEdges D.period.power⟩ side)
    (symmetricBlock P.block) _ _ = _
  rw [RootedBipartiteMacro.repeatEdges_rootedValue]
  simp_rw [symmetricBlock_power P.block D.period.power_pos]
  simpa only [markScale,Nat.cast_mul,Nat.cast_pow] using TwoPrimaryPendant.markCode_read D.period
    D.powered side (R.shoreGrade side mark) (D.discardedSupport side mark) _
    (D.projectedField side mark) (D.phase side) (D.fieldRead side mark) root

end TwoPrimaryMarkLift
end
end SymPlGH.TwoSorted
