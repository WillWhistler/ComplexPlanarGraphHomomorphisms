module

public import SymPlGH.Problem.Native.NativeGradedRightClassCopy
public import Mathlib.Data.Nat.ModEq

/-!
# Finite source labels for the original right carry cuts

A label keeps the ordered pair of source units and the residue
of the actual higher carry. An adjacent pair of labels has the
literal intermediate source in common. Its combined charge and
fine phase read the sum residue at the two original end sources.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.TwoSorted.FieldReaderCycle

/-- A prescribed right carrier with its original source units
and one bounded half-degree residue. -/
abbrev RightCarryLabel (period phasePeriod : ℕ) :=
  {tag : Fin period × (NativeSourceUnit period phasePeriod × NativeSourceUnit period phasePeriod) //
    tag.2.1.val.val ≡ 2*tag.1.val + tag.2.2.val.val [MOD period]}

namespace RightCarryLabel

variable {period phasePeriod : ℕ}

/-- The power of a carry label. -/
abbrev power (s : RightCarryLabel period phasePeriod) : Fin period := s.val.1
/-- The start unit of a carry label. -/
abbrev start (s : RightCarryLabel period phasePeriod) : NativeSourceUnit period phasePeriod := s.val.2.1
/-- The finish unit of a carry label. -/
abbrev finish (s : RightCarryLabel period phasePeriod) : NativeSourceUnit period phasePeriod := s.val.2.2

/-- The two original directed inputs meet at one source unit. -/
abbrev Adjacent (period phasePeriod : ℕ) :=
  {pair : RightCarryLabel period phasePeriod × RightCarryLabel period phasePeriod //
    pair.1.finish = pair.2.start}

/-- The parent carry uses the original outside sources and the
sum residue of the two incident grades. -/
def joined (s : Adjacent period phasePeriod) : RightCarryLabel period phasePeriod := by
  let x := s.val.1
  let y := s.val.2
  let sum := x.power.val + y.power.val
  let residue : Fin period := ⟨sum % period,Nat.mod_lt _ (Nat.zero_lt_of_lt x.power.isLt)⟩
  refine ⟨(residue,(x.start,y.finish)),?_⟩
  have next : x.finish.val.val ≡ 2*y.power.val + y.finish.val.val [MOD period] := s.property ▸ y.property
  have whole := x.property.trans (next.add_left (2*x.power.val))
  have changePower := ((Nat.mod_modEq sum period).symm.mul_left 2).add_right y.finish.val.val
  exact (by simpa only [sum,Nat.mul_add,Nat.add_assoc] using whole :
    x.start.val.val ≡ 2*sum + y.finish.val.val [MOD period]).trans changePower

/-- The joined label of an adjacent pair starts where the first label starts. -/
@[simp] theorem joined_start (s : Adjacent period phasePeriod) : (joined s).start = s.val.1.start := rfl
/-- A joined label finishes where its second part finishes. -/
@[simp] theorem joined_finish (s : Adjacent period phasePeriod) : (joined s).finish = s.val.2.finish := rfl
/-- The power of the joined label of an adjacent pair is the sum of the two powers modulo the
    period. -/
@[simp] theorem joined_power (s : Adjacent period phasePeriod) :
    (joined s).power.val = (s.val.1.power.val + s.val.2.power.val) % period := rfl

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- The two original current moduli read the sum of the
incident signed grades at the bounded parent label. -/
theorem joined_current (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
    (s : Adjacent period phasePeriod) :
    -((2*(joined s).power.val : ℕ) : R.PortCurrent) =
      -((2*s.val.1.power.val : ℕ) : R.PortCurrent) + -((2*s.val.2.power.val : ℕ) : R.PortCurrent) := by
  let a := s.val.1.power.val
  let b := s.val.2.power.val
  have left : 2*((a+b)%period) ≡ 2*(a+b) [MOD R.leftOrder] :=
    ((Nat.mod_modEq (a+b) period).mul_left 2).of_dvd leftDivides
  have right : 2*((a+b)%period) ≡ 2*(a+b) [MOD R.rightOrder] :=
    ((Nat.mod_modEq (a+b) period).mul_left 2).of_dvd rightDivides
  have same : ((2*((a+b)%period) : ℕ) : R.PortCurrent) = ((2*(a+b) : ℕ) : R.PortCurrent) :=
    Prod.ext ((ZMod.natCast_eq_natCast_iff _ _ _).mpr left) ((ZMod.natCast_eq_natCast_iff _ _ _).mpr right)
  change -((2*((a+b)%period) : ℕ) : R.PortCurrent) =
    -((2*a : ℕ) : R.PortCurrent) + -((2*b : ℕ) : R.PortCurrent)
  rw [same,Nat.mul_add,Nat.cast_add,neg_add]

/-- A fine phase of period dividing the datum's period reads
the same product at the bounded parent as at the two inputs. -/
theorem joined_phase {K : Type} [Monoid K] (u : K) (root : u^period = 1) (s : Adjacent period phasePeriod) :
    u^(joined s).power.val = u^s.val.1.power.val * u^s.val.2.power.val := by
  let sum := s.val.1.power.val + s.val.2.power.val
  change u^(sum%period) = u^s.val.1.power.val * u^s.val.2.power.val
  calc
    _ = u^(sum%period + period*(sum/period)) := by rw [pow_add,pow_mul,root,one_pow,mul_one]
    _ = _ := by rw [Nat.mod_add_div]; exact pow_add u _ _

end RightCarryLabel

namespace FramedProductData

open SymPlGH.Envelope

variable {q period : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)
  {conjugate : D.presentation.field.K →+* D.presentation.field.K}

local notation "rows" => rightPowerConjugateRows (P := D.presentation) conjugate 2

/-- The original fine phase is a ratio of two original row
entries whose powers already equal one, in the same field. -/
theorem rightFinePhase_pow_period
    (fine : FieldReaderClassChart conjugate rows q) (positive : 0 < q)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1) (x : Fin q) :
    fieldReaderPhase conjugate rows q x ^ period = 1 := by
  let anchor : Fin q := ⟨0,positive⟩
  have rowRoot (y : Fin q) : rows y anchor ^ period = 1 := by
    unfold rightPowerConjugateRows
    rw [← map_pow,← pow_mul,Nat.mul_comm 2 period,pow_mul,torsion,one_pow,map_one]
  have phase := congrArg (fun u : D.presentation.field.K => u^period) (fine.row x anchor)
  rw [rowRoot,mul_pow,rowRoot,mul_one] at phase
  exact phase.symm

end FramedProductData
end SymPlGH.TwoSorted
