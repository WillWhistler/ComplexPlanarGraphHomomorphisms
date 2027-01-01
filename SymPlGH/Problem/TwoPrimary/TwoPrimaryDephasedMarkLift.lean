module

public import SymPlGH.Problem.TwoPrimary.TwoPrimarySupportedMarkLift
public import SymPlGH.Problem.TwoPrimary.TwoPrimaryReverseWord

/-!
# Read the two-primary marks in a dephased tensor product
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.TwoPrimaryMarkLift

open scoped Classical Matrix

variable {q m n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (row column : Fin q ≃ Fin m × Fin n)

abbrev TwoPrimaryDephasedMarkLift.numbering (side : Bool) := if side then column else row
open TwoPrimaryDephasedMarkLift

abbrev markedTable (side : Bool) (mark : ShoreMark P side) (a : Fin m) (x : Fin n) :=
  numberedMarkTable P side mark ((numbering row column side).symm (a,x))

set_option backward.isDefEq.respectTransparency false in
/-- In the exact dephased odd-by-two-primary chart, Cartesian
support and constancy of the supported two-primary part realize the
mark lift. A zero source mark has a zero projected table, so it
requires no exception in the legal-word oracle encoding. -/
theorem exists_of_dephasedSupportedPowers
    (positive : 0 < q) (period : TwoPrimaryProjectionPeriod) (entryExponent : ℕ)
    (entry_le : entryExponent ≤ period.twoExponent)
    (oddBlock : Fin m → Fin m → P.field.K) (core : Fin n → Fin n → P.field.K)
    (read : ∀ i j, P.block i j = oddBlock (row i).1 (column j).1 * core (row i).2 (column j).2)
    (oddRoot : ∀ a b, oddBlock a b ^ period.oddPart = 1)
    (coreRoot : ∀ a b, core a b ^ (2 ^ entryExponent) = 1)
    (hadamard : Matrix.IsHadamard fun i j => P.field.complexEmbedding (core i j))
    (orderDivides : ∀ side, R.shoreOrder side ∣ period.fullPeriod)
    (cartesian : ∀ side mark a x, markedTable (P := P) row column side mark a x ≠ 0 ↔
      (∃ y, markedTable (P := P) row column side mark a y ≠ 0) ∧
      (∃ b, markedTable (P := P) row column side mark b x ≠ 0))
    (samePower : ∀ side mark a b x,
      markedTable (P := P) row column side mark a x ≠ 0 →
      markedTable (P := P) row column side mark b x ≠ 0 →
      markedTable (P := P) row column side mark a x ^ period.power =
        markedTable (P := P) row column side mark b x ^ period.power) :
    ∃ (lift : TwoPrimaryMarkLift (m := m) (n := n) P R) (original : TwoPrimaryOriginalBlock lift),
      lift.period = period ∧ lift.projectedBlock = core ∧ original.oddBlock = oddBlock ∧
      (∀ side i, lift.discarded side i = (numbering row column side i).1) ∧
      (∀ side i, lift.retained side i = (numbering row column side i).2) ∧
      ∀ side i, original.gauge side i = 1 := by
  let entryPeriod := 2 ^ entryExponent
  have entryDivides : entryPeriod ∣ period.twoPeriod := Nat.pow_dvd_pow _ entry_le
  have same : period.power ≡ 1 [MOD entryPeriod] := period.power_mod_two.of_dvd entryDivides
  have poweredRead (i j : Fin q) : P.block i j ^ period.power =
      (1 : P.field.K) * core (row i).2 (column j).2 * (1 : P.field.K) := by
    have erase : oddBlock (row i).1 (column j).1 ^ period.power = 1 := by
      obtain ⟨k,eq⟩ := period.odd_dvd_power
      rw [eq,pow_mul,oddRoot,one_pow]
    rw [read,mul_pow,erase,pow_eq_pow_of_modEq same (coreRoot _ _),pow_one,mul_one]
  let chart := TwoPrimaryPoweredBlock.ofHadamard row column core (fun _ => 1) (fun _ => 1)
    poweredRead (fun _ => one_pow _) (fun _ => one_pow _) entryDivides coreRoot P.field.complexEmbedding hadamard
  have chartNumber (side : Bool) : (chart.onShore side).rowNumber = numbering row column side := by
    cases side <;> rfl
  have gauge (side : Bool) (i : Fin q) : (chart.onShore side).leftGauge i = 1 := by
    cases side <;> rfl
  let reference : Fin m := (row ⟨0,positive⟩).1
  let value := markedTable (P := P) row column
  let visible (side : Bool) (mark : ShoreMark P side) := ∃ a x, value side mark a x ≠ 0
  let support (side : Bool) (mark : ShoreMark P side) : Finset (Fin m) :=
    if visible side mark then Finset.univ.filter (fun a => ∃ x, value side mark a x ≠ 0) else Finset.univ
  have inhabited (side : Bool) (mark : ShoreMark P side) : (support side mark).Nonempty := by
    by_cases live : visible side mark
    · obtain ⟨a,x,hit⟩ := live
      exact ⟨a,by simp only [support,ite_eq_left (show visible side mark from ⟨a,x,hit⟩),
        Finset.mem_filter,Finset.mem_univ,true_and]; exact ⟨x,hit⟩⟩
    · exact ⟨reference,by simp only [support,ite_eq_right live,Finset.mem_univ]⟩
  have never (side : Bool) (mark : ShoreMark P side) (a : Fin m) (x : Fin n)
      (outside : a ∉ support side mark) : value side mark a x = 0 := by
    by_contra live
    have visibleMark : visible side mark := ⟨a,x,live⟩
    exact outside (by simpa only [support,ite_eq_left visibleMark,Finset.mem_filter,Finset.mem_univ,true_and]
      using (show ∃ y, value side mark a y ≠ 0 from ⟨x,live⟩))
  have agree (side : Bool) (mark : ShoreMark P side) (a b : Fin m) (x : Fin n)
      (allowA : a ∈ support side mark) (allowB : b ∈ support side mark) :
      value side mark a x ^ period.power = value side mark b x ^ period.power := by
    by_cases liveX : ∃ a, value side mark a x ≠ 0
    · obtain ⟨c,liveC⟩ := liveX
      have visibleMark : visible side mark := ⟨c,x,liveC⟩
      have anyA : ∃ y, value side mark a y ≠ 0 := by
        simpa only [support,ite_eq_left visibleMark,Finset.mem_filter,Finset.mem_univ,true_and] using allowA
      have anyB : ∃ y, value side mark b y ≠ 0 := by
        simpa only [support,ite_eq_left visibleMark,Finset.mem_filter,Finset.mem_univ,true_and] using allowB
      exact samePower side mark a b x ((cartesian side mark a x).mpr ⟨anyA,c,liveC⟩)
        ((cartesian side mark b x).mpr ⟨anyB,c,liveC⟩)
    · have zero (i : Fin m) : value side mark i x = 0 := by
        by_contra live
        exact liveX ⟨i,live⟩
      rw [zero a,zero b]
  let lift := ofSupportedReads (P := P) (R := R) period chart entryExponent entry_le coreRoot
    (fun side i => by rw [gauge]; exact one_pow _) orderDivides (fun _ => reference)
    (fun side a x => by
      change (chart.onShore side).leftGauge ((chart.onShore side).rowNumber.symm (a,x)) ^
          period.projectedOrder (R.shoreOrder side) =
        (chart.onShore side).leftGauge ((chart.onShore side).rowNumber.symm (reference,x)) ^
          period.projectedOrder (R.shoreOrder side)
      simp only [gauge]) support inhabited
    (fun side mark a x absent => by
      change numberedMarkTable P side mark ((chart.onShore side).rowNumber.symm (a,x)) = 0
      rw [chartNumber]
      exact never side mark a x absent)
    (fun side mark a b x ha hb => by
      let coord := (chart.onShore side).rowNumber
      change numberedMarkTable P side mark (coord.symm (a,x)) ^ period.power *
          (chart.onShore side).leftGauge (coord.symm (a,x)) ^ (R.shoreGrade side mark) =
        numberedMarkTable P side mark (coord.symm (b,x)) ^ period.power *
          (chart.onShore side).leftGauge (coord.symm (b,x)) ^ (R.shoreGrade side mark)
      simp only [gauge,one_pow,mul_one,coord,chartNumber]
      exact agree side mark a b x ha hb)
  let original : TwoPrimaryOriginalBlock lift := {
    oddBlock := oddBlock
    gauge := fun _ _ => 1
    entry_read := by
      intro i j
      change P.block i j = 1 *
        (oddBlock ((chart.onShore false).rowNumber i).1 ((chart.onShore true).rowNumber j).1 *
          core ((chart.onShore false).rowNumber i).2 ((chart.onShore true).rowNumber j).2) * 1
      rw [chartNumber false,chartNumber true,one_mul,mul_one]
      exact read i j
    gauge_root := fun _ _ => one_pow _
    gauge_projection := fun side i => (one_pow _).trans (gauge side i).symm }
  have projected : lift.projectedBlock = core := by
    funext i j
    change (chart.onShore false).leftGauge ((chart.onShore false).rowNumber.symm (reference,i)) * core i j *
      (chart.onShore true).leftGauge ((chart.onShore true).rowNumber.symm (reference,j)) = core i j
    rw [gauge,gauge,one_mul,mul_one]
  exact ⟨lift,original,rfl,projected,rfl,
    fun side i => congrArg (fun e : Fin q ≃ Fin m × Fin n => (e i).1) (chartNumber side),
    fun side i => congrArg (fun e : Fin q ≃ Fin m × Fin n => (e i).2) (chartNumber side),
    fun _ _ => rfl⟩

end SymPlGH.TwoSorted.TwoPrimaryMarkLift
