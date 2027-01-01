module

public import SymPlGH.Problem.TwoPrimary.TwoPrimaryReverseOdd

/-!
# Read the discarded word as products of fixed odd mark tables
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.TwoPrimaryMarkLift

open scoped Classical

variable {q m n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : TwoPrimaryMarkLift (m := m) (n := n) P R}
  (O : TwoPrimaryOriginalBlock D)

set_option backward.isDefEq.respectTransparency false in
/-- On a dephased chart, the discarded coefficient at a vertex is
the product of a fixed odd table for each mark. The tables keep the
actual supports of the discarded fibres. The whole-word zero test
is the one in the exact reverse reduction. -/
theorem exists_wholeWordOddFields_of_dephasedMarkPowers
    (roots : ∀ side, ShoreMarkRoots P side D.period.fullPeriod)
    (gaugeOne : ∀ side i, O.gauge side i = 1)
    (constantOdd : ∀ side (mark : ShoreMark P side) i j,
      D.discarded side i = D.discarded side j →
      numberedMarkTable P side mark i ≠ 0 → numberedMarkTable P side mark j ≠ 0 →
      numberedMarkTable P side mark i ^ D.period.twoPeriod =
        numberedMarkTable P side mark j ^ D.period.twoPeriod) :
    ∃ (fields : WholeWordOddFields O)
      (oddMark : (side : Bool) → ShoreMark P side → Fin m → P.field.K),
      (∀ side mark a, oddMark side mark a = 0 ∨ oddMark side mark a ^ D.period.oddPart = 1) ∧
      ∀ side word degree a, fields.localWeight side word degree a =
        (word.map (fun mark => oddMark side mark a)).prod := by
  obtain ⟨power,powerPos,recombine,killTwo,_⟩ := D.period.exists_positive_oddPower
  let colour (side : Bool) (a : Fin m) (x : Fin n) := (D.powered.onShore side).rowNumber.symm (a,x)
  let live (side : Bool) (mark : ShoreMark P side) (a : Fin m) :=
    ∃ x, numberedMarkTable P side mark (colour side a x) ≠ 0
  let oddMark (side : Bool) (mark : ShoreMark P side) (a : Fin m) :=
    if h : live side mark a then numberedMarkTable P side mark (colour side a (Classical.choose h)) ^ power else 0
  have actualGauge (side : Bool) (i : Fin q) : D.gauge side i = 1 := by
    rw [← O.gauge_projection side i,gaugeOne,one_pow]
  have phase (side : Bool) (x : Fin n) : D.phase side x = 1 :=
    actualGauge side (colour side (D.reference side) x)
  have evenRead (side : Bool) (mark : ShoreMark P side) (i : Fin q) :
      numberedMarkTable P side mark i ^ D.period.power =
        if D.discarded side i ∈ D.discardedSupport side mark then D.projectedField side mark (D.retained side i)
        else 0 := by
    have read := D.fieldRead side mark (D.discarded side i) (D.retained side i)
    have number := (D.powered.onShore side).rowNumber.symm_apply_apply i
    change numberedMarkTable P side mark ((D.powered.onShore side).rowNumber.symm
        ((D.powered.onShore side).rowNumber i)) ^ D.period.power *
      D.gauge side ((D.powered.onShore side).rowNumber.symm ((D.powered.onShore side).rowNumber i)) ^
        (R.shoreGrade side mark) = _ at read
    simpa only [number,actualGauge,phase,one_pow,mul_one] using read
  have sourceRoot (side : Bool) (mark : ShoreMark P side) (i : Fin q) :
      numberedMarkTable P side mark i = 0 ∨ numberedMarkTable P side mark i ^ D.period.fullPeriod = 1 := by
    cases side
    · exact roots false mark ⟨.inl i,rfl⟩
    · exact roots true mark ⟨.inr i,rfl⟩
  have factor (side : Bool) (mark : ShoreMark P side) (i : Fin q) :
      numberedMarkTable P side mark i =
        oddMark side mark (D.discarded side i) * D.projectedField side mark (D.retained side i) := by
    let a := D.discarded side i
    let x := D.retained side i
    let f := numberedMarkTable P side mark
    change f i = oddMark side mark a * D.projectedField side mark x
    by_cases has : live side mark a
    · let j := colour side a (Classical.choose has)
      have liveJ : f j ≠ 0 := Classical.choose_spec has
      have same : D.discarded side j = a := by
        change ((D.powered.onShore side).rowNumber ((D.powered.onShore side).rowNumber.symm
          (a,Classical.choose has))).1 = a
        rw [Equiv.apply_symm_apply]
      have member : a ∈ D.discardedSupport side mark := by
        by_contra absent
        have zero := evenRead side mark j
        rw [same,ite_eq_right absent] at zero
        exact pow_ne_zero _ liveJ zero
      have retained : f i ^ D.period.power = D.projectedField side mark x := by
        simpa only [a,x,ite_eq_left member] using evenRead side mark i
      rw [show oddMark side mark a = f j ^ power from dite_eq_left has,← retained]
      by_cases liveI : f i ≠ 0
      · have base := constantOdd side mark i j same.symm liveI liveJ
        have comp : f i ^ power = f j ^ power := by
          obtain ⟨k,kRead⟩ := killTwo
          rw [kRead,pow_mul,pow_mul,base]
        rw [← comp,← pow_add,Nat.add_comm,pow_eq_pow_of_modEq recombine
          ((sourceRoot side mark i).resolve_left liveI),pow_one]
      · simp only [not_ne_iff.mp liveI,zero_pow D.period.power_pos.ne',mul_zero]
    · have zero : f i = 0 := by
        by_contra liveI
        have same : colour side a x = i := (D.powered.onShore side).rowNumber.symm_apply_apply i
        exact has ⟨x,by rwa [same]⟩
      rw [zero,show oddMark side mark a = 0 from dite_eq_right has,zero_mul]
  let readOdd (side : Bool) (word : List (ShoreMark P side)) (_ : ℕ) (a : Fin m) :=
    (word.map (fun mark => oddMark side mark a)).prod
  have wordRead (side : Bool) (word : List (ShoreMark P side)) (i : Fin q) :
      sourceWordValue P side word i =
        readOdd side word 0 (D.discarded side i) * D.projectedWordValue side word (D.retained side i) := by
    induction word with
    | nil => simp [sourceWordValue,projectedWordValue,readOdd]
    | cons mark word ih =>
      change numberedMarkTable P side mark i * sourceWordValue P side word i =
        (oddMark side mark (D.discarded side i) * readOdd side word 0 (D.discarded side i)) *
          (D.projectedField side mark (D.retained side i) * D.projectedWordValue side word (D.retained side i))
      rw [factor,ih]
      ac_rfl
  let fields : WholeWordOddFields O := ⟨readOdd,by
    intro side word degree i _ _
    simpa only [fullDatum,readOdd,gaugeOne,phase,one_pow,mul_one] using wordRead side word i⟩
  refine ⟨fields,oddMark,?_,fun _ _ _ _ => rfl⟩
  intro side mark a
  by_cases has : live side mark a
  · let i := colour side a (Classical.choose has)
    have read := (sourceRoot side mark i).resolve_left (Classical.choose_spec has)
    right
    rw [show oddMark side mark a = numberedMarkTable P side mark i ^ power from dite_eq_left has,← pow_mul]
    have divides : D.period.fullPeriod ∣ power * D.period.oddPart := by
      obtain ⟨k,same⟩ := killTwo
      rw [same,Nat.mul_right_comm]
      exact dvd_mul_right _ _
    exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one read).trans divides)
  · exact Or.inl (dite_eq_right has)

end SymPlGH.TwoSorted.TwoPrimaryMarkLift
