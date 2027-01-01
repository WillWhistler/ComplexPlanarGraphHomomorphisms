module

public import SymPlGH.Problem.TwoPrimary.TwoPrimaryPendantWord

/-!
# The induced palette of the retained two-primary chart

The projected generator list keeps the original label positions. A
word therefore carries its literal source occurrences and projects
its grade to the two-part of the appropriate shore order.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.TwoPrimaryMarkLift

open scoped Classical BigOperators

noncomputable section

variable {q m n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : TwoPrimaryMarkLift (m := m) (n := n) P R)

/-- One generator for each original label, with the projected block
and the same exact coefficient presentation. -/
def inducedPalette : Presentation n n where
  field := P.field
  block := D.projectedBlock
  leftFields := List.ofFn (fun mark : ShoreMark P false => D.projectedField false mark)
  rightFields := List.ofFn (fun mark : ShoreMark P true => D.projectedField true mark)

/-- Return a projected label to the original position that named it. -/
def sourceLabel (side : Bool) : ShoreMark D.inducedPalette side ≃ ShoreMark P side := by
  cases side
  · exact finCongr (List.length_ofFn)
  · exact finCongr (List.length_ofFn)

/-- The table of an induced mark at `x` is the projected field of its source label at `x`. -/
theorem inducedMark_read (side : Bool) (mark : ShoreMark D.inducedPalette side) (x : Fin n) :
    numberedMarkTable D.inducedPalette side mark x = D.projectedField side (D.sourceLabel side mark) x := by
  cases side <;> exact congrFun (List.get_ofFn _ _) x

/-- The projected order is positive. -/
theorem projectedOrder_pos (side : Bool) : 0 < D.projectedOrder side :=
  Nat.gcd_pos_of_pos_right (R.shoreOrder side) D.period.twoPeriod_pos

/-- The degree test on the new shore uses the two-part of its source
order. No equality of the two shore orders is required. -/
def inducedGrading : ResiduePalette D.inducedPalette where
  leftOrder := D.projectedOrder false
  rightOrder := D.projectedOrder true
  leftPositive := D.projectedOrder_pos false
  rightPositive := D.projectedOrder_pos true
  left_grade mark := D.projectedGrade false (D.sourceLabel false mark)
  right_grade mark := D.projectedGrade true (D.sourceLabel true mark)
  leftGrade_lt _ := Nat.mod_lt _ (D.projectedOrder_pos false)
  rightGrade_lt _ := Nat.mod_lt _ (D.projectedOrder_pos true)

/-- The grade of the source word of an induced mark word is congruent to the induced grade of the
    word modulo the projected order. -/
theorem sourceWord_grade (side : Bool) (word : List (ShoreMark D.inducedPalette side)) :
    EffectiveProduct.markGrade R side (word.map (D.sourceLabel side)) ≡
      EffectiveProduct.markGrade D.inducedGrading side word [MOD D.projectedOrder side] := by
  induction word with
  | nil => exact Nat.ModEq.refl _
  | cons mark word ih =>
    have head :
        R.shoreGrade side (D.sourceLabel side mark) ≡
          D.inducedGrading.shoreGrade side mark [MOD D.projectedOrder side] := by
      cases side <;> exact (Nat.mod_modEq _ _).symm
    exact head.add ih

/-- The projected value of the source word of a mark word is the product of the numbered mark
    tables. -/
theorem sourceWord_value (side : Bool) (word : List (ShoreMark D.inducedPalette side)) (x : Fin n) :
    D.projectedWordValue side (word.map (D.sourceLabel side)) x =
      (word.map (fun mark => numberedMarkTable D.inducedPalette side mark x)).prod := by
  simp only [projectedWordValue,List.map_map,Function.comp_def,inducedMark_read]
  rfl

private theorem pow_multiple {K : Type} [Monoid K] {value : K} {d e : ℕ}
    (root : value ^ d = 1) (divides : d ∣ e) : value ^ e = 1 := by
  obtain ⟨r,rfl⟩ := divides
  rw [pow_mul,root,one_pow]

/-- Source root-or-zero data descend to the joint two-primary period.
The scalar field and the actual support identities are unchanged. -/
theorem projectedField_rootOrZero
    (roots : ∀ side, ShoreMarkRoots P side D.period.fullPeriod)
    (side : Bool) (mark : ShoreMark P side) (x : Fin n) :
    D.projectedField side mark x = 0 ∨ D.projectedField side mark x ^ D.period.twoPeriod = 1 := by
  by_cases zero : D.projectedField side mark x = 0
  · exact Or.inl zero
  right
  obtain ⟨a, mem⟩ := D.discardedNonempty side mark
  let i := (D.powered.onShore side).rowNumber.symm (a,x)
  let u := numberedMarkTable P side mark i
  let grade := R.shoreGrade side mark
  have fieldRead :
      u ^ D.period.power * D.gauge side i ^ grade =
        D.projectedField side mark x * D.phase side x ^ grade := by
    simpa only [mem,ite_true] using D.fieldRead side mark a x
  have live : u ≠ 0 := by
    intro hz
    rw [hz,zero_pow D.period.power_pos.ne',zero_mul] at fieldRead
    exact (mul_ne_zero zero (pow_ne_zero _ (D.phase_ne_zero side x))) fieldRead.symm
  have sourceRoot : u = 0 ∨ u ^ D.period.fullPeriod = 1 := by
    cases side
    · exact roots false mark ⟨.inl i,rfl⟩
    · exact roots true mark ⟨.inr i,rfl⟩
  have powerRoot : (u ^ D.period.power) ^ D.period.twoPeriod = 1 := by
    rw [← pow_mul]
    exact pow_multiple (sourceRoot.resolve_left live) D.period.fullPeriod_dvd_power_mul_twoPeriod
  have gaugeRoot : (D.gauge side i ^ grade) ^ D.period.twoPeriod = 1 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,(D.powered.onShore side).leftRoot,one_pow]
  have phaseRoot : (D.phase side x ^ grade) ^ D.period.twoPeriod = 1 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,D.phase_root,one_pow]
  have poweredRead := congrArg (fun value => value ^ D.period.twoPeriod) fieldRead
  rw [mul_pow,mul_pow,powerRoot,gaugeRoot,phaseRoot,mul_one,mul_one] at poweredRead
  exact poweredRead.symm

end
end SymPlGH.TwoSorted.TwoPrimaryMarkLift
