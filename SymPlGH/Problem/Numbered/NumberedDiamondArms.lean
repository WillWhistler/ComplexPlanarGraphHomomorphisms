module

public import SymPlGH.Problem.DoubleDiamondNumberedCode

/-!
# The exact four arm occurrence numbers

The offsets enumerate the four parallel blocks of a physical
opposite diamond. Each numbered occurrence retains both directed
ends and the original cross label.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

def armOffset (period : ℕ) (e : Fin 4) : ℕ :=
  if e.val = 0 then 0 else if e.val = 1 then 1 else if e.val = 2 then period else 2*period-1

abbrev NumberedDiamondArms.Arms (period : ℕ) := Σ e : Fin 4, Fin (oppositeDiamondCopies period e)
open NumberedDiamondArms

theorem armIndex_lt (period : ℕ) (positive : 0 < period) (e : Arms period) :
    armOffset period e.1 + e.2.val < 2*period := by
  obtain ⟨edge,j⟩ := e
  have bound := j.isLt
  fin_cases edge <;> simp [armOffset,oppositeDiamondCopies] at bound ⊢ <;> omega

def armIndex (period : ℕ) (positive : 0 < period) (e : Arms period) : Fin (2*period) :=
  ⟨armOffset period e.1 + e.2.val,armIndex_lt period positive e⟩

theorem armIndex_injective (period : ℕ) (positive : 0 < period) :
    Function.Injective (armIndex period positive) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ same
  have read : armOffset period a+x.val = armOffset period b+y.val := congrArg Fin.val same
  have x_lt := x.isLt
  have y_lt := y.isLt
  have tag : a = b := by
    fin_cases a <;> fin_cases b <;>
      simp [armOffset,oppositeDiamondCopies] at read x_lt y_lt ⊢ <;> omega
  subst b
  have atSite : x = y := Fin.ext (Nat.add_left_cancel read)
  rw [atSite]

theorem NumberedDiamondArms.armCount (period : ℕ) (positive : 0 < period) : Fintype.card (Arms period) = 2*period := by
  have copies : (∑ e : Fin 4, oppositeDiamondCopies period e) = 2*period := by
    simp [Fin.sum_univ_succ,oppositeDiamondCopies]
    omega
  rw [← Nat.card_eq_fintype_card,Nat.card_sigma]
  simpa only [Nat.card_fin] using copies

/-- The parallel arms have their literal ordered numbering. -/
def numberedDiamondArmEquiv (period : ℕ) (positive : 0 < period) :
    Arms period ≃ Fin (2*period) :=
  Equiv.ofBijective (armIndex period positive)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨armIndex_injective period positive,(armCount period positive).trans (Fintype.card_fin _).symm⟩)

/-- The numbered diamond arm row at the number of an arm records its parity offset and half index. -/
theorem numberedDiamondArmEquiv_read (period : ℕ) (positive : 0 < period) (edge : Arms period) :
    (numberedDiamondArms period)[(numberedDiamondArmEquiv period positive edge).val]? =
      some (2+edge.1.val%2,edge.1.val/2,0) := by
  obtain ⟨e,j⟩ := edge
  have bound := j.isLt
  change (numberedDiamondArms period)[armOffset period e+j.val]? = _
  fin_cases e <;> simp [oppositeDiamondCopies] at bound
  all_goals
    simp [numberedDiamondArms,armOffset]
  · rw [bound]
    rfl
  · rw [show 1+j.val = j.val+1 by omega,List.getElem?_cons_succ,
      List.getElem?_append_left (by simpa using bound),List.getElem?_replicate_of_lt bound]
  · rw [show period+j.val = (period+j.val-1)+1 by omega,List.getElem?_cons_succ,
      List.getElem?_append_right (by simp only [List.length_replicate]; omega),
      List.length_replicate,show period+j.val-1-(period-1) = j.val by omega,
      List.getElem?_append_left (by simpa using bound),List.getElem?_replicate_of_lt bound]
  · rw [bound,Nat.add_zero,show 2*period-1 = (2*period-2)+1 by omega,List.getElem?_cons_succ,
      List.getElem?_append_right (by simp only [List.length_replicate]; omega),
      List.length_replicate,show 2*period-2-(period-1) = period-1 by omega,
      List.getElem?_append_right (by simpa only [List.length_replicate] using (le_rfl : period-1 ≤ period-1)),
      List.length_replicate,Nat.sub_self]
    rfl

end SymPlGH.TwoSorted
