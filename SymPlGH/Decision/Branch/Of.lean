module

public import SymPlGH.Decision.Branch.ChoiceProg
public import SymPlGH.Decision.Branch.OrderOne
public import SymPlGH.Decision.Compile.Bal.PosSearch
public import SymPlGH.Evaluation.Parity.Export

@[expose] public section

attribute [local simp] Function.swap

/-!
# The branch of a sheet code and the order-one branch

See Section 45. `branchOf` reads the mode of the code
and the two tests `orderOneB` (order one) and `oddB` (a nonzero odd moment, on the sole shore in
ordinary mode and on either shore in sorted mode).

* `branchOf_computable`.
* `branchOf_ordinary` / `branchOf_sorted`: the branch of a code denoting a
  sheet, in terms of the lift of the sheet (order one; otherwise the odd
  moments of Theorem 17.1, the odd nonzero tag of Lemma 45.1).
* `orderOneSpec`, `orderOne_sound`: the order-one branch accepts every shape
  with no test; a code of this branch denotes a sheet with FRT.
-/

noncomputable section

namespace SymPlGH.Decision.Branch

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Assembly
open SymPlGH.Decision.Compile.Bal
open PlanarCounting.Statement SymPlGH.GHStatement

/-- **The branch of a code** (Lemma 45.1). -/
def branchOf (c : SheetCode) : Branch :=
  bif orderOneB c then .orderOne
  else bif c.ordinary then (bif oddB c then .ordinaryOdd else .ordinaryEven)
  else (bif oddB c then .sortedOdd else .sortedEven)

/-- The branch of a sheet code is computable. -/
theorem branchOf_computable : Computable branchOf := by
  have hord : Computable fun c : SheetCode => c.ordinary := Computable.fst
  have hb (b : Branch) : Computable fun _ : SheetCode => b := Computable.const b
  exact Computable.cond orderOneB_computable (hb _)
    (Computable.cond hord (Computable.cond oddB_computable (hb _) (hb _))
      (Computable.cond oddB_computable (hb _) (hb _)))

/-- A code is on the order-one branch exactly when the order-one test passes.
    Lemma 45.1 -/
theorem branchOf_eq_orderOne {c : SheetCode} : branchOf c = .orderOne ↔ orderOneB c = true := by
  unfold branchOf
  cases orderOneB c <;> cases c.ordinary <;> cases oddB c <;> simp

/-- The branch of an ordinary code: order one, or the parity of the moments. -/
theorem branchOf_of_ordinary {c : SheetCode} (ho : c.ordinary = true) :
    (branchOf c = .ordinaryEven ↔ orderOneB c = false ∧ oddB c = false) ∧
    (branchOf c = .ordinaryOdd ↔ orderOneB c = false ∧ oddB c = true) := by
  unfold branchOf
  rw [ho]
  cases orderOneB c <;> cases oddB c <;> simp

/-- The branch of a sorted code: order one, or the odd nonzero tag. -/
theorem branchOf_of_sorted {c : SheetCode} (ho : c.ordinary = false) :
    (branchOf c = .sortedEven ↔ orderOneB c = false ∧ oddB c = false) ∧
    (branchOf c = .sortedOdd ↔ orderOneB c = false ∧ oddB c = true) := by
  unfold branchOf
  rw [ho]
  cases orderOneB c <;> cases oddB c <;> simp

/-- The ordinary branches are never taken at a sorted code, nor the sorted ones at an ordinary code. -/
theorem branchOf_mode {c : SheetCode} :
    (branchOf c = .ordinaryOdd ∨ branchOf c = .ordinaryEven → c.ordinary = true) ∧
    (branchOf c = .sortedOdd ∨ branchOf c = .sortedEven → c.ordinary = false) := by
  unfold branchOf
  cases orderOneB c <;> cases h : c.ordinary <;> cases oddB c <;> simp

/-- **The branch at an ordinary sheet** (Lemma 45.1), in terms of its
normalized lift (`Evaluation.Parity.sheetLift`, the lift of
`ordinary_case_split`). -/
theorem branchOf_ordinary {q : ℕ} {P : Presentation q} {c : SheetCode}
    (hd : Denotes c (.ordinary P)) (sheet : (EdgeProblem.ordinary P).IsSheet) :
    (branchOf c = .orderOne ↔ (Evaluation.Parity.sheetLift P sheet).order = 1) ∧
    (branchOf c = .ordinaryEven ↔ 2 ≤ (Evaluation.Parity.sheetLift P sheet).order ∧
      Evaluation.Parity.OddMomentsVanish (Evaluation.Parity.sheetLift P sheet)) ∧
    (branchOf c = .ordinaryOdd ↔ 2 ≤ (Evaluation.Parity.sheetLift P sheet).order ∧
      ¬ Evaluation.Parity.OddMomentsVanish (Evaluation.Parity.sheetLift P sheet)) := by
  set Lf := Evaluation.Parity.sheetLift P sheet
  have ho : c.ordinary = true := hd.1
  have h1 := ordinary_orderOneB_iff hd Lf.toPeriodicLift
  have h2 := ordinary_oddB_iff hd Lf
  have hpos := Lf.order_pos
  obtain ⟨he, hodd⟩ := branchOf_of_ordinary ho
  refine ⟨branchOf_eq_orderOne.trans h1, ?_, ?_⟩
  · rw [he, ← h2, Bool.eq_false_iff (b := orderOneB c), Ne, h1]
    constructor
    · rintro ⟨a, b⟩; exact ⟨by omega, b⟩
    · rintro ⟨a, b⟩; exact ⟨by omega, b⟩
  · rw [hodd, ← h2, Bool.eq_false_iff (b := orderOneB c), Ne, h1, Bool.not_eq_false]
    constructor
    · rintro ⟨a, b⟩; exact ⟨by omega, b⟩
    · rintro ⟨a, b⟩; exact ⟨by omega, b⟩

/-- **The branch at a sorted sheet** (Lemma 45.1), at any lift: order
one, or the vanishing of all odd class moments of both shores (even), or a
nonzero odd class moment on some shore (odd nonzero tag). -/
theorem branchOf_sorted {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K}
    {c : SheetCode} (hd : Denotes c (.sorted F B))
    (Lf : PeriodicLift fun x y => F.complexEmbedding (B x y)) :
    (branchOf c = .orderOne ↔ Lf.order = 1) ∧
    (branchOf c = .sortedEven ↔ 2 ≤ Lf.order ∧
      OddRowMomentsVanish Lf ∧ OddRowMomentsVanish Lf.transpose) ∧
    (branchOf c = .sortedOdd ↔ 2 ≤ Lf.order ∧
      ¬ (OddRowMomentsVanish Lf ∧ OddRowMomentsVanish Lf.transpose)) := by
  have ho : c.ordinary = false := hd.1
  have h1 := sorted_orderOneB_iff hd Lf
  have h2 := sorted_oddB_iff hd Lf
  have hpos := Lf.order_pos
  obtain ⟨he, hodd⟩ := branchOf_of_sorted ho
  refine ⟨branchOf_eq_orderOne.trans h1, ?_, ?_⟩
  · rw [he, ← h2, Bool.eq_false_iff (b := orderOneB c), Ne, h1]
    constructor
    · rintro ⟨a, b⟩; exact ⟨by omega, b⟩
    · rintro ⟨a, b⟩; exact ⟨by omega, b⟩
  · rw [hodd, ← h2, Bool.eq_false_iff (b := orderOneB c), Ne, h1, Bool.not_eq_false]
    constructor
    · rintro ⟨a, b⟩; exact ⟨by omega, b⟩
    · rintro ⟨a, b⟩; exact ⟨by omega, b⟩

end SymPlGH.Decision.Branch
