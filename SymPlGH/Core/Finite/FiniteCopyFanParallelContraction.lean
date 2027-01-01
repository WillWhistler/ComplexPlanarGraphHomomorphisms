module

public import SymPlGH.Core.Finite.FiniteGroupCopyOuterCapStep

/-!
# Scalar laws for parallel joins of copy blocks

One joined pair forces the two copied labels to agree. Additional
parallel joins preserve the coefficient-one copy table whenever a
surviving port fixes that label.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical BigOperators

variable {D K : Type} [Fintype D] [DecidableEq D] [CommSemiring K]

omit [Fintype D] [DecidableEq D] in
/-- An assignment with a new last entry is constant exactly when the old part is constant with that
    value. -/
theorem snoc_copy_iff {a : ℕ}
    (left : Fin a → D) (x : D) :
    (∃ v : D, Fin.snoc left x = (fun _ => v)) ↔
      left = (fun _ => x) := by
  constructor
  · rintro ⟨v, h⟩
    have hx : x = v := by
      have hi := congrFun h (Fin.last a)
      simpa using hi
    funext i
    have hi := congrFun h i.castSucc
    simpa [hx] using hi
  · intro h
    refine ⟨x, ?_⟩
    funext i
    cases i using Fin.lastCases with
    | last => simp
    | cast j => simpa using congrFun h j

omit [Fintype D] [DecidableEq D] in
/-- An assignment with a new first entry is constant exactly when the rest is constant with that
    value. -/
theorem cons_copy_iff {b : ℕ}
    (right : Fin b → D) (x : D) :
    (∃ v : D, Fin.cons x right = (fun _ => v)) ↔
      right = (fun _ => x) := by
  constructor
  · rintro ⟨v, h⟩
    have hx : x = v := by
      have hi := congrFun h (0 : Fin (b+1))
      simpa using hi
    funext i
    have hi := congrFun h i.succ
    simpa [hx] using hi
  · intro h
    refine ⟨x, ?_⟩
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ j => simpa using congrFun h j

omit [Fintype D] [DecidableEq D] in
/-- An appended word is constant exactly when both parts are constant with the same value. -/
theorem append_copy_iff {a b : ℕ} (ha : 0 < a)
    (left : Fin a → D) (right : Fin b → D) :
    (∃ v : D, Fin.append left right = (fun _ => v)) ↔
      left = (fun _ => left ⟨0, ha⟩) ∧
        right = (fun _ => left ⟨0, ha⟩) := by
  constructor
  · rintro ⟨v, h⟩
    have hl : left = (fun _ => v) := by
      funext i
      have hi := congrFun h (Fin.castAdd b i)
      simpa using hi
    have hr : right = (fun _ => v) := by
      funext i
      have hi := congrFun h (Fin.natAdd a i)
      simpa using hi
    have hv : left ⟨0, ha⟩ = v := by
      have hi := congrFun hl ⟨0, ha⟩
      simpa using hi
    exact ⟨by simpa [hv] using hl, by simpa [hv] using hr⟩
  · rintro ⟨hl, hr⟩
    refine ⟨left ⟨0, ha⟩, ?_⟩
    funext i
    cases i using Fin.addCases with
    | left j =>
        rw [Fin.append_left]
        exact congrFun hl j
    | right j =>
        rw [Fin.append_right]
        exact congrFun hr j

/-- Summing over one common label produces exactly the copy test on
the concatenated surviving blocks. -/
theorem parallel_copy_sum {a b : ℕ} (ha : 0 < a)
    (left : Fin a → D) (right : Fin b → D) :
    (∑ x : D,
      (if left = (fun _ => x) then (1 : K) else 0) *
        (if right = (fun _ => x) then (1 : K) else 0)) =
      if ∃ v : D, Fin.append left right = (fun _ => v)
      then (1 : K) else 0 := by
  rw [constantTuple_sum a ha left
    (fun x => if right = (fun _ => x) then (1 : K) else 0)]
  have hcond := append_copy_iff ha left right
  by_cases hl : left = (fun _ => left ⟨0, ha⟩)
  · by_cases hr : right = (fun _ => left ⟨0, ha⟩)
    · have hex : ∃ v : D,
          Fin.append left right = (fun _ => v) :=
        hcond.mpr ⟨hl, hr⟩
      simp only [ite_eq_left hl, ite_eq_left hr, ite_eq_left hex]
    · have hno : ¬ ∃ v : D,
          Fin.append left right = (fun _ => v) :=
        fun h => hr (hcond.mp h).2
      simp only [ite_eq_left hl, ite_eq_right hr, ite_eq_right hno]
  · have hno : ¬ ∃ v : D,
        Fin.append left right = (fun _ => v) :=
      fun h => hl (hcond.mp h).1
    simp only [ite_eq_right hl, ite_eq_right hno]

end SymPlGH.Core
