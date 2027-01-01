module

public import SymPlGH.Decision.Spaces.Graded.Strings
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.SetLike

/-!
# The string calculus as programs

Section 44 (adjacent letters are exchanged in decreasing factor order, adjacent opposites cancelled, and runs
of the indicated finite orders deleted) and Lemma 44.1 (a finite procedure clears all gaps before each rule
and takes the first available rule; for every overlap of two rule occurrences, including containments and
offsets, it takes the shortest bare string exhibiting it, and for the two first choices it continues by that
procedure).

Codes: a factor list `fac` (orders, `0` for an infinite factor), a letter `(i, s)` (factor, sign), a rule
`(kind, a, b)`: `(0, a, b)` the exchange `a b → b a`, `(1, (i, s), (0, false))` the cancellation of
`(i, s) (i, !s)`, `(2, (i, true), (0, false))` the deletion of the run of order `fac[i]`.

* `allRules`: every legal rule; `firstAt`: the leftmost occurrence of a legal rule, rules in the order of
  `allRules`; `applyAt`; `reducePath`: the first-rule procedure with the steps it takes, run with the
  bound `fuel` read from the length of the string;
* `overlaps`: for two rules and an offset, the shortest string exhibiting the overlap of their left
  sides, with the two first choices;
* correctness against `Factors.Step` (`firstAt_none`, `firstAt_some`, `reducePath_spec`): the program
  takes legal steps of `Factors.Step` and ends at an irreducible string.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.Graded

open SymPlGH.Decision.Spaces.Graded

/-- A grading letter as a code: factor and sign. -/
abbrev LetC := ℕ × Bool
/-- A rule as a code. -/
abbrev RuleC := ℕ × LetC × LetC

/-- The order of a factor (`0` infinite). -/
def ordAt (fac : List ℕ) (i : ℕ) : ℕ := fac.getD i 0

/-- The left side of a rule. -/
def rLhs (fac : List ℕ) (r : RuleC) : List LetC :=
  if r.1 = 0 then [r.2.1, r.2.2]
  else if r.1 = 1 then [r.2.1, (r.2.1.1, !r.2.1.2)]
  else List.replicate (ordAt fac r.2.1.1) (r.2.1.1, true)

/-- The right side of a rule. -/
def rRhs (r : RuleC) : List LetC := if r.1 = 0 then [r.2.2, r.2.1] else []

/-- The exchanges of two factors `j < i`, in every sign. -/
def exchRules (n : ℕ) : List RuleC :=
  (List.range n).flatMap fun i => (List.range i).flatMap fun j =>
    [true, false].flatMap fun s => [true, false].map fun s' => (0, (i, s), (j, s'))

/-- The cancellations at an infinite factor. -/
def cancelRules (fac : List ℕ) : List RuleC :=
  (List.range fac.length).flatMap fun i =>
    if ordAt fac i = 0 then [(1, (i, true), (0, false)), (1, (i, false), (0, false))] else []

/-- The deletions at a finite factor. -/
def delRules (fac : List ℕ) : List RuleC :=
  (List.range fac.length).flatMap fun i => if 2 ≤ ordAt fac i then [(2, (i, true), (0, false))] else []

/-- **Every legal rule**, in a fixed order. -/
def allRules (fac : List ℕ) : List RuleC := exchRules fac.length ++ cancelRules fac ++ delRules fac

/-- Whether the left side of a rule occurs at a position. -/
def occursAt (fac : List ℕ) (w : List LetC) (p : ℕ) (r : RuleC) : Bool :=
  decide ((w.drop p).take (rLhs fac r).length = rLhs fac r)

/-- **The first available rule**: leftmost position, rules in the order of `allRules`. -/
def firstAt (fac : List ℕ) (w : List LetC) : Option (ℕ × RuleC) :=
  ((List.range w.length).flatMap fun p =>
    (allRules fac).filterMap fun r => if occursAt fac w p r then some (p, r) else none).head?

/-- Apply a rule at a position. -/
def applyAt (fac : List ℕ) (w : List LetC) (p : ℕ) (r : RuleC) : List LetC :=
  w.take p ++ rRhs r ++ w.drop (p + (rLhs fac r).length)

/-- One step of the first-rule procedure, recording the step. -/
def stepR (fac : List ℕ) (acc : List (ℕ × RuleC) × List LetC) : List (ℕ × RuleC) × List LetC :=
  match firstAt fac acc.2 with
  | none => acc
  | some pr => (acc.1 ++ [pr], applyAt fac acc.2 pr.1 pr.2)

/-- The bound on the number of steps: `(ℓ + 1)(ℓ² + 1)` for a string of length `ℓ`. -/
def fuel (w : List LetC) : ℕ := (w.length + 1) * (w.length * w.length + 1)

/-- **The first-rule procedure** (Lemma 44.1): the steps taken and the irreducible string reached. -/
def reducePath (fac : List ℕ) (w : List LetC) : List (ℕ × RuleC) × List LetC :=
  (stepR fac)^[fuel w] ([], w)

/-- The overlap of the left sides of `r₁` (at `0`) and `r₂` (at offset `k`), when they agree on the
common positions: the shortest string exhibiting it. -/
def overlapAt (fac : List ℕ) (r₁ r₂ : RuleC) (k : ℕ) : Option (List LetC) :=
  let l₁ := rLhs fac r₁
  let l₂ := rLhs fac r₂
  if (l₁.drop k).take l₂.length = l₂.take (l₁.length - k) ∧ ¬ (r₁ = r₂ ∧ k = 0) then
    some (l₁ ++ l₂.drop (l₁.length - k))
  else none

/-- **The critical overlaps** (Lemma 44.1): the string, and the two first choices `(0, r₁)`, `(k, r₂)`;
containments and offsets in both orders arise from the ordered pairs. -/
def overlaps (fac : List ℕ) : List (List LetC × (ℕ × RuleC) × (ℕ × RuleC)) :=
  (allRules fac).flatMap fun r₁ => (allRules fac).flatMap fun r₂ =>
    (List.range (rLhs fac r₁).length).filterMap fun k =>
      (overlapAt fac r₁ r₂ k).map fun w => (w, (0, r₁), (k, r₂))

/-- The two complete reductions `L`, `M` of an overlap: each first choice followed by the first-rule
procedure. -/
def overlapPaths (fac : List ℕ) (o : List LetC × (ℕ × RuleC) × (ℕ × RuleC)) :
    (List (ℕ × RuleC) × List LetC) × (List (ℕ × RuleC) × List LetC) :=
  let a := reducePath fac (applyAt fac o.1 o.2.1.1 o.2.1.2)
  let b := reducePath fac (applyAt fac o.1 o.2.2.1 o.2.2.2)
  ((o.2.1 :: a.1, a.2), (o.2.2 :: b.1, b.2))

/-! ### Correctness against `Factors.Step` -/

namespace FactorsC

variable (Φ : Factors)

/-- The factor list of a set of factors. -/
def fac : List ℕ := List.ofFn Φ.ord

/-- The code of a letter. -/
def cl (a : GLetter Φ.n) : LetC := (a.1.val, a.2)

/-- Coding the letters of the string system is injective. -/
theorem cl_injective : Function.Injective (cl Φ) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  simp only [cl, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) h.2

/-- The code of a rule. -/
def cr : Rule Φ.n → RuleC
  | .exch a b => (0, (cl Φ) a, (cl Φ) b)
  | .cancel i s => (1, (i.val, s), (0, false))
  | .del i => (2, (i.val, true), (0, false))

/-- The coded factor list has one entry for each letter of the string system. -/
theorem length_fac : (fac Φ).length = Φ.n := by simp [fac]

/-- The order read from the coded factor list at `i` is the order of the `i`-th letter. -/
theorem ordAt_fac (i : Fin Φ.n) : ordAt (fac Φ) i.val = Φ.ord i := by
  simp [ordAt, fac, List.getD_eq_getElem?_getD]

/-- The left-hand side of a coded rule is the coded left-hand side of the rule. -/
theorem rLhs_cr (r : Rule Φ.n) : rLhs (fac Φ) ((cr Φ) r) = (r.lhs Φ).map (cl Φ) := by
  cases r with
  | exch a b => simp [cr, rLhs, Rule.lhs]
  | cancel i s => simp [cr, rLhs, Rule.lhs, cl]
  | del i => simp [cr, rLhs, Rule.lhs, cl, ordAt_fac, List.map_replicate]

/-- The right-hand side of a coded rule is the coded right-hand side of the rule. -/
theorem rRhs_cr (r : Rule Φ.n) : rRhs ((cr Φ) r) = r.rhs.map (cl Φ) := by
  cases r <;> simp [cr, rRhs, Rule.rhs]

/-- Every legal rule has a nonempty left-hand side. -/
theorem lhs_ne_nil {r : Rule Φ.n} (hr : r.Legal Φ) : r.lhs Φ ≠ [] := by
  cases r with
  | exch a b => simp [Rule.lhs]
  | cancel i s => simp [Rule.lhs]
  | del i =>
    simp only [Rule.Legal] at hr
    simp only [Rule.lhs, ne_eq, List.replicate_eq_nil_iff]
    omega

/-- The code of every legal rule lies in the enumerated list `allRules`. -/
theorem cr_mem_allRules {r : Rule Φ.n} (hr : r.Legal Φ) : (cr Φ) r ∈ allRules (fac Φ) := by
  simp only [allRules, List.mem_append]
  cases r with
  | exch a b =>
    refine Or.inl (Or.inl ?_)
    simp only [Rule.Legal] at hr
    simp only [exchRules, cr, cl, List.mem_flatMap, List.mem_range, List.mem_map, length_fac]
    refine ⟨a.1.val, a.1.isLt, b.1.val, hr, a.2, by cases a.2 <;> simp, b.2, by cases b.2 <;> simp, rfl⟩
  | cancel i s =>
    refine Or.inl (Or.inr ?_)
    simp only [Rule.Legal] at hr
    simp only [cancelRules, cr, List.mem_flatMap, List.mem_range, length_fac]
    refine ⟨i.val, i.isLt, ?_⟩
    cases s <;> simp [ordAt_fac, hr]
  | del i =>
    refine Or.inr ?_
    simp only [Rule.Legal] at hr
    simp only [delRules, cr, List.mem_flatMap, List.mem_range, length_fac]
    refine ⟨i.val, i.isLt, ?_⟩
    simp [ordAt_fac, hr]

/-- Every member of `allRules` is the code of a legal rule. -/
theorem exists_of_mem_allRules {x : RuleC} (hx : x ∈ allRules (fac Φ)) :
    ∃ r : Rule Φ.n, r.Legal Φ ∧ x = (cr Φ) r := by
  simp only [allRules, List.mem_append] at hx
  rcases hx with (hx | hx) | hx
  · simp only [exchRules, List.mem_flatMap, List.mem_range, List.mem_map, length_fac] at hx
    obtain ⟨i, hi, j, hj, s, -, s', -, rfl⟩ := hx
    exact ⟨.exch (⟨i, hi⟩, s) (⟨j, by omega⟩, s'), (by simp [Rule.Legal]; exact hj), rfl⟩
  · simp only [cancelRules, List.mem_flatMap, List.mem_range, length_fac] at hx
    obtain ⟨i, hi, hx⟩ := hx
    have ho := ordAt_fac Φ ⟨i, hi⟩
    split_ifs at hx with h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨.cancel ⟨i, hi⟩ true, by simp only [Rule.Legal]; rw [← ho]; exact h, rfl⟩
      · exact ⟨.cancel ⟨i, hi⟩ false, by simp only [Rule.Legal]; rw [← ho]; exact h, rfl⟩
    · simp at hx
  · simp only [delRules, List.mem_flatMap, List.mem_range, length_fac] at hx
    obtain ⟨i, hi, hx⟩ := hx
    have ho := ordAt_fac Φ ⟨i, hi⟩
    split_ifs at hx with h
    · simp only [List.mem_singleton] at hx
      subst hx
      exact ⟨.del ⟨i, hi⟩, by simp only [Rule.Legal]; rw [← ho]; exact h, rfl⟩
    · simp at hx

/-- Coding letters commutes with taking a prefix. -/
theorem map_cl_take (w : List (GLetter Φ.n)) (p : ℕ) : (w.map (cl Φ)).take p = (w.take p).map (cl Φ) :=
  (List.map_take ..).symm

/-- Coding letters commutes with dropping a prefix. -/
theorem map_cl_drop (w : List (GLetter Φ.n)) (p : ℕ) : (w.map (cl Φ)).drop p = (w.drop p).map (cl Φ) :=
  (List.map_drop ..).symm

/-- **No available rule means irreducible.** -/
theorem firstAt_none {w : List (GLetter Φ.n)} (h : firstAt (fac Φ) (w.map (cl Φ)) = none) :
    Φ.Irreducible w := by
  rintro w' ⟨u, v, r, hr, rfl, rfl⟩
  rw [firstAt, List.head?_eq_none_iff, List.flatMap_eq_nil_iff] at h
  have hne := (lhs_ne_nil Φ) hr
  have hp : u.length < ((u ++ r.lhs Φ ++ v).map (cl Φ)).length := by
    have : 0 < (r.lhs Φ).length := List.length_pos_iff.2 hne
    simp; omega
  have h1 := h u.length (List.mem_range.2 hp)
  rw [List.filterMap_eq_nil_iff] at h1
  have h2 := h1 _ ((cr_mem_allRules Φ) hr)
  have hocc : occursAt (fac Φ) ((u ++ r.lhs Φ ++ v).map (cl Φ)) u.length (cr Φ r) = true := by
    rw [occursAt, rLhs_cr, decide_eq_true_eq]
    simp only [List.map_append, List.append_assoc]
    rw [show u.length = (u.map (cl Φ)).length by simp, List.drop_left, List.take_left]
  rw [hocc] at h2
  simp at h2

/-- **An available rule is a step**: applying it is the code of a string reached by one step. -/
theorem firstAt_some {w : List (GLetter Φ.n)} {p : ℕ} {x : RuleC}
    (h : firstAt (fac Φ) (w.map (cl Φ)) = some (p, x)) :
    ∃ w', Φ.Step w w' ∧ applyAt (fac Φ) (w.map (cl Φ)) p x = w'.map (cl Φ) := by
  rw [firstAt, List.head?_eq_some_iff] at h
  obtain ⟨l, hl⟩ := h
  have hm : (p, x) ∈ (List.range (w.map (cl Φ)).length).flatMap fun p =>
      (allRules (fac Φ)).filterMap fun r => if occursAt (fac Φ) (w.map (cl Φ)) p r then some (p, r) else none := by
    rw [hl]; exact List.mem_cons_self
  simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq,
    Prod.mk.injEq] at hm
  obtain ⟨p', -, x', hx', ho, rfl, rfl⟩ := hm
  obtain ⟨r, hr, rfl⟩ := (exists_of_mem_allRules Φ) hx'
  rw [occursAt, rLhs_cr, decide_eq_true_eq, map_cl_drop, ← List.map_take, List.length_map] at ho
  have ht := List.map_injective_iff.2 (cl_injective Φ) ho
  refine ⟨w.take p' ++ r.rhs ++ w.drop (p' + (r.lhs Φ).length), ⟨w.take p', w.drop (p' + (r.lhs Φ).length),
    r, hr, ?_, rfl⟩, ?_⟩
  · conv_lhs => rw [← List.take_append_drop p' w, ← List.take_append_drop (r.lhs Φ).length (w.drop p')]
    rw [ht, List.drop_drop, List.append_assoc, Nat.add_comm]
  · rw [applyAt, rLhs_cr, rRhs_cr, List.length_map, map_cl_take, map_cl_drop]
    simp

/-! ### Termination of the program -/

/-- The inversion count of a word is at most the square of its length. -/
theorem inv_le (w : List (GLetter Φ.n)) : Φ.inv w ≤ w.length * w.length := by
  induction w with
  | nil => simp [Factors.inv]
  | cons a w ih =>
    simp only [Factors.inv, List.length_cons]
    have := List.countP_le_length (p := fun b => decide (b.1 < a.1)) (l := w)
    nlinarith

/-- The potential of a string below a length bound `N`. -/
def pot (N : ℕ) (w : List (GLetter Φ.n)) : ℕ := w.length * (N * N + 1) + Φ.inv w

/-- A step of the string system does not lengthen the string. -/
theorem step_length_le {w w' : List (GLetter Φ.n)} (h : Φ.Step w w') : w'.length ≤ w.length := by
  have := Φ.step_measure_lt h
  simp only [Factors.measure, Prod.Lex.toLex_lt_toLex] at this
  omega

/-- A step of the string system strictly decreases the potential. -/
theorem pot_lt {N : ℕ} {w w' : List (GLetter Φ.n)} (hN : w.length ≤ N) (h : Φ.Step w w') :
    (pot Φ) N w' < (pot Φ) N w := by
  have hm := Φ.step_measure_lt h
  simp only [Factors.measure, Prod.Lex.toLex_lt_toLex] at hm
  have hi' := (inv_le Φ) w'
  have hl := (step_length_le Φ) h
  unfold pot
  rcases hm with hm | ⟨he, hm⟩
  · have h1 : w'.length * w'.length ≤ N * N := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (w'.length + 1) * (N * N + 1) ≤ w.length * (N * N + 1) := Nat.mul_le_mul_right _ hm
    nlinarith
  · rw [he]; omega

/-- The program follows the steps and stops at an irreducible string when the potential is below the
number of iterations. -/
theorem iterate_stepR (N : ℕ) : ∀ (k : ℕ) (acc : List (ℕ × RuleC)) (w : List (GLetter Φ.n)),
    w.length ≤ N → (pot Φ) N w < k →
      ∃ (path : List (ℕ × RuleC)) (w' : List (GLetter Φ.n)),
        (stepR (fac Φ))^[k] (acc, w.map (cl Φ)) = (acc ++ path, w'.map (cl Φ)) ∧
          Relation.ReflTransGen Φ.Step w w' ∧ Φ.Irreducible w'
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, acc, w, hN, hk => by
    rw [Function.iterate_succ_apply]
    cases hf : firstAt (fac Φ) (w.map (cl Φ)) with
    | none =>
      have hfix : ∀ j, (stepR (fac Φ))^[j] (acc, w.map (cl Φ)) = (acc, w.map (cl Φ)) := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih => rw [Function.iterate_succ_apply', ih, stepR, hf]
      have : stepR (fac Φ) (acc, w.map (cl Φ)) = (acc, w.map (cl Φ)) := by rw [stepR, hf]
      rw [this, hfix]
      exact ⟨[], w, by simp, .refl, (firstAt_none Φ) hf⟩
    | some pr =>
      obtain ⟨w₁, hs, ha⟩ := (firstAt_some Φ) hf
      have : stepR (fac Φ) (acc, w.map (cl Φ)) = (acc ++ [pr], w₁.map (cl Φ)) := by
        rw [stepR, hf]; simp only; rw [ha]
      rw [this]
      obtain ⟨path, w', he, hr, hi⟩ := iterate_stepR N k (acc ++ [pr]) w₁
        (((step_length_le Φ) hs).trans hN) (by have := (pot_lt Φ) hN hs; omega)
      exact ⟨pr :: path, w', by rw [he]; simp, Relation.ReflTransGen.head hs hr, hi⟩

/-- **The first-rule procedure reaches an irreducible string by legal steps** (Lemma 44.1). -/
theorem reducePath_spec (w : List (GLetter Φ.n)) :
    ∃ w', (reducePath (fac Φ) (w.map (cl Φ))).2 = w'.map (cl Φ) ∧
      Relation.ReflTransGen Φ.Step w w' ∧ Φ.Irreducible w' := by
  have hpot : (pot Φ) w.length w < fuel (w.map (cl Φ)) := by
    have := (inv_le Φ) w
    simp only [pot, fuel, List.length_map]
    nlinarith
  obtain ⟨path, w', he, hr, hi⟩ := (iterate_stepR Φ) w.length _ [] w le_rfl hpot
  exact ⟨w', by rw [reducePath, he], hr, hi⟩

end FactorsC

end SymPlGH.Decision.Compile.Bal.Graded
