module

public import SymPlGH.Decision.Compile.Bal.Graded.BrRed

/-!
# The first-rule procedure and the critical overlaps as reductions

See Lemma 44.1. The steps recorded by the first-rule procedure are legal steps
(`stepsOK_reducePath`), so they are the code list of a reduction (`exists_path`); two distinct steps of a string
whose occurrences intersect, cover the string and the first of which starts at the beginning are a listed
critical overlap (`mem_overlaps`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.Graded

open SymPlGH.Decision.Spaces.Graded FactorsC

/-- A list of steps is legal from a string: each rule is a legal rule occurring at its position. -/
def StepsOK (fac : List ℕ) : List (ℕ × RuleC) → List LetC → Prop
  | [], _ => True
  | (k, r) :: rest, w => r ∈ allRules fac ∧ occursAt fac w k r = true ∧ StepsOK fac rest (applyAt fac w k r)

/-- The first rule found at a position is a listed rule that occurs at that position. -/
theorem firstAt_mem {fac : List ℕ} {w : List LetC} {k : ℕ} {r : RuleC} (h : firstAt fac w = some (k, r)) :
    r ∈ allRules fac ∧ occursAt fac w k r = true := by
  rw [firstAt, List.head?_eq_some_iff] at h
  obtain ⟨l, hl⟩ := h
  have hm : (k, r) ∈ (List.range w.length).flatMap fun p =>
      (allRules fac).filterMap fun r => if occursAt fac w p r then some (p, r) else none := by
    rw [hl]; exact List.mem_cons_self
  simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq,
    Prod.mk.injEq] at hm
  obtain ⟨p', -, x', hx', ho, rfl, rfl⟩ := hm
  exact ⟨hx', ho⟩

/-- Iterating the rule step records a valid path of steps whose annotation gives the current word. -/
theorem iterate_stepR_ok (fac : List ℕ) : ∀ (n : ℕ) (acc : List (ℕ × RuleC)) (w : List LetC),
    ∃ path, (stepR fac)^[n] (acc, w) = (acc ++ path, (annot fac path w).1) ∧ StepsOK fac path w
  | 0, acc, w => ⟨[], by simp [annot], trivial⟩
  | n + 1, acc, w => by
    rw [Function.iterate_succ_apply]
    cases hf : firstAt fac w with
    | none =>
      have hfix : ∀ j, (stepR fac)^[j] (acc, w) = (acc, w) := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih => rw [Function.iterate_succ_apply', ih, stepR, hf]
      have : stepR fac (acc, w) = (acc, w) := by rw [stepR, hf]
      rw [this, hfix]
      exact ⟨[], by simp [annot], trivial⟩
    | some pr =>
      obtain ⟨k, r⟩ := pr
      have : stepR fac (acc, w) = (acc ++ [(k, r)], applyAt fac w k r) := by rw [stepR, hf]
      rw [this]
      obtain ⟨path, he, hok⟩ := iterate_stepR_ok fac n (acc ++ [(k, r)]) (applyAt fac w k r)
      refine ⟨(k, r) :: path, by rw [he, annot_cons]; simp, ?_, ?_, hok⟩
      · exact (firstAt_mem hf).1
      · exact (firstAt_mem hf).2

/-- **The steps of the first-rule procedure are legal**, and it ends at the string they reach. -/
theorem stepsOK_reducePath (fac : List ℕ) (w : List LetC) :
    StepsOK fac (reducePath fac w).1 w ∧ (reducePath fac w).2 = (annot fac (reducePath fac w).1 w).1 := by
  obtain ⟨path, he, hok⟩ := iterate_stepR_ok fac (fuel w) [] w
  unfold reducePath
  rw [he]
  exact ⟨hok, rfl⟩

variable (Φ : Factors)

/-- Coding the rules of the string system is injective. -/
theorem cr_injective : Function.Injective (cr Φ) := by
  intro r r' h
  cases r <;> cases r' <;> simp only [cr, Prod.mk.injEq, cl] at h <;> try omega
  · rename_i a b a' b'
    obtain ⟨-, ⟨h1, h2⟩, h3, h4⟩ := h
    congr 1
    · exact Prod.ext (Fin.ext h1) h2
    · exact Prod.ext (Fin.ext h3) h4
  · rename_i i b i' b'
    obtain ⟨-, ⟨h1, h2⟩, -⟩ := h
    rw [Fin.ext h1, h2]
  · rename_i i i'
    obtain ⟨-, ⟨h1, -⟩, -⟩ := h
    rw [Fin.ext h1]

/-- A legal step at a position given by codes. -/
theorem exists_step {w : List (GLetter Φ.n)} {k : ℕ} {rc : RuleC} (hr : rc ∈ allRules (FactorsC.fac Φ))
    (ho : occursAt (FactorsC.fac Φ) (w.map (cl Φ)) k rc = true) :
    ∃ sd : StepD Φ w, sd.p.length = k ∧ cr Φ sd.r = rc ∧
      applyAt (FactorsC.fac Φ) (w.map (cl Φ)) k rc = sd.out.map (cl Φ) := by
  obtain ⟨r, hl, rfl⟩ := exists_of_mem_allRules Φ hr
  rw [occursAt, rLhs_cr, decide_eq_true_eq, map_cl_drop, ← List.map_take, List.length_map] at ho
  have ht := List.map_injective_iff.2 (cl_injective Φ) ho
  have hne := lhs_ne_nil Φ hl
  have hk : k ≤ w.length := by
    by_contra hk
    rw [List.drop_eq_nil_of_le (by omega), List.take_nil] at ht
    exact hne ht.symm
  refine ⟨⟨w.take k, w.drop (k + (r.lhs Φ).length), r, hl, ?_⟩, by simp [hk], rfl, ?_⟩
  · conv_lhs => rw [← List.take_append_drop k w, ← List.take_append_drop (r.lhs Φ).length (w.drop k)]
    rw [ht, List.drop_drop, Nat.add_comm]
  · rw [applyAt, rLhs_cr, rRhs_cr, List.length_map, map_cl_take, map_cl_drop]
    simp [StepD.out]

/-- **Legal steps are the code list of a reduction.** -/
theorem exists_path : ∀ (steps : List (ℕ × RuleC)) {w : List (GLetter Φ.n)},
    StepsOK (FactorsC.fac Φ) steps (w.map (cl Φ)) → ∃ P : SPath Φ w, codesOf P = steps
  | [], w, _ => ⟨.done w, rfl⟩
  | (k, rc) :: rest, w, ⟨hr, ho, hrest⟩ => by
    obtain ⟨sd, hp, hc, ha⟩ := exists_step Φ hr ho
    rw [ha] at hrest
    obtain ⟨P, hP⟩ := exists_path rest hrest
    exact ⟨.step sd P, by simp [codesOf, hp, hc, hP]⟩

/-- Two decompositions of one list with overlapping factors agree on the overlap, and the list is
    the first factor followed by the rest of the second. -/
theorem ov_lists {α : Type} (W L1 Q1 P2 L2 Q2 : List α) (h1 : W = L1 ++ Q1) (h2 : W = P2 ++ (L2 ++ Q2))
    (hk : P2.length < L1.length) (hc : Q1 = [] ∨ Q2 = []) :
    (L1.drop P2.length).take L2.length = L2.take (L1.length - P2.length) ∧
      W = L1 ++ L2.drop (L1.length - P2.length) := by
  have hL1 : L1 = W.take L1.length := by rw [h1, List.take_left]
  have hD : W.drop P2.length = L2 ++ Q2 := by rw [h2, List.drop_left]
  have hA : L1.drop P2.length = (L2 ++ Q2).take (L1.length - P2.length) := by
    conv_lhs => rw [hL1]
    rw [List.drop_take, hD]
  refine ⟨?_, ?_⟩
  · rw [hA, List.take_take]
    rcases le_total (L1.length - P2.length) L2.length with hle | hle
    · rw [Nat.min_eq_right hle, List.take_append_of_le_length hle]
    · rw [Nat.min_eq_left hle, List.take_append_of_le_length le_rfl, List.take_length,
        List.take_of_length_le hle]
  · rcases hc with hq | hq
    · subst hq
      rw [List.append_nil] at h1
      have hlen : L1.length = P2.length + (L2.length + Q2.length) := by rw [← h1, h2]; simp
      rw [List.drop_eq_nil_of_le (by omega), List.append_nil, h1]
    · subst hq
      rw [List.append_nil] at h2
      have e : W.drop L1.length = L2.drop (L1.length - P2.length) := by
        rw [h2, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
      rw [← e]
      conv_lhs => rw [← List.take_append_drop L1.length W]
      rw [← hL1]

/-- **A covering overlap of two distinct steps, the first at the beginning, is a listed critical
overlap** (Lemma 44.1). -/
theorem mem_overlaps {w : List (GLetter Φ.n)} (s₁ s₂ : StepD Φ w) (hp : s₁.p = []) (hne : s₁ ≠ s₂)
    (hov : s₁.Overlap s₂) (hcov : s₁.Covers s₂) :
    (w.map (cl Φ), (0, cr Φ s₁.r), (s₂.p.length, cr Φ s₂.r)) ∈ overlaps (FactorsC.fac Φ) := by
  obtain ⟨p1, q1, r1, h1, hw1⟩ := s₁
  obtain ⟨p2, q2, r2, h2, hw2⟩ := s₂
  simp only at hp
  subst hp
  simp only [StepD.Overlap, StepD.Covers, List.length_nil, Nat.zero_add] at hov hcov
  have hk : p2.length < (r1.lhs Φ).length := hov.2
  have hc : q1 = [] ∨ q2 = [] := by
    rcases Nat.le_total q1.length q2.length with h | h
    · left; rw [Nat.min_eq_left h] at hcov; exact List.length_eq_zero_iff.1 hcov.2
    · right; rw [Nat.min_eq_right h] at hcov; exact List.length_eq_zero_iff.1 hcov.2
  have hw1' : w.map (cl Φ) = (r1.lhs Φ).map (cl Φ) ++ q1.map (cl Φ) := by rw [hw1]; simp
  have hw2' : w.map (cl Φ) = p2.map (cl Φ) ++ ((r2.lhs Φ).map (cl Φ) ++ q2.map (cl Φ)) := by rw [hw2]; simp
  obtain ⟨hA, hB⟩ := ov_lists _ _ _ _ _ _ hw1' hw2' (by simpa using hk)
    (by rcases hc with h | h <;> simp [h])
  simp only [List.length_map] at hA hB
  unfold overlaps
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range, Option.map_eq_some_iff]
  refine ⟨cr Φ r1, cr_mem_allRules Φ h1, cr Φ r2, cr_mem_allRules Φ h2, p2.length, ?_, w.map (cl Φ), ?_, rfl⟩
  · rw [rLhs_cr, List.length_map]; exact hk
  · have hnot : ¬ (cr Φ r1 = cr Φ r2 ∧ p2.length = 0) := by
      rintro ⟨hr, hk0⟩
      have hr' := cr_injective Φ hr
      subst hr'
      have hp2 : p2 = [] := List.length_eq_zero_iff.1 hk0
      subst hp2
      apply hne
      have : q1 = q2 := by
        rw [hw1] at hw2
        simpa using hw2
      subst this
      rfl
    unfold overlapAt
    simp only [rLhs_cr, List.length_map]
    rw [ite_of ⟨hA, hnot⟩, ← hB]

end SymPlGH.Decision.Compile.Bal.Graded
