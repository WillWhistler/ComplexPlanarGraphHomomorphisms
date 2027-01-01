module

public import SymPlGH.Hardness.Sorted.ThreadParts

/-!
# One step of a thread: the degrees on the plane map

The degrees of the vertices of the plane map of a step (`ThreadMap.stage`),
whose vertices are the cycles of the rotation. A dart counts in the degree of
its vertex if it is solid (not a dotted inserted equality, `isK`): once if
its edge is an edge, `h - 1` times if it is a conjugate edge (`sg`). After the
step, solid darts and kinds are `ThreadParts.newK` and `ThreadParts.newSg`.

Under the hypotheses `StageHyp` of `stage_plane`, for a step at the corner of
the solid darts `f`, `t` of the column vertex `c` (`stage_degrees`):

* the new column vertex `c*` (the vertex of `t`) has degree `2h`;
* the column vertex `c` (the vertex of the new dart `B'`) has the degree that
  `c` had before;
* the new row `r'` (the vertex of `a'`) has degree `h`;
* the row `r` has degree `h` at the first step (a new row, the vertex of
  `b`), and later its degree grows by `h` (the vertex of `b₋`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.ThreadStep

open Finset SymPlGH.Source SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.ThreadMap
  SymPlGH.Hardness.Sorted.ThreadParts

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The count of a dart in the degree of its vertex: `0` for a dotted dart,
`1` for an edge, `h - 1` for a conjugate edge. -/
def dartDeg {D : Type} (h : ℕ) (isK sg : D → Bool) (y : D) : ℕ :=
  if isK y then (if sg y then 1 else h - 1) else 0

open Classical in
/-- **The degree of the vertex of the dart `z`** in a map: the counts of the
darts of the rotation cycle of `z`. -/
def vertexDeg {D : Type} [Fintype D] (h : ℕ) (T : PermutationSystem D) (isK sg : D → Bool)
    (z : D) : ℕ :=
  ∑ y ∈ univ.filter (fun y => T.left.SameCycle z y), dartDeg h isK sg y

/-- The degree of a vertex through a labelling of the vertices. -/
theorem vertexDeg_eq_of_label {D : Type} [Fintype D] (h : ℕ) (T : PermutationSystem D)
    (isK sg : D → Bool) (lbl : D → ℕ) (hl : ∀ a b, T.left.SameCycle a b ↔ lbl a = lbl b) (z : D) :
    vertexDeg h T isK sg z = ∑ y, if lbl z = lbl y then dartDeg h isK sg y else 0 := by
  classical
  unfold vertexDeg
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hzy : lbl z = lbl y
  · rw [ite_eq_left ((hl z y).mpr hzy), ite_eq_left hzy]
  · rw [ite_eq_right (fun c => hzy ((hl z y).mp c)), ite_eq_right hzy]

theorem dartDeg_add_not (h : ℕ) (hh : 1 ≤ h) (b : Bool) :
    (if b then 1 else h - 1) + (if (!b) then 1 else h - 1) = h := by
  cases b <;> simp <;> omega

/-- The sum over the old darts and the twelve new darts of a step. -/
theorem sum_stage_darts (g : α ⊕ (Fin 6 × Bool) → ℕ) :
    ∑ y, g y = ∑ y : α, g (.inl y) +
      (g (nd 0 false) + g (nd 0 true) + (g (nd 1 false) + g (nd 1 true)) +
        (g (nd 2 false) + g (nd 2 true)) + (g (nd 3 false) + g (nd 3 true)) +
        (g (nd 4 false) + g (nd 4 true)) + (g (nd 5 false) + g (nd 5 true))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_six]
  simp only [Fintype.sum_bool]
  ring

variable {S : PermutationSystem α} {d : α} {bm : Option α} {vc : α → ℕ} {nx : ℕ}

/-- **The degrees on the map at one step** (one step, part (i), the sentence
on degrees, on the plane map of `stage_plane`). With a labelling `vc` of the
vertices of the map before the step by numbers below `nx`, and the solid
darts `f`, `t` of the step: the new column vertex `c*` has degree `2h`, the
column vertex `c` keeps its degree, the new row `r'` has degree `h`, and the
row `r` has degree `h` if it is new and otherwise gains `h`. -/
theorem stage_degrees (hS : StageHyp S d bm) (hvc : ∀ a b, S.left.SameCycle a b ↔ vc a = vc b)
    (hnx : ∀ z, vc z < nx) {isK sg : α → Bool} (hKf : isK (fOf S d) = true)
    (hKt : isK (tOf S d) = true) (h : ℕ) (hh : 1 ≤ h) :
    vertexDeg h (stage S d bm) (newK isK) (newSg S d sg) (.inl (tOf S d)) = 2 * h ∧
    vertexDeg h (stage S d bm) (newK isK) (newSg S d sg) (nd 5 false) =
      vertexDeg h S isK sg (tOf S d) ∧
    vertexDeg h (stage S d bm) (newK isK) (newSg S d sg) (nd 4 true) = h ∧
    (bm = none → vertexDeg h (stage S d bm) (newK isK) (newSg S d sg) (nd 1 true) = h) ∧
    (∀ b0, bm = some b0 → vertexDeg h (stage S d bm) (newK isK) (newSg S d sg) (.inl b0) =
      vertexDeg h S isK sg b0 + h) := by
  classical
  have hl := stage_sameCycle_iff hS hvc hnx
  have hft : fOf S d ≠ tOf S d := hS.ft
  have vcf : vc (fOf S d) = vc (tOf S d) := vc_f hS hvc
  have vcd : vc d ≠ vc (tOf S d) := vc_d hS hvc
  have vcb : ∀ b0, bm = some b0 → vc b0 ≠ vc (tOf S d) := fun b0 hb => vc_b hS hvc hb
  -- the counts of the new darts
  have dK : ∀ (i : Fin 6) (s : Bool), dartDeg h (newK isK) (newSg S d sg) (nd i s) =
      if i = 0 ∨ i = 3 then 0 else
        (if (if i = 1 then sg (tOf S d) else if i = 2 then !sg (tOf S d)
          else if i = 4 then !sg (fOf S d) else if i = 5 then sg (fOf S d) else true)
          then 1 else h - 1) := by
    intro i s
    unfold dartDeg newK newSg
    fin_cases i <;> simp
  have dKl : ∀ y : α, dartDeg h (newK isK) (newSg S d sg) (.inl y) = dartDeg h isK sg y := by
    intro y; simp [dartDeg, newK, newSg]
  -- the labels of the new darts
  have nV : ∀ (i : Fin 6) (s : Bool), newVc S d bm vc nx (nd i s) =
      newVc S d bm vc nx (.inr (i, s)) := fun _ _ => rfl
  have nVl : ∀ y : α, newVc S d bm vc nx (.inl y) =
      if y = fOf S d ∨ y = tOf S d then nx else vc y := fun _ => rfl
  have lt := hnx (tOf S d)
  have ltd := hnx d
  have nT : ∀ m, nx ≤ m → vc (tOf S d) ≠ m ∧ m ≠ vc (tOf S d) := fun m hm => ⟨by omega, by omega⟩
  have nD : ∀ m, nx ≤ m → vc d ≠ m ∧ m ≠ vc d := fun m hm => ⟨by omega, by omega⟩
  have nT0 := nT nx le_rfl
  have nT1 := nT (nx + 1) (by omega)
  have nT2 := nT (nx + 2) (by omega)
  have nD0 := nD nx le_rfl
  have nD1 := nD (nx + 1) (by omega)
  have nD2 := nD (nx + 2) (by omega)
  have n12 : nx + 1 ≠ nx + 2 ∧ nx + 2 ≠ nx + 1 ∧ nx ≠ nx + 1 ∧ nx + 1 ≠ nx ∧ nx ≠ nx + 2 ∧
    nx + 2 ≠ nx := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `c*`
    rw [vertexDeg_eq_of_label h _ _ _ _ hl, sum_stage_darts]
    have hinl : ∑ y : α, (if newVc S d bm vc nx (.inl (tOf S d)) = newVc S d bm vc nx (.inl y)
        then dartDeg h (newK isK) (newSg S d sg) (.inl y) else 0) =
        dartDeg h isK sg (fOf S d) + dartDeg h isK sg (tOf S d) := by
      have : ∀ y : α, (if newVc S d bm vc nx (.inl (tOf S d)) = newVc S d bm vc nx (.inl y)
          then dartDeg h (newK isK) (newSg S d sg) (.inl y) else 0) =
          (if y = fOf S d then dartDeg h isK sg y else 0) +
            (if y = tOf S d then dartDeg h isK sg y else 0) := by
        intro y
        rw [nVl, nVl, dKl]
        by_cases hyf : y = fOf S d
        · subst hyf; simp [hft]
        by_cases hyt : y = tOf S d
        · subst hyt; simp [hyf]
        have := hnx y
        simp only [hyf, hyt, or_self, or_true, ite_true, ite_false]
        rw [ite_eq_right (by omega)]
      rw [Finset.sum_congr rfl fun y _ => this y, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.sum_ite_eq']
      simp
    rw [hinl]
    simp only [dK]
    simp only [dartDeg, hKf, hKt, ite_true]
    rcases bm with _ | b0
    · simp [newVc, nT0, nT1, nT2, nD0, nD1, nD2, n12]; cases sg (tOf S d) <;> cases sg (fOf S d) <;> simp <;> omega
    · have := hnx b0
      have nB0 : vc b0 ≠ nx ∧ nx ≠ vc b0 := ⟨by omega, by omega⟩
      simp [newVc, nT0, nT1, nT2, nD0, nD1, nD2, n12, nB0]; cases sg (tOf S d) <;> cases sg (fOf S d) <;> simp <;> omega
  · -- `c`
    rw [vertexDeg_eq_of_label h _ _ _ _ hl, vertexDeg_eq_of_label h _ _ _ _ hvc, sum_stage_darts]
    have hold : ∑ y : α, (if vc (tOf S d) = vc y then dartDeg h isK sg y else 0) =
        ∑ y : α, (if vc (tOf S d) = vc y ∧ ¬ (y = fOf S d ∨ y = tOf S d) then
          dartDeg h isK sg y else 0) +
        (dartDeg h isK sg (fOf S d) + dartDeg h isK sg (tOf S d)) := by
      have : ∀ y : α, (if vc (tOf S d) = vc y then dartDeg h isK sg y else 0) =
          (if vc (tOf S d) = vc y ∧ ¬ (y = fOf S d ∨ y = tOf S d) then dartDeg h isK sg y else 0) +
          ((if y = fOf S d then dartDeg h isK sg y else 0) +
            (if y = tOf S d then dartDeg h isK sg y else 0)) := by
        intro y
        by_cases hyf : y = fOf S d
        · subst hyf; simp [hft, vcf]
        by_cases hyt : y = tOf S d
        · subst hyt; simp [hyf]
        simp [hyf, hyt]
      rw [Finset.sum_congr rfl fun y _ => this y, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp
    have hnew : ∑ y : α, (if newVc S d bm vc nx (nd 5 false) = newVc S d bm vc nx (.inl y)
        then dartDeg h (newK isK) (newSg S d sg) (.inl y) else 0) =
        ∑ y : α, (if vc (tOf S d) = vc y ∧ ¬ (y = fOf S d ∨ y = tOf S d) then
          dartDeg h isK sg y else 0) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [nVl, dKl]
      have h5 : newVc S d bm vc nx (nd 5 false) = vc (tOf S d) := by simp [newVc]
      rw [h5]
      by_cases hy : y = fOf S d ∨ y = tOf S d
      · rw [ite_eq_left hy, ite_eq_right (by omega), ite_eq_right (by tauto)]
      · rw [ite_eq_right hy]
        simp only [hy, not_false_eq_true, and_true]
    rw [hnew, hold]
    simp only [dK]
    simp only [dartDeg, hKf, hKt, ite_true]
    rcases bm with _ | b0
    · simp [newVc, nT0, nT1, nT2, nD0, nD1, nD2, n12]; cases sg (tOf S d) <;> cases sg (fOf S d) <;> simp <;> omega
    · have hbt := vcb b0 rfl
      have := hnx b0
      have nB0 : vc b0 ≠ nx ∧ nx ≠ vc b0 := ⟨by omega, by omega⟩
      have nB1 : vc b0 ≠ nx + 1 ∧ nx + 1 ≠ vc b0 := ⟨by omega, by omega⟩
      have nB2 : vc b0 ≠ nx + 2 ∧ nx + 2 ≠ vc b0 := ⟨by omega, by omega⟩
      simp [newVc, vcd, Ne.symm vcd, nT0, nT1, nT2, nD0, nD1, nD2, n12, nB0, nB1, nB2, hbt, Ne.symm hbt]; cases sg (tOf S d) <;> cases sg (fOf S d) <;> simp <;> omega
  · -- `r'`
    rw [vertexDeg_eq_of_label h _ _ _ _ hl, sum_stage_darts]
    have hinl : ∑ y : α, (if newVc S d bm vc nx (nd 4 true) = newVc S d bm vc nx (.inl y)
        then dartDeg h (newK isK) (newSg S d sg) (.inl y) else 0) = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [nVl]
      have := hnx y
      have h4 : newVc S d bm vc nx (nd 4 true) = nx + 2 := by simp [newVc]
      rw [h4, ite_eq_right]
      split_ifs <;> omega
    rw [hinl]
    simp only [dK]
    rcases bm with _ | b0
    · simp [newVc, nT0, nT1, nT2, nD0, nD1, nD2, n12]; cases sg (tOf S d) <;> cases sg (fOf S d) <;> simp <;> omega
    · have := hnx b0
      have := hnx d
      have nB0 : vc b0 ≠ nx ∧ nx ≠ vc b0 := ⟨by omega, by omega⟩
      have nB1 : vc b0 ≠ nx + 1 ∧ nx + 1 ≠ vc b0 := ⟨by omega, by omega⟩
      have nB2 : vc b0 ≠ nx + 2 ∧ nx + 2 ≠ vc b0 := ⟨by omega, by omega⟩
      simp [newVc, nT0, nT1, nT2, nD0, nD1, nD2, n12, nB0, nB1, nB2]; cases sg (tOf S d) <;> cases sg (fOf S d) <;> simp <;> omega
  · -- `r` at the first step
    rintro rfl
    rw [vertexDeg_eq_of_label h _ _ _ _ hl, sum_stage_darts]
    have hinl : ∑ y : α, (if newVc S d none vc nx (nd 1 true) = newVc S d none vc nx (.inl y)
        then dartDeg h (newK isK) (newSg S d sg) (.inl y) else 0) = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [nVl]
      have := hnx y
      have h1 : newVc S d none vc nx (nd 1 true) = nx + 1 := by simp [newVc]
      rw [h1, ite_eq_right]
      split_ifs <;> omega
    rw [hinl]
    simp only [dK]
    have := hnx d
    simp [newVc, nT0, nT1, nT2, nD0, nD1, nD2, n12]; cases sg (tOf S d) <;> cases sg (fOf S d) <;> simp <;> omega
  · -- `r` later
    rintro b0 rfl
    rw [vertexDeg_eq_of_label h _ _ _ _ hl, vertexDeg_eq_of_label h _ _ _ _ hvc, sum_stage_darts]
    have hb := vcb b0 rfl
    have hbn := hnx b0
    have hb0 : ¬ (b0 = fOf S d ∨ b0 = tOf S d) := by
      rintro (e | e) <;> subst e
      · exact hb vcf
      · exact hb rfl
    have hinl : ∑ y : α, (if newVc S d (some b0) vc nx (.inl b0) =
        newVc S d (some b0) vc nx (.inl y)
        then dartDeg h (newK isK) (newSg S d sg) (.inl y) else 0) =
        ∑ y : α, (if vc b0 = vc y then dartDeg h isK sg y else 0) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [nVl, nVl, dKl]
      rw [ite_eq_right hb0]
      by_cases hy : y = fOf S d ∨ y = tOf S d
      · rw [ite_eq_left hy, ite_eq_right (by omega)]
        have : vc y = vc (tOf S d) := by rcases hy with e | e <;> subst e; exacts [vcf, rfl]
        rw [ite_eq_right (by rw [this]; exact hb)]
      · rw [ite_eq_right hy]
    rw [hinl]
    simp only [dK]
    have nB0 : vc b0 ≠ nx ∧ nx ≠ vc b0 := ⟨by omega, by omega⟩
    have nB1 : vc b0 ≠ nx + 1 ∧ nx + 1 ≠ vc b0 := ⟨by omega, by omega⟩
    have nB2 : vc b0 ≠ nx + 2 ∧ nx + 2 ≠ vc b0 := ⟨by omega, by omega⟩
    simp [newVc, hb, Ne.symm hb, hb0, nT0, nT1, nT2, nD0, nD1, nD2, n12, nB0, nB1, nB2]; cases sg (tOf S d) <;> cases sg (fOf S d) <;> simp <;> omega

end SymPlGH.Paper.ThreadStep
