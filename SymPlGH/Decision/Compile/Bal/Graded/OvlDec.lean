module

public import SymPlGH.Decision.Compile.Bal.Graded.OvlConf
public import SymPlGH.Decision.Compile.Bal.Graded.BrComb

/-!
# The listed critical overlaps as pairs of steps

Lemma 44.1, completeness direction.
Every listed critical overlap of the factor list of some factors is a string of letters with two legal steps, the
first at the start of the string (`exists_steps_of_mem_overlaps`); with the reductions of the first-rule procedure
after each step (`exists_reducePath_path`) its two complete reductions end at one string (`exists_ovlDec`), and the
forms of its membership are those of these reductions (`OvlDec.Fits`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.Graded

open SymPlGH.Decision.Spaces.Graded FactorsC

/-- **The second left side read at its offset** in the shortest string exhibiting an overlap. -/
theorem take_overlap {α : Type} (a b : List α) {k : ℕ} (hk : k ≤ a.length)
    (h : (a.drop k).take b.length = b.take (a.length - k)) :
    ((a ++ b.drop (a.length - k)).drop k).take b.length = b := by
  rw [List.drop_append_of_le_length hk]
  rcases Nat.lt_or_ge (a.length - k) b.length with hb | hb
  · have h1 : (a.drop k).take b.length = a.drop k := List.take_of_length_le (by simp; omega)
    have h2 : a.drop k = b.take (a.length - k) := h1.symm.trans h
    rw [List.take_append, h1, h2, List.length_take, Nat.min_eq_left (by omega),
      List.take_of_length_le (l := b.drop (a.length - k)) (by simp)]
    exact List.take_append_drop _ _
  · rw [List.take_append_of_le_length (by simp; omega), h, List.take_of_length_le hb]

variable (Φ : Factors)

/-- **Every listed critical overlap is a string with two legal steps**, the first at the start of the string. -/
theorem exists_steps_of_mem_overlaps {o : List LetC × (ℕ × RuleC) × (ℕ × RuleC)}
    (ho : o ∈ overlaps (FactorsC.fac Φ)) :
    ∃ (w : List (GLetter Φ.n)) (s₁ s₂ : StepD Φ w), s₁.p = [] ∧
      o = (w.map (cl Φ), (0, cr Φ s₁.r), (s₂.p.length, cr Φ s₂.r)) := by
  simp only [overlaps, List.mem_flatMap, List.mem_filterMap, List.mem_range, Option.map_eq_some_iff] at ho
  obtain ⟨r₁, hr₁, r₂, hr₂, k, hk, wc, hwc, rfl⟩ := ho
  obtain ⟨x₁, hl₁, rfl⟩ := exists_of_mem_allRules Φ hr₁
  obtain ⟨x₂, hl₂, rfl⟩ := exists_of_mem_allRules Φ hr₂
  unfold overlapAt at hwc
  rw [rLhs_cr, rLhs_cr] at hwc
  rw [rLhs_cr, List.length_map] at hk
  dsimp only at hwc
  split_ifs at hwc with hcond
  simp only [Option.some.injEq] at hwc
  subst hwc
  have hw : (x₁.lhs Φ ++ (x₂.lhs Φ).drop ((x₁.lhs Φ).length - k)).map (cl Φ) =
      (x₁.lhs Φ).map (cl Φ) ++ ((x₂.lhs Φ).map (cl Φ)).drop (((x₁.lhs Φ).map (cl Φ)).length - k) := by
    rw [List.map_append, List.map_drop, List.length_map]
  have o1 : occursAt (FactorsC.fac Φ) ((x₁.lhs Φ ++ (x₂.lhs Φ).drop ((x₁.lhs Φ).length - k)).map (cl Φ)) 0
      (cr Φ x₁) = true := by
    rw [occursAt, rLhs_cr, decide_eq_true_eq, hw, List.drop_zero]
    exact List.take_left' rfl
  have o2 : occursAt (FactorsC.fac Φ) ((x₁.lhs Φ ++ (x₂.lhs Φ).drop ((x₁.lhs Φ).length - k)).map (cl Φ)) k
      (cr Φ x₂) = true := by
    rw [occursAt, rLhs_cr, decide_eq_true_eq, hw]
    exact take_overlap _ _ (by simp; omega) hcond.1
  obtain ⟨s₁, hp₁, hc₁, -⟩ := exists_step Φ (cr_mem_allRules Φ hl₁) o1
  obtain ⟨s₂, hp₂, hc₂, -⟩ := exists_step Φ (cr_mem_allRules Φ hl₂) o2
  refine ⟨_, s₁, s₂, List.length_eq_zero_iff.1 hp₁, ?_⟩
  rw [hc₁, hc₂, hp₂, hw]

/-- **The reduction of the first-rule procedure** from a string, as a reduction with its codes and final string. -/
theorem exists_reducePath_path (w : List (GLetter Φ.n)) :
    ∃ P : SPath Φ w, codesOf P = (reducePath (FactorsC.fac Φ) (w.map (cl Φ))).1 ∧
      (reducePath (FactorsC.fac Φ) (w.map (cl Φ))).2 = P.last.map (cl Φ) := by
  obtain ⟨hok, hend⟩ := stepsOK_reducePath (FactorsC.fac Φ) (w.map (cl Φ))
  generalize (reducePath (FactorsC.fac Φ) (w.map (cl Φ))).1 = L at hok hend ⊢
  obtain ⟨P, hP⟩ := exists_path Φ _ hok
  refine ⟨P, hP, ?_⟩
  rw [hend, ← hP, annot_codesOf (FactorsC.fac Φ) rfl P]

/-- **A listed critical overlap as data**: a string, two steps on it, and complete reductions after them ending at
one string. -/
structure OvlDec where
  w : List (GLetter Φ.n)
  s₁ : StepD Φ w
  s₂ : StepD Φ w
  H : SPath Φ s₁.out
  J : SPath Φ s₂.out
  hJ : J.last = H.last

variable {Φ}

/-- **The forms of the membership of a listed overlap are those of the data**: its string, the codes of the two
complete reductions, and the final string. -/
def OvlDec.Fits (o : List LetC × (ℕ × RuleC) × (ℕ × RuleC)) (dd : OvlDec Φ) : Prop :=
  o.1 = dd.w.map (cl Φ) ∧ (overlapPaths (FactorsC.fac Φ) o).1.1 = codesOf (SPath.step dd.s₁ dd.H) ∧
    (overlapPaths (FactorsC.fac Φ) o).2.1 = codesOf (SPath.step dd.s₂ dd.J) ∧
    (overlapPaths (FactorsC.fac Φ) o).1.2 = dd.H.last.map (cl Φ)

variable (Φ)

/-- **Every listed critical overlap has data** whose reductions are the two complete reductions of the first-rule
procedure from its two first choices. -/
theorem exists_ovlDec {o : List LetC × (ℕ × RuleC) × (ℕ × RuleC)} (ho : o ∈ overlaps (FactorsC.fac Φ)) :
    ∃ dd : OvlDec Φ, dd.Fits o := by
  have heq := ovlEq_of_mem_overlaps Φ o ho
  obtain ⟨w, s₁, s₂, hp, rfl⟩ := exists_steps_of_mem_overlaps Φ ho
  have hp0 : s₁.p.length = 0 := by simp [hp]
  obtain ⟨H, hHc, hHe⟩ := exists_reducePath_path Φ s₁.out
  obtain ⟨J, hJc, hJe⟩ := exists_reducePath_path Φ s₂.out
  have a1 : applyAt (FactorsC.fac Φ) (w.map (cl Φ)) 0 (cr Φ s₁.r) = s₁.out.map (cl Φ) := by
    rw [← hp0]; exact StepD.applyAt_eq (FactorsC.fac Φ) rfl s₁
  have a2 : applyAt (FactorsC.fac Φ) (w.map (cl Φ)) s₂.p.length (cr Φ s₂.r) = s₂.out.map (cl Φ) :=
    StepD.applyAt_eq (FactorsC.fac Φ) rfl s₂
  have eL : (overlapPaths (FactorsC.fac Φ) (w.map (cl Φ), (0, cr Φ s₁.r), (s₂.p.length, cr Φ s₂.r))).1 =
      (codesOf (SPath.step s₁ H), H.last.map (cl Φ)) := by
    simp only [overlapPaths, a1, hHc, hHe, codesOf, hp0]
  have eM : (overlapPaths (FactorsC.fac Φ) (w.map (cl Φ), (0, cr Φ s₁.r), (s₂.p.length, cr Φ s₂.r))).2 =
      (codesOf (SPath.step s₂ J), J.last.map (cl Φ)) := by
    simp only [overlapPaths, a2, hJc, hJe, codesOf]
  have hlast : J.last = H.last := by
    unfold ovlEq at heq
    rw [decide_eq_true_eq, eL, eM] at heq
    exact List.map_injective_iff.2 (cl_injective Φ) heq.symm
  exact ⟨⟨w, s₁, s₂, H, J, hlast⟩, rfl, by rw [eL], by rw [eM], by rw [eL]⟩

end SymPlGH.Decision.Compile.Bal.Graded
