module

public import SymPlGH.Decision.Compile.Bal.Action

/-!
# The action checks are their formulas

Section 43. At the values `A` of the symbolic matrices the formulas of the action
checks hold exactly when the action checks hold (`Shape.actF_iff`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile.Bal

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Compile
open scoped Matrix

namespace Shape

variable {s : Shape} {A : ℕ → FM} {Ms : ℕ → SM} {y : ℕ → ℝ}

/-- Letter `0` of a shape has the dimension of the reference. -/
theorem cdim_zero (s : Shape) : s.cdim 0 = s.kdim := by simp [cdim]

/-- Letter `g + 1` of a shape has the dimension of the `g`-th listed letter. -/
theorem cdim_succ (s : Shape) (g : ℕ) : s.cdim (g + 1) = s.dim g := by simp [cdim]

/-- The equation formula of two symbolic matrices holds exactly when their read matrices are equal. -/
theorem holds_eqF_fmat (r : ℕ) (S T : SM) :
    (eqF r r S T).Holds y ↔ fmat r (SM.eval y S) = fmat r (SM.eval y T) := by
  rw [holds_eqF, fbox_eq_iff]

/-- The equality formula of two scalars holds exactly when the scalars have equal values. -/
theorem holds_eqF_sc (a b : CP) : (eqF 1 1 (sc a) (sc b)).Holds y ↔ a.eval y = b.eval y := by
  rw [holds_eqF_fmat]
  constructor
  · intro h
    have := congrFun (congrFun h 0) 0
    simpa [fmat, sc, eval_tab, fbox] using this
  · intro h
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hi hj
    simpa [fmat, sc, eval_tab, fbox] using h

/-- The symbolic left action of a letter evaluates to the stored left action matrix. -/
theorem fmat_sL1 (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) (c i n : ℕ) (hn : s.cdim c = n) :
    fmat n (SM.eval y (s.sL1 Ms c i)) = fmat n (s.mat A (s.actLIdx c i)) := by
  subst hn; rw [sL1, eval_boxS, hM, fmat_fbox]

/-- The symbolic right action of a letter evaluates to the stored right action matrix. -/
theorem fmat_sR1 (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) (c i n : ℕ) (hn : s.cdim c = n) :
    fmat n (SM.eval y (s.sR1 Ms c i)) = fmat n (s.mat A (s.actRIdx c i)) := by
  subst hn; rw [sR1, eval_boxS, hM, fmat_fbox]

/-- The symbolic left action on the reference evaluates to the left regular action. -/
theorem regL_eval (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) (i : Fin s.kdim) :
    fmat s.kdim (SM.eval y (s.sL1 Ms 0 i)) = s.regL A i := fmat_sL1 hM 0 i _ (cdim_zero s)

/-- The symbolic right action on the reference evaluates to the right regular action. -/
theorem regR_eval (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) (i : Fin s.kdim) :
    fmat s.kdim (SM.eval y (s.sR1 Ms 0 i)) = s.regR A i := fmat_sR1 hM 0 i _ (cdim_zero s)

/-- The symbolic left action on letter `g` evaluates to the left action of that letter. -/
theorem letL_eval (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) (g : ℕ) (i : Fin s.kdim) :
    fmat (s.dim g) (SM.eval y (s.sL1 Ms (g + 1) i)) = s.letL A g i := fmat_sL1 hM (g + 1) i _ (cdim_succ s g)

/-- The symbolic right action on letter `g` evaluates to the right action of that letter. -/
theorem letR_eval (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) (g : ℕ) (i : Fin s.kdim) :
    fmat (s.dim g) (SM.eval y (s.sR1 Ms (g + 1) i)) = s.letR A g i := fmat_sR1 hM (g + 1) i _ (cdim_succ s g)

/-- The program `s.scst` evaluates to `s.cst A l i j`. -/
theorem eval_scst (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) (l i j : Fin s.kdim) :
    (s.scst Ms l i j).eval y = s.cst A l i j := by
  rw [scst, eval_strS, eval_mulS, eval_mulS, fmat_fmul, fmat_fmul, regL_eval hM, regL_eval hM, regL_eval hM]
  rfl

/-- The trace term of the symbolic left regular action evaluates to the trace of the left regular
    action. -/
theorem eval_strL (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) (i : Fin s.kdim) :
    (strS s.kdim (s.sL1 Ms 0 i)).eval y = Matrix.trace (s.regL A i) := by
  rw [eval_strS, regL_eval hM]

/-- The symbolic sum of a mapped range evaluates to the sum of the evaluated terms. -/
theorem fmat_sumS_map (n k : ℕ) (f : ℕ → SM) :
    fmat n (SM.eval y (sumS n n ((List.range k).map f))) = ∑ i : Fin k, fmat n (SM.eval y (f i)) := by
  rw [eval_sumS_fmat, List.map_map, sum_range_fin]
  rfl

/-- A symbolically scaled matrix evaluates to the scalar times the evaluated matrix. -/
theorem fmat_scaleS (n : ℕ) (a : CP) (S : SM) :
    fmat n (SM.eval y (scaleS n n a S)) = a.eval y • fmat n (SM.eval y S) := by
  rw [eval_scaleS, fmat_smul, fmat_fbox]

/-- A symbolic table of polynomials evaluates to the matrix of their values. -/
theorem fmat_tab (n : ℕ) (f : ℕ → ℕ → CP) :
    fmat n (SM.eval y (tab n n f)) = fun (m p : Fin n) => (f m p).eval y := by
  ext m p
  simp [fmat, eval_tab, fbox, m.isLt, p.isLt, getE_tab]

/-- A statement for all naturals below `k` is the same as for all elements of `Fin k`. -/
theorem forall_range_iff {P : ℕ → Prop} (k : ℕ) : (∀ i < k, P i) ↔ ∀ i : Fin k, P i :=
  ⟨fun h i => h i i.isLt, fun h i hi => h ⟨i, hi⟩⟩

/-- A statement for all members of the image of `range k` under `f` is the same as for all `f i`
    with `i : Fin k`. -/
theorem forall_mem_range_map {α : Type*} {P : α → Prop} (k : ℕ) (f : ℕ → α) :
    (∀ φ ∈ (List.range k).map f, P φ) ↔ ∀ i : Fin k, P (f i) := by
  rw [List.forall_mem_map]
  simp only [List.mem_range]
  exact forall_range_iff k

/-- A statement for all members of the doubly indexed image of `range k` is the same as for all `f
    i j` with `i j : Fin k`. -/
theorem forall_mem_range2 {α : Type*} {P : α → Prop} (k : ℕ) (f : ℕ → ℕ → α) :
    (∀ φ ∈ (List.range k).flatMap fun i => (List.range k).map (f i), P φ) ↔
      ∀ i j : Fin k, P (f i j) := by
  constructor
  · intro h i j
    exact h _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 i.isLt, List.mem_map.2 ⟨j, List.mem_range.2 j.isLt, rfl⟩⟩)
  · intro h φ hφ
    obtain ⟨i, hi, hφ⟩ := List.mem_flatMap.1 hφ
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hφ
    exact h ⟨i, List.mem_range.1 hi⟩ ⟨j, List.mem_range.1 hj⟩

/-- The formulas of letter `g` hold exactly when the letter checks hold at the stored matrices. -/
theorem letF_iff (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) (g : ℕ) :
    (∀ φ ∈ s.letF Ms g, φ.Holds y) ↔ s.LetterChecks A g := by
  simp only [letF, cdim_succ, List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq]
  rw [forall_mem_range2, forall_mem_range_map, forall_mem_range2, forall_mem_range_map, forall_mem_range2]
  simp only [holds_eqF_fmat, fmat_fmul, fmat_sumS_map, fmat_scaleS, fmat_fadj, eval_adjS, eval_mulS,
    eval_idS, fmat_fid, letL_eval hM, letR_eval hM, eval_scst hM, eval_strL hM]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    exact ⟨h1, h2, fun i => h3 i, h4, h5, fun i => h6 i, h7⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩

/-- **The action checks are their formulas.** -/
theorem actF_iff (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) :
    (∀ φ ∈ s.actF Ms, φ.Holds y) ↔ s.ActionChecks A := by
  simp only [actF, List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq]
  rw [forall_mem_range_map, forall_mem_range2, forall_mem_range2, forall_mem_range_map, forall_mem_range_map]
  have hg : (∀ φ ∈ (List.range s.dims.length).flatMap fun g => s.letF Ms g, φ.Holds y) ↔
      ∀ g < s.dims.length, s.LetterChecks A g := by
    simp only [List.mem_flatMap, List.mem_range, forall_exists_index, and_imp]
    constructor
    · intro h g hg
      exact (letF_iff hM g).1 fun φ hφ => h φ g hg hφ
    · intro h φ g hg hφ
      exact (letF_iff hM g).2 (h g hg) φ hφ
  rw [hg]
  simp only [holds_eqF_sc]
  simp only [holds_eqF_fmat, fmat_fmul, fmat_sumS_map, fmat_scaleS, fmat_fadj, eval_adjS,
    eval_mulS, eval_idS, fmat_fid, regL_eval hM, regR_eval hM, eval_scst hM, eval_strS, fmat_tab]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    refine ⟨h1, fun i j => ?_, h3, h4, fun i m n => ?_, fun i m n => ?_, h7⟩
    · rw [h2 i j]; split_ifs with h h' h' <;> simp_all [Fin.ext_iff]
    · exact congrFun (congrFun (h5 i) m) n
    · exact congrFun (congrFun (h6 i) m) n
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨⟨⟨⟨⟨⟨h1, fun i j => ?_⟩, h3⟩, h4⟩, fun i => ?_⟩, fun i => ?_⟩, h7⟩
    · rw [h2 i j]; split_ifs with h h' h' <;> simp_all [Fin.ext_iff]
    · ext m n; exact h5 i m n
    · ext m n; exact h6 i m n

end Shape

end SymPlGH.Decision.Compile.Bal
