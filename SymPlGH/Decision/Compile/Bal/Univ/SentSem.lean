module

public import SymPlGH.Decision.Compile.Bal.Univ.SentEval

/-!
# The truth of the sentence of a spanning prefix

Lemma 43.1, computing the list. At an environment the hypothesis of the sentence is
the compatibility condition for the readings and the family read from the environment (`holds_hypF`, from
`holds_pairF` for one pair), and the conclusion is the existence of common coefficients
(`holds_concF`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Univ

open SymPlGH.Decision.Spaces SymPlGH.Decision.Compile SymPlGH.Decision.Run SymPlGH.Decision.RealTest Finset

variable {gs : GenL} {X Y : Word Bool}

/-- A conjunction of the formulas produced from a list holds exactly when each produced formula
    holds. -/
theorem holds_andF_filterMap {α : Type*} (l : List α) (f : α → Option RFormula) (z : ℕ → ℝ) :
    (andF (l.filterMap f)).Holds z ↔ ∀ a ∈ l, ∀ φ, f a = some φ → φ.Holds z := by
  rw [holds_andF]
  constructor
  · intro h a ha φ hf; exact h φ (List.mem_filterMap.2 ⟨a, ha, hf⟩)
  · intro h φ hφ
    obtain ⟨a, ha, hf⟩ := List.mem_filterMap.1 hφ
    exact h a ha φ hf

/-- For symbolic matrices whose values are boxed at `r × c`, the equality formula holds exactly
    when the values are equal. -/
theorem eqF_boxed_iff {r c : ℕ} {S T : SM} {z : ℕ → ℝ} (hS : Boxed r c (SM.eval z S))
    (hT : Boxed r c (SM.eval z T)) : (eqF r c S T).Holds z ↔ SM.eval z S = SM.eval z T := by
  rw [holds_eqF, fbox_of_boxed hS, fbox_of_boxed hT]

/-- The unitary read from an environment. -/
def uz (z : ℕ → ℝ) (n : ℕ) : FM := SM.eval z (uS n)

/-- The unitary read from the variables is boxed. -/
theorem boxed_uz (z : ℕ → ℝ) (n : ℕ) : Boxed n n (uz z n) := by
  rw [uz, eval_uS]; exact boxed_fbox _ _ _

/-- The unitarity formula holds exactly when the read matrix is unitary. -/
theorem holds_unitF (z : ℕ → ℝ) (n : ℕ) : (unitF n).Holds z ↔ FUnitary n (uz z n) := by
  simp only [unitF, RFormula.Holds]
  rw [eqF_boxed_iff (by rw [eval_mulS]; exact boxed_fmul _ _ _ _ _) (by rw [eval_idS]; exact boxed_fid _),
    eqF_boxed_iff (by rw [eval_mulS]; exact boxed_fmul _ _ _ _ _) (by rw [eval_idS]; exact boxed_fid _)]
  simp only [eval_mulS, eval_adjS, eval_idS, FUnitary, uz]
  rw [show (Boxed n n (SM.eval z (uS n))) = True from eq_true (boxed_uz z n)]
  simp

/-- The carrying formula holds exactly when the read unitary carries one table to the other. -/
theorem holds_carriesF (L : List ℝ) (z : ℕ → ℝ) (n i j : ℕ) (hL : L.length = 2 * mU n) :
    (carriesF gs (mU n) n i j).Holds (prepend L z) ↔
      FCarries n gs (uz (prepend L z) n) (Tz gs z n i) (Tz gs z n j) := by
  rw [carriesF, holds_andF_filterMap]
  constructor
  · intro h g hg h0
    have := h g (List.mem_range.2 hg) _ (by rw [ite_of h0])
    rwa [eqF_boxed_iff (by rw [eval_mulS]; exact boxed_fmul _ _ _ _ _)
      (by rw [eval_mulS]; exact boxed_fmul _ _ _ _ _), eval_mulS, eval_mulS, eval_factS, eval_factS,
      eval_tS_shift L z _ n i g hL, eval_tS_shift L z _ n j g hL] at this
  · intro h g hg φ hφ
    by_cases h0 : gkind gs g = 0
    · rw [ite_of h0, Option.some.injEq] at hφ
      subst hφ
      rw [eqF_boxed_iff (by rw [eval_mulS]; exact boxed_fmul _ _ _ _ _)
        (by rw [eval_mulS]; exact boxed_fmul _ _ _ _ _), eval_mulS, eval_mulS, eval_factS, eval_factS,
        eval_tS_shift L z _ n i g hL, eval_tS_shift L z _ n j g hL]
      exact h g (List.mem_range.1 hg) h0
    · rw [ite_of_not h0] at hφ; exact absurd hφ (by simp)

/-- **One pair of the hypothesis is the compatibility condition for that pair.** -/
theorem holds_pairF (z : ℕ → ℝ) (n i j : ℕ) :
    (pairF gs X Y n i j).Holds z ↔ ∀ u, FUnitary n u → FCarries n gs u (Tz gs z n i) (Tz gs z n j) →
      fmul (sz n Y) (sz n Y) (sz n X) (fact n u Y) (Wz X Y z n i) =
        fmul (sz n Y) (sz n X) (sz n X) (Wz X Y z n j) (fact n u X) := by
  have key : ∀ L : List ℝ, L.length = 2 * mU n →
      ((impF (.and (unitF n) (carriesF gs (mU n) n i j))
        (eqF (sz n Y) (sz n X)
          (mulS (sz n Y) (sz n Y) (sz n X) (factS n (uS n) Y) (wS X Y (mU n) n i))
          (mulS (sz n Y) (sz n X) (sz n X) (wS X Y (mU n) n j) (factS n (uS n) X)))).Holds (prepend L z) ↔
        (FUnitary n (uz (prepend L z) n) → FCarries n gs (uz (prepend L z) n) (Tz gs z n i) (Tz gs z n j) →
          fmul (sz n Y) (sz n Y) (sz n X) (fact n (uz (prepend L z) n) Y) (Wz X Y z n i) =
            fmul (sz n Y) (sz n X) (sz n X) (Wz X Y z n j) (fact n (uz (prepend L z) n) X))) := by
    intro L hL
    rw [holds_impF]
    simp only [RFormula.Holds]
    rw [holds_unitF, holds_carriesF L z n i j hL,
      eqF_boxed_iff (by rw [eval_mulS]; exact boxed_fmul _ _ _ _ _)
        (by rw [eval_mulS]; exact boxed_fmul _ _ _ _ _),
      eval_mulS, eval_mulS, eval_factS, eval_factS, eval_wS_shift L z _ n i hL,
      eval_wS_shift L z _ n j hL]
    exact and_imp
  rw [pairF, holds_allN]
  constructor
  · intro h u hu hc
    obtain ⟨L, hL, hLu⟩ := exists_block (mU n) fun j => u (Nat.unpair j).1 (Nat.unpair j).2
    have hu' : uz (prepend L z) n = u := by
      rw [uz, eval_uS]
      refine Boxed.ext (boxed_fbox _ _ _) hu.1 fun r hr c hc' => ?_
      simp only [fbox, hr, hc', and_self, ite_true]
      rw [hLu z _ (pair_lt_pair hr.le hc'), Nat.unpair_pair]
    have := (key L hL).1 (h L hL)
    rw [hu'] at this
    exact this hu hc
  · intro h L hL
    exact (key L hL).2 (h _)

/-- **The hypothesis of the sentence is the compatibility condition** for the readings and the family read from
the environment. -/
theorem holds_hypF (z : ℕ → ℝ) (ns : List ℕ) :
    (hypF gs X Y ns).Holds z ↔
      FCompat (fun i : Fin ns.length => ns.getD i 0) gs (fun i => Tz gs z (ns.getD i 0) i) X Y
        (fun i => Wz X Y z (ns.getD i 0) i) := by
  rw [hypF, holds_andF]
  constructor
  · intro h i j hij
    have := h _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 i.isLt,
      List.mem_filterMap.2 ⟨j, List.mem_range.2 j.isLt, by rw [ite_of hij]⟩⟩)
    rw [holds_pairF] at this
    intro u hu hc
    dsimp only at hij hu hc ⊢
    rw [← hij] at hc ⊢
    exact this u hu hc
  · intro h φ hφ
    obtain ⟨i, hi, hφ⟩ := List.mem_flatMap.1 hφ
    obtain ⟨j, hj, hφ⟩ := List.mem_filterMap.1 hφ
    by_cases hij : ns.getD i 0 = ns.getD j 0
    · rw [ite_of hij, Option.some.injEq] at hφ
      subst hφ
      rw [holds_pairF]
      intro u hu hc
      have := h ⟨i, List.mem_range.1 hi⟩ ⟨j, List.mem_range.1 hj⟩ hij u hu
      dsimp only at this
      rw [← hij] at this
      exact this hc
    · rw [ite_of_not hij] at hφ; exact absurd hφ (by simp)

end SymPlGH.Decision.Compile.Bal.Univ
