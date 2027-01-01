module

public import SymPlGH.Decision.Compile.Bal.Univ.Sent

/-!
# Evaluating the symbolic parts of the sentence

Lemma 43.1, computing the list. The symbolic given maps, family members, actions and
values of token lists of the sentence of a spanning prefix evaluate to flat readings (`Tz`), family
members (`Wz`), actions (`eval_factS`) and ordinary values (`eval_pvS`); past a block of quantified
unknowns the shifted symbolic matrices evaluate as before (`eval_tS_shift`, `eval_wS_shift`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Univ

open SymPlGH.Decision.Spaces SymPlGH.Decision.Compile SymPlGH.Decision.Run SymPlGH.Decision.RealTest Finset

variable (gs : GenL) (X Y : Word Bool)

/-- The flat reading of the given maps at an environment. -/
def Tz (z : ℕ → ℝ) (n i : ℕ) (g : ℕ) : FM := SM.eval z (tS gs 0 n i g)

/-- The flat family member at an environment. -/
def Wz (z : ℕ → ℝ) (n i : ℕ) : FM := SM.eval z (wS X Y 0 n i)

variable {gs X Y}

/-- After prepending `2m` values, the symbolic table `tS` evaluates to the table `Tz` of the
    original assignment. -/
theorem eval_tS_shift (L : List ℝ) (z : ℕ → ℝ) (m n i g : ℕ) (hL : L.length = 2 * m) :
    SM.eval (prepend L z) (tS gs m n i g) = Tz gs z n i g := by
  simp only [Tz, tS, eval_tabV, unknown_prepend_shift L z m _ hL, Nat.zero_add]

/-- After prepending `2m` values, the symbolic matrix `wS` evaluates to the matrix `Wz` of the
    original assignment. -/
theorem eval_wS_shift (L : List ℝ) (z : ℕ → ℝ) (m n i : ℕ) (hL : L.length = 2 * m) :
    SM.eval (prepend L z) (wS X Y m n i) = Wz X Y z n i := by
  simp only [Wz, wS, eval_tabV, unknown_prepend_shift L z m _ hL, Nat.zero_add]

/-- The tables `Tz` are boxed at the generator sizes. -/
theorem tBoxed_Tz (z : ℕ → ℝ) (n i : ℕ) : TBoxed n gs (Tz gs z n i) := by
  intro g _ _
  simp only [Tz, tS, eval_tabV]
  exact boxed_fbox _ _ _

/-- The matrix `Wz` is boxed at the sizes of the words. -/
theorem boxed_Wz (z : ℕ → ℝ) (n i : ℕ) : Boxed (sz n Y) (sz n X) (Wz X Y z n i) := by
  simp only [Wz, wS, eval_tabV]; exact boxed_fbox _ _ _

/-- The symbolic factorization evaluates to the factorization of the evaluated matrix. -/
theorem eval_factS (z : ℕ → ℝ) (n : ℕ) (U : SM) : ∀ W : Word Bool,
    SM.eval z (factS n U W) = fact n (SM.eval z U) W
  | .empty => by simp only [factS, fact, eval_idS]
  | .letter true => by simp only [factS, fact, eval_boxS]
  | .letter false => by
    simp only [factS, fact, eval_tab, CP.eval_conj]; rfl
  | .tensor V W => by simp only [factS, fact, eval_kronS, eval_factS z n U V, eval_factS z n U W]

/-- The symbolic generator values evaluate to the generator values of the evaluated tables. -/
theorem eval_VS (z : ℕ → ℝ) (o n i : ℕ) :
    (fun g => SM.eval z (VS gs o n i g)) = otab n gs fun g => SM.eval z (tS gs o n i g) := by
  funext g; simp only [VS, eval_sgval, otab]

/-- The symbolic presentation values evaluate to the presentation values of the evaluated tables. -/
theorem eval_pvS (z : ℕ → ℝ) (n : ℕ) (VS' : ℕ → SM) (l : List ℕ) :
    SM.eval z (pvS gs X Y n VS' l) = pv n gs (fun g => SM.eval z (VS' g)) l X Y := by
  unfold pvS pv
  rcases decT l with _ | u
  · simp [eval_nil]
  · simp only [Option.bind_some]
    have h := eval_sov n gs VS' z u
    revert h
    generalize sov n gs VS' u = o
    intro h
    rw [← h]
    rcases o with _ | ⟨X', Y', S⟩
    · simp [oeval, eval_nil]
    · simp only [oeval, Option.map_some]
      split_ifs <;> simp [eval_nil]

/-- The symbolic matrix `uS n` evaluates to the box of the unknowns at the pairs `(r, c)`. -/
theorem eval_uS (z : ℕ → ℝ) (n : ℕ) :
    SM.eval z (uS n) = fbox n n fun r c => CP.unknown z (Nat.pair r c) := by
  simp only [uS, eval_tabV]

end SymPlGH.Decision.Compile.Bal.Univ
