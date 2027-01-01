module

public import SymPlGH.Decision.Compile.Bal.Univ.Term2

/-!
# Blocks of quantified complex unknowns

Lemma 43.1, computing the list: at a fixed sequence the test is one finite real sentence, quantifying
universally over the tuples and the `w_j`, imposing compatibility by quantifying over the entries of a
unitary, and requiring the existence of common complex coefficients. Helpers for that sentence: universal
blocks (`allN`), implication (`impF`), shifting the complex unknowns past a block (`unknown_prepend_shift`),
prescribing the unknowns of a block (`exists_block`), symbolic matrices of unknowns (`tabV`) and the bounds of
the numbering of unknowns by `Nat.pair`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Univ

open SymPlGH.Decision.Spaces SymPlGH.Decision.Compile SymPlGH.Decision.Run SymPlGH.Decision.RealTest

/-- `n` universal quantifiers. -/
def allN (n : ℕ) (φ : RFormula) : RFormula := .not (exN n (.not φ))

/-- Implication. -/
def impF (φ ψ : RFormula) : RFormula := .or (.not φ) ψ

/-- The formula `allN n φ` holds exactly when `φ` holds after prepending every list of `n` reals. -/
theorem holds_allN (n : ℕ) (φ : RFormula) (y : ℕ → ℝ) :
    (allN n φ).Holds y ↔ ∀ L : List ℝ, L.length = n → φ.Holds (prepend L y) := by
  simp only [allN, RFormula.Holds, holds_exN, not_exists, not_and, not_not]

/-- An implication formula holds exactly when its hypothesis implies its conclusion. -/
theorem holds_impF (φ ψ : RFormula) (y : ℕ → ℝ) : (impF φ ψ).Holds y ↔ (φ.Holds y → ψ.Holds y) := by
  simp only [impF, RFormula.Holds]; (first | (clear * -; tauto) | tauto)

/-- After prepending `2m` values, unknown `m + j` is the original unknown `j`. -/
theorem unknown_prepend_shift (L : List ℝ) (y : ℕ → ℝ) (m j : ℕ) (hL : L.length = 2 * m) :
    CP.unknown (prepend L y) (m + j) = CP.unknown y j := by
  simp only [CP.unknown, prepend, hL]
  rw [dite_of_not (by omega), dite_of_not (by omega)]
  congr 2 <;> omega

/-- The unknowns of a block can be prescribed. -/
theorem exists_block (m : ℕ) (g : ℕ → ℂ) :
    ∃ L : List ℝ, L.length = 2 * m ∧ ∀ (y : ℕ → ℝ) (j : ℕ), j < m → CP.unknown (prepend L y) j = g j := by
  obtain ⟨L, hL, h⟩ := exists_reals (fun j : Fin m => g j)
  exact ⟨L, hL, fun y j hj => h y ⟨j, hj⟩⟩

/-- A symbolic matrix of unknowns. -/
def tabV (r c : ℕ) (f : ℕ → ℕ → ℕ) : SM := tab r c fun i j => CP.var (f i j)

/-- The table of unknowns `tabV r c f` evaluates to the box of the unknowns at `f i j`. -/
theorem eval_tabV (y : ℕ → ℝ) (r c : ℕ) (f : ℕ → ℕ → ℕ) :
    SM.eval y (tabV r c f) = fbox r c fun i j => CP.unknown y (f i j) := by
  rw [tabV, eval_tab]; simp only [CP.eval_var]

/-- Pairing of naturals is monotone in both arguments. -/
theorem pair_le_pair {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') : Nat.pair a b ≤ Nat.pair a' b' := by
  rcases Nat.eq_or_lt_of_le ha with rfl | ha
  · rcases Nat.eq_or_lt_of_le hb with rfl | hb
    · exact le_refl _
    · exact (Nat.pair_lt_pair_right _ hb).le
  · rcases Nat.eq_or_lt_of_le hb with rfl | hb
    · exact (Nat.pair_lt_pair_left _ ha).le
    · exact ((Nat.pair_lt_pair_left _ ha).trans (Nat.pair_lt_pair_right _ hb)).le

/-- The pairing function is strictly increasing in its second argument and monotone in its first. -/
theorem pair_lt_pair {a a' b b' : ℕ} (ha : a ≤ a') (hb : b < b') : Nat.pair a b < Nat.pair a' b' :=
  lt_of_le_of_lt (pair_le_pair ha (le_refl b)) (Nat.pair_lt_pair_right _ hb)

/-- The unknown of entry `(r, c)` of the given map `g` of the reading `i`. -/
def iT (i g r c : ℕ) : ℕ := Nat.pair 0 (Nat.pair i (Nat.pair g (Nat.pair r c)))
/-- The unknown of entry `(r, c)` of the member `i` of the family. -/
def iW (i r c : ℕ) : ℕ := Nat.pair 1 (Nat.pair i (Nat.pair 0 (Nat.pair r c)))
/-- A bound for these unknowns with `i < a`, `g < G`, `r, c < B`. -/
def mT (a G B : ℕ) : ℕ := Nat.pair 2 (Nat.pair a (Nat.pair G (Nat.pair B B)))

/-- Every table index `iT i g r c` within the bounds is below `mT a G B`. -/
theorem iT_lt {a G B i g r c : ℕ} (hi : i < a) (hg : g < G) (hr : r < B) (hc : c < B) : iT i g r c < mT a G B :=
  pair_lt_pair (by omega) (pair_lt_pair hi.le (pair_lt_pair hg.le (pair_lt_pair hr.le hc)))

/-- Every word index `iW i r c` within the bounds is below `mT a G B`. -/
theorem iW_lt {a G B i r c : ℕ} (hi : i < a) (hr : r < B) (hc : c < B) : iW i r c < mT a G B :=
  pair_lt_pair (by omega) (pair_lt_pair hi.le (pair_lt_pair (Nat.zero_le _) (pair_lt_pair hr.le hc)))

end SymPlGH.Decision.Compile.Bal.Univ
