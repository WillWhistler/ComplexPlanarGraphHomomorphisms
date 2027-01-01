module

public import SymPlGH.Decision.Branch.PrimZeta
public import SymPlGH.Decision.Branch.PrimVal
public import SymPlGH.Decision.Run.Quant

/-!
# A sentence pinning `exp(2πi/2^t)`

`zetaF t pairs` says that for every listed pair `(a, e)` the fraction `a` is `ζ^e`
with `ζ = exp(2πi/2^t)`: the sentence quantifies the square roots
`w₂, …, w_t` (`w₂² = −1`, `Im w₂ > 0`, `w_{k+1}² = w_k`, `Re w_{k+1} > 0`), and the
variables of the fractions are shifted past them (`NumC.shift`). It holds exactly when
every listed equation holds (`holds_zetaF`), and at described numbers the real solver
decides it (`zetaB_iff`).
-/

@[expose] public section

namespace SymPlGH.Decision.Branch

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest

/-! ### The chain of square roots -/

/-- `ζ` as a fraction in the quantified square roots (`1`, `−1` when `t < 2`). -/
def zetaN (t : ℕ) : NumC :=
  if t = 0 then NumC.ofInt 1 else if t = 1 then NumC.ofInt (-1) else NumC.ofCP (CP.var (t - 2))

/-- The conditions on the square roots. -/
def zetaAtoms (t : ℕ) : List Atom :=
  if t < 2 then [] else
    zeroAtoms (CP.add (CP.mul (CP.var 0) (CP.var 0)) (CP.int 1)) ++ [(MPoly.var 1, posC)] ++
      (List.range (t - 2)).flatMap fun k =>
        zeroAtoms (CP.sub (CP.mul (CP.var (k + 1)) (CP.var (k + 1))) (CP.var k)) ++
          [(MPoly.var (2 * (k + 1)), posC)]

/-- The number of quantified reals. -/
def zetaVars (t : ℕ) : ℕ := 2 * (t - 1)

/-- Any real values of the auxiliary variables satisfying the atoms of the square-root chain give
    the described number `zetaN t` the value `exp(2πi/2^t)`. -/
theorem zeta_chain_sound {t : ℕ} (L : List ℝ) (hL : L.length = zetaVars t) (y : ℕ → ℝ)
    (h : ∀ a ∈ zetaAtoms t, Atom.Holds (prepend L y) a) :
    NumC.val (prepend L y) (zetaN t) = zetaTwo t := by
  rcases Nat.lt_or_ge t 2 with ht | ht
  · interval_cases t
    · simp [zetaN, zetaTwo_zero]
    · simp [zetaN, zetaTwo_one]
  set z := prepend L y
  have hz : t ≠ 0 ∧ t ≠ 1 := ⟨by omega, by omega⟩
  simp only [zetaN, hz.1, hz.2, ↓reduceIte, NumC.val_ofCP, CP.eval_var]
  simp only [zetaAtoms, show ¬ t < 2 by omega, ↓reduceIte, List.mem_append, List.mem_flatMap,
    List.mem_range, List.mem_singleton] at h
  -- the first root
  have h0 : CP.unknown z 0 = zetaTwo 2 := by
    apply eq_zetaTwo_two
    · have := (holds_zeroAtoms z _).1 fun a ha => h a (.inl (.inl ha))
      simp only [CP.eval_add, CP.eval_mul, CP.eval_var, CP.eval_int] at this
      push_cast at this
      linear_combination this
    · have := (holds_posC z _).1 (h _ (.inl (.inr rfl)))
      simpa [CP.unknown] using this
  -- induction along the chain
  have step : ∀ k, k + 2 ≤ t → CP.unknown z k = zetaTwo (k + 2) := by
    intro k
    induction k with
    | zero => intro _; exact h0
    | succ k ih =>
      intro hk
      apply eq_zetaTwo_succ (by omega)
      · have := (holds_zeroAtoms z _).1 fun a ha => h a (.inr ⟨k, by omega, .inl ha⟩)
        simp only [CP.eval_sub, CP.eval_mul, CP.eval_var] at this
        rw [← ih (by omega)]
        linear_combination this
      · have := (holds_posC z _).1 (h _ (.inr ⟨k, by omega, .inr rfl⟩))
        simpa [CP.unknown] using this
  rw [step (t - 2) (by omega)]
  congr 1; omega

/-- The described number `zetaN t` is well defined at every assignment. -/
theorem good_zetaN (t : ℕ) (y : ℕ → ℝ) : NumC.Good y (zetaN t) := by
  unfold zetaN
  split_ifs
  · exact NumC.good_ofInt y _
  · exact NumC.good_ofInt y _
  · exact NumC.good_ofCP y _

/-- The atoms of the square-root chain for `exp(2πi/2^t)` are satisfiable by some values of the
    auxiliary variables. -/
theorem zeta_chain_complete (t : ℕ) (y : ℕ → ℝ) :
    ∃ L : List ℝ, L.length = zetaVars t ∧ ∀ a ∈ zetaAtoms t, Atom.Holds (prepend L y) a := by
  rcases Nat.lt_or_ge t 2 with ht | ht
  · refine ⟨[], by simp only [List.length_nil, zetaVars]; omega, ?_⟩
    simp [zetaAtoms, ht]
  obtain ⟨L, hlen, hL⟩ := exists_reals fun j : Fin (t - 1) => zetaTwo (j + 2)
  refine ⟨L, hlen, ?_⟩
  have hu : ∀ k, k + 2 ≤ t → CP.unknown (prepend L y) k = zetaTwo (k + 2) := fun k hk =>
    hL y ⟨k, by omega⟩
  intro a ha
  simp only [zetaAtoms, show ¬ t < 2 by omega, ↓reduceIte, List.mem_append, List.mem_flatMap,
    List.mem_range, List.mem_singleton] at ha
  rcases ha with (ha | rfl) | ⟨k, hk, ha | rfl⟩
  · refine (holds_zeroAtoms _ _).2 ?_ a ha
    simp only [CP.eval_add, CP.eval_mul, CP.eval_var, CP.eval_int, hu 0 (by omega)]
    rw [show (0 : ℕ) + 2 = 2 from rfl, zetaTwo_two]
    push_cast; rw [Complex.I_mul_I]; ring
  · rw [holds_posC, MPoly.eval_var]
    have := hu 0 (by omega)
    have him := congrArg Complex.im this
    simp only [CP.unknown] at him
    rw [him, zetaTwo_two]; simp
  · refine (holds_zeroAtoms _ _).2 ?_ a ha
    simp only [CP.eval_sub, CP.eval_mul, CP.eval_var, hu k (by omega), hu (k + 1) (by omega)]
    rw [show k + 1 + 2 = (k + 2) + 1 by ring, ← zetaTwo_sq (k + 2)]
    ring
  · rw [holds_posC, MPoly.eval_var]
    have := hu (k + 1) (by omega)
    have hre := congrArg Complex.re this
    simp only [CP.unknown] at hre
    rw [hre]
    exact re_zetaTwo_pos (by omega)

/-- **The sentence pinning `ζ`**: every listed fraction is the listed power of `ζ`. -/
def zetaF (t : ℕ) (pairs : List (NumC × ℕ)) : RFormula :=
  exC (t - 1) (zetaAtoms t ++ pairs.flatMap fun p =>
    eqAtoms (NumC.shift (zetaVars t) p.1) (NumC.npow (zetaN t) p.2))

/-- The sentence `zetaF t pairs` holds exactly when every listed fraction `a` has value `ζ^e` for
    its exponent `e`, where `ζ = exp(2πi/2^t)`. -/
theorem holds_zetaF (t : ℕ) (pairs : List (NumC × ℕ)) (y : ℕ → ℝ)
    (hg : ∀ p ∈ pairs, NumC.Good y p.1) :
    (zetaF t pairs).Holds y ↔ ∀ p ∈ pairs, NumC.val y p.1 = zetaTwo t ^ p.2 := by
  rw [zetaF, holds_exC]
  constructor
  · rintro ⟨L, hL, h⟩ p hp
    have hz := zeta_chain_sound L hL y fun a ha => h a (List.mem_append_left _ ha)
    have hs := NumC.val_shift L y p.1
    have hgs := (NumC.good_shift L y p.1).2 (hg p hp)
    rw [hL] at hs hgs
    have e := (holds_eqAtoms _ hgs (NumC.good_npow _ (good_zetaN t _) _)).1
      fun a ha => h a (List.mem_append_right _ (List.mem_flatMap.2 ⟨p, hp, ha⟩))
    rw [hs, NumC.val_npow, hz] at e
    exact e
  · intro H
    obtain ⟨L, hL, h⟩ := zeta_chain_complete t y
    refine ⟨L, hL, fun a ha => ?_⟩
    rcases List.mem_append.1 ha with ha | ha
    · exact h a ha
    · obtain ⟨p, hp, ha⟩ := List.mem_flatMap.1 ha
      have hs := NumC.val_shift L y p.1
      have hgs := (NumC.good_shift L y p.1).2 (hg p hp)
      rw [hL] at hs hgs
      have hz := zeta_chain_sound L hL y h
      refine (holds_eqAtoms _ hgs (NumC.good_npow _ (good_zetaN t _) _)).2 ?_ a ha
      rw [hs, NumC.val_npow, hz, H p hp]

/-- **The test pinning `ζ`** at the numbers described by `ds`. -/
def zetaB (ds : List Iso) (t : ℕ) (pairs : List (NumC × ℕ)) : Bool :=
  decideTokens (describeTokens ds (exTokens (2 * (t - 1)) (conjCode (zetaAtoms t ++
    pairs.flatMap fun p => eqAtoms (NumC.shift (zetaVars t) p.1) (NumC.npow (zetaN t) p.2)))))

/-- The pinning test `zetaB` passes exactly when every listed fraction is the stated power of
    `exp(2πi/2^t)`. -/
theorem zetaB_iff {ds : List Iso} {L : List ℝ} (hL : List.Forall₂ Describes ds L) (t : ℕ)
    (pairs : List (NumC × ℕ)) (hg : ∀ p ∈ pairs, NumC.Good (envOf L) p.1) :
    zetaB ds t pairs = true ↔ ∀ p ∈ pairs, NumC.val (envOf L) p.1 = zetaTwo t ^ p.2 := by
  rw [zetaB, ← code_exC, ← holds_zetaF t pairs _ hg]
  exact decide_described hL _

end SymPlGH.Decision.Branch
