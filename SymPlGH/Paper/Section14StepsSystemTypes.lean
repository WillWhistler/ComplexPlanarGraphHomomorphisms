module

public import SymPlGH.Paper.Section14StepsWeightReadoutLeft

/-!
# The wire types of the system run from `1` to `1` (Section 14.6, Lemma 14.19, (W2), (W3))

* `classTypeL`, `classTypeR` : the wires `ℂ = 𝕎^{(1)} ℕ_R` and `ℂ' = 𝕎^{(1)} ℕ_L`, the range of the squares
  followed by the algebra of the side opposite to the vertex that it serves, with the passages of the other
  colour formed with the exponents `-1, 1`;
* `chainR_runsFrom`, `chainL_runsFrom` : the strings of the weights run from `1` to `1`, their factors running
  from `1` to `3`, `3` to `5`, … and back (right side), from `1` to `-1`, … and back (left side);
* `chainR_isPassed`, `chainL_isPassed`, `classType*_isPassed` : (W2).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsWireSystem

open Matrix SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsSquareRange SymPlGH.Paper.StepsDisplacement
  SymPlGH.Paper.StepsOtherColour SymPlGH.Paper.StepsOtherPassage

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Cl : Type} [Fintype Cl] [DecidableEq Cl]
  {C : Matrix ι ι ℂ} (Q : SquareClasses C Cl)

theorem chainR_runsFrom {top : WireType ι} :
    ∀ (k : ℕ) (e : ℤ), (∀ i < k, RunsFrom C (Q.Lsq (e + 2 * i)) (Q.Rsq (e + 2 * i)) (e + 2 * i) (e + 2 * i - 2)) →
      RunsFrom C top.L top.R (e + 2 * k - 2) 1 → RunsFrom C (chainR Q e k top).L (chainR Q e k top).R (e - 2) 1
  | 0, e, _, htop => by
    simp only [Nat.cast_zero, mul_zero, add_zero] at htop
    exact htop
  | k + 1, e, hW, htop => by
    have h0 := hW 0 (Nat.succ_pos k)
    simp only [Nat.cast_zero, mul_zero, add_zero] at h0
    have ih := chainR_runsFrom k (e + 2) (fun i hi => by
        have := hW (i + 1) (Nat.succ_lt_succ hi)
        rw [show e + 2 + 2 * (i : ℤ) = e + 2 * ((i + 1 : ℕ) : ℤ) by push_cast; ring]
        exact this)
      (by rw [show e + 2 + 2 * (k : ℤ) - 2 = e + 2 * ((k + 1 : ℕ) : ℤ) - 2 by push_cast; ring]; exact htop)
    rw [show e + 2 - 2 = e by ring] at ih
    exact WireType.runsFrom_join (W₁ := (sqType Q e).dual) (WireType.runsFrom_dual' (W := sqType Q e) h0) ih

theorem chainL_runsFrom {top : WireType ι} :
    ∀ (k : ℕ) (e : ℤ), (∀ i < k, RunsFrom C (Q.Lsq (e - 2 * i)) (Q.Rsq (e - 2 * i)) (e - 2 * i) (e - 2 * i - 2)) →
      RunsFrom C top.L top.R (e - 2 * k) 1 → RunsFrom C (chainL Q e k top).L (chainL Q e k top).R e 1
  | 0, e, _, htop => by
    simp only [Nat.cast_zero, mul_zero, sub_zero] at htop
    exact htop
  | k + 1, e, hW, htop => by
    have h0 := hW 0 (Nat.succ_pos k)
    simp only [Nat.cast_zero, mul_zero, sub_zero] at h0
    have ih := chainL_runsFrom k (e - 2) (fun i hi => by
        have := hW (i + 1) (Nat.succ_lt_succ hi)
        rw [show e - 2 - 2 * (i : ℤ) = e - 2 * ((i + 1 : ℕ) : ℤ) by push_cast; ring]
        exact this)
      (by rw [show e - 2 - 2 * (k : ℤ) = e - 2 * ((k + 1 : ℕ) : ℤ) by push_cast; ring]; exact htop)
    exact WireType.runsFrom_join (W₁ := sqType Q e) h0 ih

theorem chainR_isPassed {top : WireType ι} :
    ∀ (k : ℕ) (e : ℤ), (∀ i < k, (sqType Q (e + 2 * i)).IsPassed) → top.IsPassed → (chainR Q e k top).IsPassed
  | 0, _, _, htop => htop
  | k + 1, e, hW, htop => by
    have h0 := hW 0 (Nat.succ_pos k)
    simp only [Nat.cast_zero, mul_zero, add_zero] at h0
    exact WireType.isPassed_join (WireType.isPassed_dual h0) (chainR_isPassed k (e + 2) (fun i hi => by
      have := hW (i + 1) (Nat.succ_lt_succ hi)
      rw [show e + 2 + 2 * (i : ℤ) = e + 2 * ((i + 1 : ℕ) : ℤ) by push_cast; ring]
      exact this) htop)

theorem chainL_isPassed {top : WireType ι} :
    ∀ (k : ℕ) (e : ℤ), (∀ i < k, (sqType Q (e - 2 * i)).IsPassed) → top.IsPassed → (chainL Q e k top).IsPassed
  | 0, _, _, htop => htop
  | k + 1, e, hW, htop => by
    have h0 := hW 0 (Nat.succ_pos k)
    simp only [Nat.cast_zero, mul_zero, sub_zero] at h0
    exact WireType.isPassed_join h0 (chainL_isPassed k (e - 2) (fun i hi => by
      have := hW (i + 1) (Nat.succ_lt_succ hi)
      rw [show e - 2 - 2 * (i : ℤ) = e - 2 * ((i + 1 : ℕ) : ℤ) by push_cast; ring]
      exact this) htop)

variable {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d}

/-- **The class wire of the left side**, `ℂ = 𝕎^{(1)} ℕ_R` (with `ℕ_R` the algebra of the right side as a
displacement wire, the left colour passing it with the exponents `1, -1` of `Cᵀ`). -/
def classTypeL (N : DisplacementWire A) : WireType ι := WireType.join (sqType Q 1) (dispTypeR N C 1 (-1))

/-- **The class wire of the right side**, `ℂ' = 𝕎^{(1)} ℕ_L` (the right colour passing `ℕ_L` with the exponents
`-1, 1`). -/
def classTypeR (N : DisplacementWire A) : WireType ι := WireType.join (sqType Q 1) (dispType N C (-1) 1)

theorem classTypeL_runsFrom (N : DisplacementWire A) (hW : RunsFrom C (Q.Lsq 1) (Q.Rsq 1) 1 (1 - 2))
    (hN : RunsFrom C (dispTypeR N C 1 (-1)).L (dispTypeR N C 1 (-1)).R (-1) (-(-1))) :
    RunsFrom C (classTypeL Q N).L (classTypeL Q N).R 1 1 := by
  have h2 : RunsFrom C (dispTypeR N C 1 (-1)).L (dispTypeR N C 1 (-1)).R (1 - 2) 1 := by
    simpa using hN
  exact WireType.runsFrom_join (W₁ := sqType Q 1) hW h2

theorem classTypeR_runsFrom (N : DisplacementWire A) (hW : RunsFrom C (Q.Lsq 1) (Q.Rsq 1) 1 (1 - 2))
    (hN : RunsFrom C (dispType N C (-1) 1).L (dispType N C (-1) 1).R (-1) 1) :
    RunsFrom C (classTypeR Q N).L (classTypeR Q N).R 1 1 := by
  have h2 : RunsFrom C (dispType N C (-1) 1).L (dispType N C (-1) 1).R (1 - 2) 1 := by
    simpa using hN
  exact WireType.runsFrom_join (W₁ := sqType Q 1) hW h2

end SymPlGH.Paper.StepsWireSystem
