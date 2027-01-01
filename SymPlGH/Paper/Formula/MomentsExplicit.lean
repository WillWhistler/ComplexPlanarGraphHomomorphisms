module

public import SymPlGH.Paper.Formula.Moments

/-!
# The local factor `r(d)` in closed form

Theorem 4.1. At an active residue `n = d mod h` the local factor is

  `r(d) = ∑_l c_n(l) u_l^d / F_n(k)`,   `F_n(k) = ∑_l c_n(l) (c l)^k`,

where `c_n` is a nonzero coefficient vector of the profile law (2), `u_l` the
level-dependent weight (the image `J(b_l)` of the base) and `(c l)^k` the
multiplicity of a colour of level `l` in the lift; at an inactive residue it
is zero. The profile law determines `c_n` up to a nonzero scalar, which
cancels, so `c_n` may be taken to be the profile of any active class, as in
the test of Theorem 20.2. `localFactor` is this number with the profile of one
active class; `localFactor_eq_of_active` shows that every active class gives
the same value, and `F_n(k) ≠ 0` there by the choice of `k`. No hypothesis
beyond those of `exists_momentRatio` is needed: `explicit_momentRatio` is
`exists_momentRatio` with this `R`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Formula

open SymPlGH.Structure
open scoped BigOperators

variable {l r m n : ℕ}

section Profile

variable (B : Fin l → Fin r → ℂ)

open Classical in
/-- **The local factor** `r(d) = ∑_l c_n(l) u_l^d / F_n(k)` of Lemma 20.4,
with `c_n` the profile at degree `d` of an active class and
`F_n(k) = ∑_l c_n(l) (c l)^k`; zero when no class is active at `d`. -/
def localFactor (u : Fin l → ℂ) (c : ℝ) (k d : ℕ) : ℂ :=
  if h : ∃ o, RowActive B o d then
    (∑ L ∈ Finset.univ.image (rowLevel B),
        rowProfile B (Classical.choose h) d L * levelFunction B u L ^ d) /
      ∑ L ∈ Finset.univ.image (rowLevel B),
        rowProfile B (Classical.choose h) d L * ((c * L : ℝ) : ℂ) ^ k
  else 0

variable {B}

/-- At an active class the denominator `F_n(k)` of the local factor is
nonzero, by the choice of the power. -/
theorem levelSum_power_ne_zero {k : ℕ}
    (power : ∀ x d, RowActive B x d → rowProfileValue B x d k ≠ 0) {c : ℝ} (hc : 0 < c)
    {o : Fin l} {d : ℕ} (active : RowActive B o d) :
    (∑ L ∈ Finset.univ.image (rowLevel B), rowProfile B o d L * ((c * L : ℝ) : ℂ) ^ k) ≠ 0 := by
  have e : (∑ L ∈ Finset.univ.image (rowLevel B), rowProfile B o d L * ((c * L : ℝ) : ℂ) ^ k) =
      (c : ℂ) ^ k * rowProfileValue B o d k := by
    rw [rowProfileValue_eq_levelSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    push_cast
    ring
  rw [e]
  exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hc.ne')) (power o d active)

/-- The level sums of every class at degree `d` are `r(d)` times the
multiplicity sums, with `r(d) = localFactor`. -/
theorem levelSum_localFactor (law : RowProfileLaw B) {k : ℕ}
    (power : ∀ x d, RowActive B x d → rowProfileValue B x d k ≠ 0) {c : ℝ} (hc : 0 < c)
    (u : Fin l → ℂ) (d : ℕ) (o : Fin l) :
    (∑ L ∈ Finset.univ.image (rowLevel B), rowProfile B o d L * levelFunction B u L ^ d) =
      localFactor B u c k d *
        ∑ L ∈ Finset.univ.image (rowLevel B), rowProfile B o d L * ((c * L : ℝ) : ℂ) ^ k := by
  classical
  set S := Finset.univ.image (rowLevel B)
  unfold localFactor
  split_ifs with h
  · set o₀ := Classical.choose h
    have act₀ : RowActive B o₀ d := Classical.choose_spec h
    have hD₀ := levelSum_power_ne_zero power hc act₀
    rcases law d with zero | ⟨cv, _, hω⟩
    · simp [zero o]
    · choose ω _ hprof using hω
      have split : ∀ o (g : ℝ → ℂ), (∑ L ∈ S, rowProfile B o d L * g L) =
          ω o * ∑ L ∈ S, cv L * g L := by
        intro o g
        rw [hprof o, Finset.mul_sum]
        refine Finset.sum_congr rfl fun L _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [split o₀] at hD₀ ⊢
      rw [split o, split o, split o₀]
      have hω₀ : ω o₀ ≠ 0 := left_ne_zero_of_mul hD₀
      have hcv : (∑ L ∈ S, cv L * ((c * L : ℝ) : ℂ) ^ k) ≠ 0 := right_ne_zero_of_mul hD₀
      field_simp
  · have hz : rowProfile B o d = 0 := by
      by_contra hne
      exact h ⟨o, hne⟩
    simp [hz]

/-- Every active class gives the local factor: `r(d)` is the quotient of the
level sums of any class active at `d`. -/
theorem localFactor_eq_of_active (law : RowProfileLaw B) {k : ℕ}
    (power : ∀ x d, RowActive B x d → rowProfileValue B x d k ≠ 0) {c : ℝ} (hc : 0 < c)
    (u : Fin l → ℂ) {o : Fin l} {d : ℕ} (active : RowActive B o d) :
    localFactor B u c k d =
      (∑ L ∈ Finset.univ.image (rowLevel B), rowProfile B o d L * levelFunction B u L ^ d) /
        ∑ L ∈ Finset.univ.image (rowLevel B), rowProfile B o d L * ((c * L : ℝ) : ℂ) ^ k := by
  rw [levelSum_localFactor law power hc u d o,
    mul_div_cancel_right₀ _ (levelSum_power_ne_zero power hc active)]

/-- The local factor vanishes at a degree where no class is active. -/
theorem localFactor_eq_zero {u : Fin l → ℂ} {c : ℝ} {k d : ℕ} (h : ∀ o, ¬ RowActive B o d) :
    localFactor B u c k d = 0 := by
  unfold localFactor
  split_ifs with hh
  · exact absurd (Classical.choose_spec hh) (h _)
  · rfl

open Classical in
/-- The class sums of `u^d` are `r(d)` times the class sums of the
multiplicities, with `r(d) = localFactor`. -/
theorem classSum_localFactor (law : RowProfileLaw B) {k : ℕ}
    (power : ∀ x d, RowActive B x d → rowProfileValue B x d k ≠ 0) {c : ℝ} (hc : 0 < c)
    (u : Fin l → ℂ) (hu : ∀ x x', rowLevel B x = rowLevel B x' → u x = u x') (d : ℕ) (o : Fin l) :
    (∑ x, if RowsProportional B x o then rowPhase B x ^ d * u x ^ d else 0) =
      localFactor B u c k d * ∑ x, if RowsProportional B x o then
        rowPhase B x ^ d * ((c * rowLevel B x : ℝ) : ℂ) ^ k else 0 := by
  classical
  have hA := classSum_eq_levelSum B o d (fun L => levelFunction B u L ^ d)
  have hD := classSum_eq_levelSum B o d (fun L => ((c * L : ℝ) : ℂ) ^ k)
  simp only [levelFunction_eq B u hu] at hA
  rw [hA, hD]
  exact levelSum_localFactor law power hc u d o

end Profile

section Lift

variable (B : Fin l → Fin r → ℂ) (E : Fin m → Fin l) (E' : Fin n → Fin r)
  (w : Fin l → ℂ) (w' : Fin r → ℂ) (G : GridPresentation (copyTable B E E' w w'))

/-- **The local factor in closed form** (Lemma 20.4): with multiplicities
`(c l_x)^k` and a level-dependent weight `u`, the moments over the colours of
the purified edge, with phases `θ_{ι x} u_x` read on one copy `ι x` of each
colour, are `r(d) = ∑_l c_n(l) u_l^d / F_n(k)` (`localFactor`) times the
moments of the lift on every class. -/
theorem explicit_momentRatio (hr : 0 < r) (hn : 0 < n) (live : ∀ x y, B x y ≠ 0)
    (onto : Function.Surjective E) (onto' : Function.Surjective E')
    (t : Fin l → ℝ) (ht : ∀ x, 0 < t x) (hw : ∀ x, w x = (t x : ℂ))
    (law : RowProfileLaw B) (k : ℕ)
    (power : ∀ x d, RowActive B x d → rowProfileValue B x d k ≠ 0) (c : ℝ) (hc : 0 < c)
    (mult : ∀ x, ((Finset.univ.filter fun i => E i = x).card : ℂ) =
      ((c * rowLevel B x : ℝ) : ℂ) ^ k)
    (u : Fin l → ℂ) (hu : ∀ x x', rowLevel B x = rowLevel B x' → u x = u x') :
    ∀ a s d,
      classMoment (fun x => G.leftCore (Function.surjInv onto x))
          (fun x => G.leftWord (Function.surjInv onto x))
          (fun x => G.leftPhase (Function.surjInv onto x) * u x) a s d =
        localFactor B u c k d * labelMoment G.leftCore G.leftWord G.leftPhase a s d :=
  momentRatio_of_classRatio B E E' w w' G hr hn live onto onto' t ht hw k c mult u
    (localFactor B u c k) (classSum_localFactor law power hc u hu)

/-- `explicit_momentRatio` for a presentation of a table equal to a copy
table. -/
theorem explicit_momentRatio_of_eq {D : Fin m → Fin n → ℂ} (hD : D = copyTable B E E' w w')
    (G : GridPresentation D) (hr : 0 < r) (hn : 0 < n) (live : ∀ x y, B x y ≠ 0)
    (onto : Function.Surjective E) (onto' : Function.Surjective E')
    (t : Fin l → ℝ) (ht : ∀ x, 0 < t x) (hw : ∀ x, w x = (t x : ℂ))
    (law : RowProfileLaw B) (k : ℕ)
    (power : ∀ x d, RowActive B x d → rowProfileValue B x d k ≠ 0) (c : ℝ) (hc : 0 < c)
    (mult : ∀ x, ((Finset.univ.filter fun i => E i = x).card : ℂ) =
      ((c * rowLevel B x : ℝ) : ℂ) ^ k)
    (u : Fin l → ℂ) (hu : ∀ x x', rowLevel B x = rowLevel B x' → u x = u x') :
    ∀ a s d,
      classMoment (fun x => G.leftCore (Function.surjInv onto x))
          (fun x => G.leftWord (Function.surjInv onto x))
          (fun x => G.leftPhase (Function.surjInv onto x) * u x) a s d =
        localFactor B u c k d * labelMoment G.leftCore G.leftWord G.leftPhase a s d := by
  subst hD
  exact explicit_momentRatio B E E' w w' G hr hn live onto onto' t ht hw law k power c hc mult u hu

end Lift

end SymPlGH.Paper.Formula
