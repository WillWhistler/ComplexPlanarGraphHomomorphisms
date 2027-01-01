module

public import SymPlGH.Structure.Lift.Shore

/-!
# The profile law and the chart of one sorted shore

Section 20 on one shore: the class coefficients of the twin phases
are images of one vector at every degree, the multiplicities `(D L_a)^k`
are admissible, and `LeftAmplitudeChart` with torsion
`u^e ξ` and base `b^e` presents the edge (`e = 1`) or the edge with positive
parts raised to the power `e`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure.SortedLift

open PlanarCounting.Statement SymPlGH.GHStatement
open scoped BigOperators ComplexConjugate Classical

namespace Shore

variable {l r : ℕ} (S : Shore l r)

/-- The row phase of a row is its phase over the phase of its representative. -/
theorem rowPhase_eq (x : Fin l) :
    rowPhase S.A x = S.ι (S.ξ x) / S.ι (S.ξ (rowRep S.A x)) := by
  set m := rowRep S.A x
  have ho : S.o x = S.o m := (S.o_eq_iff _ _).mpr (rowsProportional_rowRep _ x)
  have βc : ∀ z, ((S.β z : ℚ) : ℂ) ≠ 0 := fun z => by exact_mod_cast (S.β_pos z).ne'
  have lamC : ∀ z, S.ι (S.lam z) = S.ι (S.ξ z) * (S.β z : ℂ) := fun z => by
    rw [S.lam_eq, map_mul, ι_alg]
  set κ := S.ι (S.lam x) / S.ι (S.lam m)
  have lamne : S.ι (S.lam m) ≠ 0 := by rw [lamC]; exact mul_ne_zero (S.ι_ξ_ne m) (βc m)
  have row : ∀ y, S.A x y = κ * S.A m y := by
    intro y
    have back : κ * S.ι (S.lam m) = S.ι (S.lam x) := div_mul_cancel₀ _ lamne
    rw [S.A_eq_lam x y, S.A_eq_lam m y, ho, ← back]
    ring
  have ratio : rowRatio S.A x m = κ := by
    unfold rowRatio
    simp only [row, mul_assoc, ← Finset.mul_sum]
    have level : (rowLevel S.A m : ℂ) = ∑ y, S.A m y * conj (S.A m y) := by
      unfold rowLevel
      push_cast
      apply Finset.sum_congr rfl
      intro y _
      rw [Complex.mul_conj]
    have pos : (rowLevel S.A m : ℂ) ≠ 0 := by
      rw [rowLevel_eq]
      exact_mod_cast (S.L_pos m).ne'
    rw [← level, mul_div_assoc, div_self pos, mul_one]
  have root : Real.sqrt (rowLevel S.A m / rowLevel S.A x) = (S.β m / S.β x : ℚ) := by
    rw [rowLevel_eq, rowLevel_eq, S.L_eq x, S.L_eq m, ho]
    have hL := S.L_pos (S.o m)
    rw [show ((S.β m ^ 2 * S.L (S.o m) : ℚ) : ℝ) / ((S.β x ^ 2 * S.L (S.o m) : ℚ) : ℝ) =
        (((S.β m / S.β x : ℚ) : ℝ)) ^ 2 by
      push_cast
      field_simp]
    exact Real.sqrt_sq (by exact_mod_cast (div_pos (S.β_pos m) (S.β_pos x)).le)
  unfold rowPhase
  rw [ratio, root]
  simp only [κ, lamC]
  push_cast
  field_simp [S.ι_ξ_ne x, S.ι_ξ_ne m, βc x, βc m]

/-- The field coefficient of level `a` in class `i` at degree `d`. -/
def coefK (i : Fin S.c) (d : ℕ) (a : Fin S.n) : S.F.K :=
  levelMomentCoefficient (Fibre := S.Fibre) (fun _ x => S.levIdx x.val) (fun _ x => S.ξ x.val) i d a

/-- The profile coefficient of a class, degree and level is the sum of the `d`-th powers of the
    phases of its rows at that level. -/
theorem coefK_eq_sum (i : Fin S.c) (d : ℕ) (a : Fin S.n) :
    S.coefK i d a = ∑ x, if S.classIdx x = i ∧ S.levIdx x = a then S.ξ x ^ d else 0 := by
  unfold coefK levelMomentCoefficient
  rw [← Finset.sum_subtype (Finset.univ.filter (fun x => S.classIdx x = i)) (by simp)
    (fun x => if S.levIdx x = a then S.ξ x ^ d else 0), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h1 : S.classIdx x = i <;> by_cases h2 : S.levIdx x = a <;> simp [h1, h2]

/-- The embedded coefficient is the phase power times the row profile. -/
theorem ι_coefK (i : Fin S.c) (d : ℕ) (a : Fin S.n) :
    S.ι (S.coefK i d a) = S.ι (S.ξ (rowRep S.A (S.mem i))) ^ d *
      rowProfile S.A (S.mem i) d (S.value a : ℝ) := by
  rw [coefK_eq_sum, map_sum]
  unfold rowProfile
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  have prop : RowsProportional S.A x (S.mem i) ↔ S.classIdx x = i := by
    rw [← S.classIdx_eq_iff, S.classIdx_mem]
  have lev : rowLevel S.A x = (S.value a : ℝ) ↔ S.levIdx x = a := by
    rw [rowLevel_eq]
    constructor
    · intro h
      exact S.value_injective (by rw [value_levIdx]; exact_mod_cast h)
    · intro h
      rw [← h, value_levIdx]
  simp only [prop, lev]
  by_cases h : S.classIdx x = i ∧ S.levIdx x = a
  · simp only [h, and_self, ite_true, map_pow]
    rw [rowPhase_eq, rowRep_eq_of_proportional (prop.mpr h.1), div_pow, mul_div_cancel₀]
    exact pow_ne_zero _ (S.ι_ξ_ne _)
  · simp only [h, ite_false, map_zero, mul_zero]

/-- In each degree the profile coefficients of all classes are proportional to one vector. -/
theorem coefK_rankOne (d : ℕ) : ∃ vec : Fin S.n → ℂ, ∀ i, ∃ μ : ℂ, ∀ a,
    S.ι (S.coefK i d a) = μ * vec a := by
  rcases S.law d with zero | ⟨vec, _, scal⟩
  · refine ⟨0, fun i => ⟨0, fun a => ?_⟩⟩
    rw [ι_coefK, show rowProfile S.A (S.mem i) d = 0 from zero (S.mem i)]
    simp
  · refine ⟨fun a => vec (S.value a), fun i => ?_⟩
    obtain ⟨ω, _, hω⟩ := scal (S.mem i)
    refine ⟨S.ι (S.ξ (rowRep S.A (S.mem i))) ^ d * ω, fun a => ?_⟩
    rw [ι_coefK, show rowProfile S.A (S.mem i) d = ω • vec from hω]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- The degree `d` is active when some class and level have a nonzero coefficient in degree `d`. -/
def Active (d : ℕ) : Prop := ∃ i a, S.coefK i d a ≠ 0

/-- A chosen class and level with nonzero coefficient in an active degree. -/
def ref (d : ℕ) (h : S.Active d) : Fin S.c × Fin S.n :=
  (Classical.choose h, Classical.choose (Classical.choose_spec h))

/-- The reference of an active degree has a nonzero coefficient. -/
theorem ref_spec (d : ℕ) (h : S.Active d) : S.coefK (S.ref d h).1 d (S.ref d h).2 ≠ 0 :=
  Classical.choose_spec (Classical.choose_spec h)

section Period

variable (H : ℕ)

/-- The coefficient in degree `r` at level `a` of the reference class, or zero if the degree is
    inactive. -/
def p (r : Fin H) (a : Fin S.n) : S.F.K :=
  if h : S.Active r.val then S.coefK (S.ref r.val h).1 r.val a else 0

/-- The ratio of the coefficient of class `i` to that of the reference class in degree `r`, or zero
    if the degree is inactive. -/
def ω (i : Fin S.c) (r : Fin H) : S.F.K :=
  if h : S.Active r.val then
    S.coefK i r.val (S.ref r.val h).2 / S.coefK (S.ref r.val h).1 r.val (S.ref r.val h).2
  else 0

/-- Each profile coefficient of the shore is the class phase weight times the profile entry. -/
theorem coefK_eq (i : Fin S.c) (r : Fin H) (a : Fin S.n) :
    S.coefK i r.val a = S.ω H i r * S.p H r a := by
  unfold ω p
  by_cases h : S.Active r.val
  · simp only [h, dite_true]
    have ne := S.ref_spec r.val h
    rw [div_mul_eq_mul_div, eq_div_iff ne]
    apply S.ι.injective
    obtain ⟨vec, hvec⟩ := S.coefK_rankOne r.val
    obtain ⟨μ, hμ⟩ := hvec i
    obtain ⟨μr, hμr⟩ := hvec (S.ref r.val h).1
    simp only [map_mul, hμ, hμr]
    ring
  · simp only [h, dite_false, zero_mul]
    by_contra ne
    exact h ⟨i, a, ne⟩

/-- Coefficients depend on the degree modulo `H`. -/
theorem coefK_mod {H : ℕ} (dvd : S.period ∣ H) (i : Fin S.c) (d : ℕ) (a : Fin S.n) :
    S.coefK i d a = S.coefK i (d % H) a := by
  rw [coefK_eq_sum, coefK_eq_sum]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  conv_lhs => rw [← Nat.mod_add_div d H, pow_add, pow_mul, S.ξ_pow_of_dvd dvd, one_pow, mul_one]

/-! ### Integral levels and the power -/

/-- The product of the denominators of the level values. -/
def den : ℕ := ∏ a, (S.value a).den

/-- The common denominator of the shore's profile is positive. -/
theorem den_pos : 0 < S.den := Finset.prod_pos fun a _ => (S.value a).den_pos

/-- The level value scaled by `den` to a natural number. -/
def natLevel (a : Fin S.n) : ℕ := (S.value a).num.toNat * (S.den / (S.value a).den)

/-- Each natural level is the common denominator times the level value. -/
theorem natLevel_cast (a : Fin S.n) : (S.natLevel a : ℚ) = S.den * S.value a := by
  have dvd : (S.value a).den ∣ S.den := Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
  have numpos : 0 ≤ (S.value a).num := (Rat.num_pos.mpr (S.value_pos a)).le
  unfold natLevel
  rw [Nat.cast_mul, Nat.cast_div dvd (by exact_mod_cast (S.value a).den_ne_zero)]
  have : ((S.value a).num.toNat : ℚ) = ((S.value a).num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg numpos
  rw [this]
  conv_rhs => rw [← Rat.num_div_den (S.value a)]
  field_simp

/-- Natural levels are positive. -/
theorem natLevel_pos (a : Fin S.n) : 0 < S.natLevel a := by
  have : (0 : ℚ) < S.natLevel a := by
    rw [S.natLevel_cast a]
    exact mul_pos (by exact_mod_cast S.den_pos) (S.value_pos a)
  exact_mod_cast this

/-- The power `k` keeps every active profile alive. -/
def PowerOK (k : ℕ) : Prop :=
  ∀ r : Fin H, S.p H r ≠ 0 → ∑ a, S.ι (S.p H r a) * ((S.value a : ℝ) : ℂ) ^ k ≠ 0

/-- The multiplicities `ν_a = (D L_a)^k`. -/
def νAt (k : ℕ) (a : Fin S.n) : ℕ := S.natLevel a ^ k

/-- The level multiplicities are positive. -/
theorem νAt_pos (k : ℕ) (a : Fin S.n) : 0 < S.νAt k a := pow_pos (S.natLevel_pos a) _

/-- An admissible power gives an admissible profile multiplicity. -/
theorem admissible_at (k : ℕ) (hk : S.PowerOK H k) :
    AdmissibleProfileMultiplicity (S.p H) (S.νAt k) := by
  intro r ⟨a, ha⟩
  have active : S.p H r ≠ 0 := fun h => ha (congrFun h a)
  have key := hk r active
  intro h
  apply key
  have h' := congrArg S.ι h
  rw [map_sum, map_zero] at h'
  have expand : ∀ a, S.ι (S.p H r a * (S.νAt k a : S.F.K)) =
      ((S.den : ℂ) ^ k) * (S.ι (S.p H r a) * ((S.value a : ℝ) : ℂ) ^ k) := by
    intro a
    rw [map_mul, map_natCast]
    unfold νAt
    push_cast
    have cast : ((S.natLevel a : ℕ) : ℂ) = (S.den : ℂ) * ((S.value a : ℚ) : ℂ) := by
      exact_mod_cast congrArg (fun z : ℚ => (z : ℂ)) (S.natLevel_cast a)
    rw [cast]
    ring
  simp only [expand, ← Finset.mul_sum] at h'
  exact (mul_eq_zero.mp h').resolve_left (pow_ne_zero _ (by exact_mod_cast S.den_pos.ne'))

/-- The profile values of Theorem 20.2 are the power sums of the profiles. -/
theorem rowProfileValue_eq (x : Fin l) (d k : ℕ) :
    rowProfileValue S.A x d k = ∑ a, rowProfile S.A x d (S.value a : ℝ) * ((S.value a : ℝ) : ℂ) ^ k := by
  unfold rowProfileValue rowProfile
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x' _
  by_cases hx : RowsProportional S.A x' x
  · simp only [hx, ite_true, true_and]
    rw [Finset.sum_eq_single (S.levIdx x')]
    · rw [rowLevel_eq, ← S.value_levIdx x']
      simp
    · intro a _ ha
      have : rowLevel S.A x' ≠ (S.value a : ℝ) := by
        rw [rowLevel_eq, ← S.value_levIdx x']
        exact fun h => ha (S.value_injective (by exact_mod_cast h)).symm
      simp [this]
    · simp
  · simp [hx]

/-- The test `LiftPower` of Lemma 20.5 on this shore gives `PowerOK`. -/
theorem powerOK_of_liftPower (k : ℕ)
    (hk : ∀ x n, RowActive S.A x n → rowProfileValue S.A x n k ≠ 0) : S.PowerOK H k := by
  intro r hr
  have act : S.Active r.val := by
    by_contra h
    apply hr
    funext a
    simp [p, h]
  set c := (S.ref r.val act).1
  have hp : ∀ a, S.p H r a = S.coefK c r.val a := fun a => by simp [p, act, c]
  have ξne := pow_ne_zero r.val (S.ι_ξ_ne (rowRep S.A (S.mem c)))
  have active : RowActive S.A (S.mem c) r.val := by
    intro h0
    apply hr
    funext a
    rw [hp]
    apply S.ι.injective
    rw [S.ι_coefK, h0]
    simp
  have key := hk _ _ active
  rw [S.rowProfileValue_eq] at key
  intro h
  apply key
  have : ∑ a, S.ι (S.p H r a) * ((S.value a : ℝ) : ℂ) ^ k =
      S.ι (S.ξ (rowRep S.A (S.mem c))) ^ r.val *
        ∑ a, rowProfile S.A (S.mem c) r.val (S.value a : ℝ) * ((S.value a : ℝ) : ℂ) ^ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [hp, S.ι_coefK]
    ring
  rw [this] at h
  exact (mul_eq_zero.mp h).resolve_left ξne

/-! ### The chart -/

variable {H} (dvd : S.period ∣ H) (hH : 0 < H) (e : ℕ)

/-- The one-shore chart with torsion `u^e ξ` and base `b^e`. -/
def chart : SymPlGH.TwoSorted.LeftAmplitudeChart S.F l S.n H S.Fibre where
  positive := hH
  colours := S.colours
  level _ x := S.levIdx x.val
  torsion i x := S.alg (S.u i ^ e) * S.ξ x.val
  profile := S.p H
  gauge i d := S.alg (S.u i ^ e) ^ d * S.ω H i ⟨d % H, Nat.mod_lt _ hH⟩
  factor := by
    intro i d a
    have h := S.coefK_eq H i ⟨d % H, Nat.mod_lt _ hH⟩ a
    rw [← S.coefK_mod dvd] at h
    rw [mul_assoc, ← h]
    unfold coefK levelMomentCoefficient
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> simp [mul_pow]

/-- The amplitude of a colour in the chart at base `b^e`. -/
theorem chart_amplitude (x : Fin l) :
    amplitudeWithLevel (S.chart dvd hH e).level (S.chart dvd hH e).torsion
        (fun a => S.alg (S.b a ^ e)) (S.colours x).1 (S.colours x).2 =
      S.ξ x * S.alg (S.β x ^ e) := by
  change S.alg (S.u (S.classIdx x) ^ e) * S.ξ x * S.alg (S.b (S.levIdx x) ^ e) = _
  rw [S.u_classIdx, S.b_levIdx, S.β_split]
  simp only [alg, map_pow, map_mul]
  ring

end Period

end Shore

end SymPlGH.Structure.SortedLift

end
