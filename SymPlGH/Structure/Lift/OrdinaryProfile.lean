module

public import SymPlGH.Structure.Lift.OrdinaryData

/-!
# The profile law and the multiplicities of the ordinary lift

Section 20 in ordinary mode. The level coefficients of the twin
phases in each class are images of one vector at every residue (test);
the power `k` makes every active profile nonzero at the integral levels
`ν_a = (D L_a)^k`, with `D` a common denominator. With the rational bases of
`OrdinaryData` this is the record `CanonicalAmplitudeLiftData` of the
ordinary forward step (`m1Lift`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure.OrdinaryLift

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly
open scoped BigOperators ComplexConjugate Classical

variable {q : ℕ}

namespace Input

variable (I : Input q)

/-! ### Level indices -/

/-- The distinct rational levels. -/
def levels : Finset ℚ := Finset.univ.image I.L

/-- The number of distinct levels. -/
def n : ℕ := I.levels.card

/-- The index of the level of a row. -/
def levIdx (x : Fin q) : Fin I.n :=
  I.levels.equivFin ⟨I.L x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩

/-- The level value of an index. -/
def value (a : Fin I.n) : ℚ := (I.levels.equivFin.symm a).1

/-- The level value at the level index of a colour is the level of that colour. -/
theorem value_levIdx (x : Fin q) : I.value (I.levIdx x) = I.L x := by
  simp [value, levIdx]

/-- Distinct level indices have distinct level values. -/
theorem value_injective : Function.Injective I.value := fun _ _ h =>
  I.levels.equivFin.symm.injective (Subtype.ext h)

/-- Every level value is the level of some colour. -/
theorem exists_row (a : Fin I.n) : ∃ z, I.L z = I.value a := by
  have := (I.levels.equivFin.symm a).2
  obtain ⟨z, _, hz⟩ := Finset.mem_image.mp this
  exact ⟨z, hz⟩

/-- A row at the level of an index. -/
def row (a : Fin I.n) : Fin q := Classical.choose (I.exists_row a)

/-- The level of the row of a level index is that level's value. -/
theorem L_row (a : Fin I.n) : I.L (I.row a) = I.value a := Classical.choose_spec (I.exists_row a)

/-- Every level value is positive. -/
theorem value_pos (a : Fin I.n) : 0 < I.value a := by
  rw [← I.L_row a]
  exact I.L_pos _

/-! ### Bases and class factors depend only on level and class -/

/-- The square of a scale factor is the ratio of the row lengths. -/
theorem β_sq (x : Fin q) : I.β x ^ 2 = I.L x / I.L (I.o x) := by
  rw [I.L_eq x, mul_div_assoc, div_self (I.L_pos _).ne', mul_one]

/-- Colours with equal row lengths and representatives have equal scale factors. -/
theorem β_eq_of {x x' : Fin q} (hL : I.L x = I.L x') (ho : I.o x = I.o x') : I.β x = I.β x' :=
  (pow_left_inj₀ (I.β_pos x).le (I.β_pos x').le two_ne_zero).mp (by rw [β_sq, β_sq, hL, ho])

/-- Colours with the same level have the same base. -/
theorem base_eq_of {z z' : Fin q} (h : I.L z = I.L z') : I.base z = I.base z' := by
  unfold base
  congr 1
  apply I.β_eq_of
  · rw [I.atLevel_L, I.atLevel_L, h]
  · rw [I.o_eq_of_class (I.atLevel_class z), I.o_eq_of_class (I.atLevel_class z')]

/-- Colours in the same twin class have the same unit. -/
theorem unit_eq_of {x x' : Fin q} (h : twinClassOf I.M x = twinClassOf I.M x') :
    I.unit x = I.unit x' := by
  unfold unit
  apply I.β_eq_of
  · rw [I.atRef_L, I.atRef_L]
  · rw [I.o_eq_of_class (I.atRef_class x), I.o_eq_of_class (I.atRef_class x'), I.o_eq_of_class h]

/-- The rational base of a level index. -/
def b (a : Fin I.n) : ℚ := I.base (I.row a)

/-- The base at the level index of a colour is the base of that colour. -/
theorem b_levIdx (x : Fin q) : I.b (I.levIdx x) = I.base x :=
  I.base_eq_of (by rw [L_row, value_levIdx])

/-- An index set for the twin classes of the interaction. -/
abbrev Cl := Fin (Fintype.card (TwinClass I.M))

/-- A member of a class index. -/
def mem (c : I.Cl) : Fin q := twinRepresentative I.M ((twinClassEquivFin I.M).symm c)

/-- The chosen member of a twin class has that class as index. -/
theorem mem_index (c : I.Cl) : twinClassIndex I.M (I.mem c) = c := by
  simp [mem, twinClassIndex, twinClassOf_representative]

/-- Colours with the same twin class index have the same twin class. -/
theorem class_eq_of_index {x x' : Fin q} (h : twinClassIndex I.M x = twinClassIndex I.M x') :
    twinClassOf I.M x = twinClassOf I.M x' :=
  (twinClassEquivFin I.M).injective h

/-- The rational class factor of a class index. -/
def u (c : I.Cl) : ℚ := I.unit (I.mem c)

/-- The class unit of a colour's twin class is the colour's unit. -/
theorem u_index (x : Fin q) : I.u (twinClassIndex I.M x) = I.unit x :=
  I.unit_eq_of (I.class_eq_of_index (I.mem_index _))

/-! ### The profile law in the field -/

/-- The phase of `rowPhase` is the quotient of twin phases. -/
theorem rowPhase_eq (x : Fin q) :
    rowPhase I.A x = I.ι (I.ξ x) / I.ι (I.ξ (rowRep I.A x)) := by
  set m := rowRep I.A x
  have hcls : twinClassOf I.M x = twinClassOf I.M m :=
    (I.rowsProportional_iff_class x m).mp (rowsProportional_rowRep _ x)
  have ho : I.o x = I.o m := I.o_eq_of_class hcls
  have ξne : ∀ z, I.ι (I.ξ z) ≠ 0 := fun z h => by
    obtain ⟨k, hk, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp (I.ξ_torsion z)
    have := congrArg (· ^ k) h
    simp only [← map_pow, hp, map_one, zero_pow hk.ne'] at this
    exact one_ne_zero this
  have βc : ∀ z, ((I.β z : ℚ) : ℂ) ≠ 0 := fun z => by exact_mod_cast (I.β_pos z).ne'
  have lamC : ∀ z, I.ι (I.lam z) = I.ι (I.ξ z) * (I.β z : ℂ) := fun z => by
    rw [I.lam_eq, map_mul, map_ratCast]
  -- the two rows are proportional with ratio `κ`
  set κ := I.ι (I.lam x) / I.ι (I.lam m)
  have lamne : I.ι (I.lam m) ≠ 0 := by rw [lamC]; exact mul_ne_zero (ξne m) (βc m)
  have row : ∀ y, I.A x y = κ * I.A m y := by
    intro y
    have back : κ * I.ι (I.lam m) = I.ι (I.lam x) := div_mul_cancel₀ _ lamne
    rw [I.A_eq_lam x y, I.A_eq_lam m y, ho, ← back]
    ring
  have ratio : rowRatio I.A x m = κ := by
    unfold rowRatio
    simp only [row, mul_assoc, ← Finset.mul_sum]
    have level : (rowLevel I.A m : ℂ) = ∑ y, I.A m y * conj (I.A m y) := by
      unfold rowLevel
      push_cast
      apply Finset.sum_congr rfl
      intro y _
      rw [Complex.mul_conj]
    have pos : (rowLevel I.A m : ℂ) ≠ 0 := by
      rw [rowLevel_eq]
      exact_mod_cast (I.L_pos m).ne'
    rw [← level, mul_div_assoc, div_self pos, mul_one]
  have root : Real.sqrt (rowLevel I.A m / rowLevel I.A x) = (I.β m / I.β x : ℚ) := by
    rw [rowLevel_eq, rowLevel_eq, I.L_eq x, I.L_eq m, ho]
    have hL := I.L_pos (I.o m)
    rw [show ((I.β m ^ 2 * I.L (I.o m) : ℚ) : ℝ) / ((I.β x ^ 2 * I.L (I.o m) : ℚ) : ℝ) =
        (((I.β m / I.β x : ℚ) : ℝ)) ^ 2 by
      push_cast
      field_simp]
    exact Real.sqrt_sq (by exact_mod_cast (div_pos (I.β_pos m) (I.β_pos x)).le)
  unfold rowPhase
  rw [ratio, root]
  simp only [κ, lamC]
  push_cast
  field_simp [ξne x, ξne m, βc x, βc m]

/-- The field coefficient of level `a` in class `c` at degree `r`. -/
def coefK (c : I.Cl) (r : ℕ) (a : Fin I.n) : I.P.field.K :=
  levelMomentCoefficient (fun c (x : TwinFiber I.M c) => I.levIdx x.val)
    (fun c (x : TwinFiber I.M c) => I.ξ x.val) c r a

/-- The image of a class coefficient is the profile of Theorem 20.2 up to the
phase of the class representative. -/
theorem ι_coefK (c : I.Cl) (r : ℕ) (a : Fin I.n) :
    I.ι (I.coefK c r a) = I.ι (I.ξ (rowRep I.A (I.mem c))) ^ r *
      rowProfile I.A (I.mem c) r (I.value a : ℝ) := by
  unfold coefK levelMomentCoefficient rowProfile
  rw [map_sum, Finset.mul_sum]
  change ∑ x : {i // twinClassIndex I.M i = c},
      I.ι (if I.levIdx x.val = a then I.ξ x.val ^ r else 0) = _
  -- reindex the fibre sum as a sum over all rows
  rw [← Finset.sum_subtype (Finset.univ.filter (fun x => twinClassIndex I.M x = c))
    (by simp) (fun x => I.ι (if I.levIdx x = a then I.ξ x ^ r else 0))]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  have prop : RowsProportional I.A x (I.mem c) ↔ twinClassIndex I.M x = c := by
    rw [I.rowsProportional_iff_class]
    constructor
    · intro h
      rw [← I.mem_index c]
      exact congrArg (twinClassEquivFin I.M) h
    · intro h
      exact I.class_eq_of_index (h.trans (I.mem_index c).symm)
  have lev : rowLevel I.A x = (I.value a : ℝ) ↔ I.levIdx x = a := by
    rw [rowLevel_eq]
    constructor
    · intro h
      exact I.value_injective (by rw [value_levIdx]; exact_mod_cast h)
    · intro h
      rw [← h, value_levIdx]
  by_cases hc : twinClassIndex I.M x = c
  · have rep : rowRep I.A x = rowRep I.A (I.mem c) := rowRep_eq_of_proportional (prop.mpr hc)
    simp only [hc, ite_true, prop.mpr hc, true_and, lev]
    by_cases ha : I.levIdx x = a
    · simp only [ha, ite_true, map_pow]
      rw [rowPhase_eq, rep, div_pow, mul_div_cancel₀]
      have ξne : I.ι (I.ξ (rowRep I.A (I.mem c))) ≠ 0 := fun h => by
        obtain ⟨k, hk, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp (I.ξ_torsion (rowRep I.A (I.mem c)))
        have := congrArg (· ^ k) h
        simp only [← map_pow, hp, map_one, zero_pow hk.ne'] at this
        exact one_ne_zero this
      exact pow_ne_zero _ ξne
    · simp [ha]
  · have : ¬ RowsProportional I.A x (I.mem c) := fun h => hc (prop.mp h)
    simp [hc, this]

/-- The test of Theorem 20.2 in the field: at each degree all class
coefficient vectors are multiples of one vector. -/
theorem coefK_rankOne (r : ℕ) : ∃ vec : Fin I.n → ℂ, ∀ c, ∃ μ : ℂ, ∀ a,
    I.ι (I.coefK c r a) = μ * vec a := by
  rcases I.pass.1 r with zero | ⟨vec, _, scal⟩
  · refine ⟨0, fun c => ⟨0, fun a => ?_⟩⟩
    rw [ι_coefK, show rowProfile I.A (I.mem c) r = 0 from zero (I.mem c)]
    simp
  · refine ⟨fun a => vec (I.value a), fun c => ?_⟩
    obtain ⟨ω, _, hω⟩ := scal (I.mem c)
    refine ⟨I.ι (I.ξ (rowRep I.A (I.mem c))) ^ r * ω, fun a => ?_⟩
    rw [ι_coefK, show rowProfile I.A (I.mem c) r = ω • vec from hω]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-! ### The profile and the gauges in the field -/

/-- Whether some class coefficient is nonzero at degree `r`. -/
def Active (r : ℕ) : Prop := ∃ c a, I.coefK c r a ≠ 0

/-- A reference class and level at an active degree. -/
def ref (r : ℕ) (h : I.Active r) : I.Cl × Fin I.n :=
  (Classical.choose h, Classical.choose (Classical.choose_spec h))

/-- The reference of an active degree has a nonzero coefficient. -/
theorem ref_spec (r : ℕ) (h : I.Active r) :
    I.coefK (I.ref r h).1 r (I.ref r h).2 ≠ 0 :=
  Classical.choose_spec (Classical.choose_spec h)

/-- The profile `p r a`, the coefficient vector of the reference class. -/
def p (r : Fin I.h) (a : Fin I.n) : I.P.field.K :=
  if h : I.Active r.val then I.coefK (I.ref r.val h).1 r.val a else 0

/-- The gauge `ω c r` of Theorem 20.2. -/
def ω (c : I.Cl) (r : Fin I.h) : I.P.field.K :=
  if h : I.Active r.val then
    I.coefK c r.val (I.ref r.val h).2 / I.coefK (I.ref r.val h).1 r.val (I.ref r.val h).2
  else 0

/-- Each profile coefficient is the class phase weight times the profile entry. -/
theorem coefK_eq (c : I.Cl) (r : Fin I.h) (a : Fin I.n) :
    I.coefK c r.val a = I.ω c r * I.p r a := by
  unfold ω p
  by_cases h : I.Active r.val
  · simp only [h, dite_true]
    have ne := I.ref_spec r.val h
    rw [div_mul_eq_mul_div, eq_div_iff ne]
    apply I.ι.injective
    obtain ⟨vec, hvec⟩ := I.coefK_rankOne r.val
    obtain ⟨μ, hμ⟩ := hvec c
    obtain ⟨μr, hμr⟩ := hvec (I.ref r.val h).1
    simp only [map_mul, hμ, hμr]
    ring
  · simp only [h, dite_false, zero_mul]
    by_contra ne
    exact h ⟨c, a, ne⟩

/-! ### Integral levels and the power -/

/-- A common denominator of the levels. -/
def den : ℕ := ∏ a, (I.value a).den

/-- The common denominator of the profile is positive. -/
theorem den_pos : 0 < I.den := Finset.prod_pos fun a _ => (I.value a).den_pos

/-- The positive integral level `D L_a`. -/
def natLevel (a : Fin I.n) : ℕ := (I.value a).num.toNat * (I.den / (I.value a).den)

/-- Each natural level is the common denominator times the level value. -/
theorem natLevel_cast (a : Fin I.n) : (I.natLevel a : ℚ) = I.den * I.value a := by
  have dvd : (I.value a).den ∣ I.den := Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
  have numpos : 0 ≤ (I.value a).num := (Rat.num_pos.mpr (I.value_pos a)).le
  unfold natLevel
  rw [Nat.cast_mul, Nat.cast_div dvd (by exact_mod_cast (I.value a).den_ne_zero)]
  have : ((I.value a).num.toNat : ℚ) = ((I.value a).num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg numpos
  rw [this]
  conv_rhs => rw [← Rat.num_div_den (I.value a)]
  field_simp

/-- Natural levels are positive. -/
theorem natLevel_pos (a : Fin I.n) : 0 < I.natLevel a := by
  have h := I.natLevel_cast a
  have : (0 : ℚ) < I.natLevel a := by
    rw [h]
    exact mul_pos (by exact_mod_cast I.den_pos) (I.value_pos a)
  exact_mod_cast this

/-- The profile values of Theorem 20.2 are the power sums of the profiles. -/
theorem rowProfileValue_eq (x : Fin q) (d k : ℕ) :
    rowProfileValue I.A x d k =
      ∑ a, rowProfile I.A x d (I.value a : ℝ) * ((I.value a : ℝ) : ℂ) ^ k := by
  unfold rowProfileValue rowProfile
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x' _
  by_cases hx : RowsProportional I.A x' x
  · simp only [hx, ite_true, true_and]
    rw [Finset.sum_eq_single (I.levIdx x')]
    · rw [rowLevel_eq, ← I.value_levIdx x']
      simp
    · intro a _ ha
      have : rowLevel I.A x' ≠ (I.value a : ℝ) := by
        rw [rowLevel_eq, ← I.value_levIdx x']
        exact fun h => ha (I.value_injective (by exact_mod_cast h)).symm
      simp [this]
    · simp
  · simp [hx]

/-- Lemma 20.5: at the power `k` of the input every active profile survives. -/
theorem powerOK : ∀ r : Fin I.h, I.p r ≠ 0 →
    ∑ a, I.ι (I.p r a) * ((I.value a : ℝ) : ℂ) ^ I.k ≠ 0 := by
  intro r hr
  have act : I.Active r.val := by
    by_contra h
    apply hr
    funext a
    simp [p, h]
  set c := (I.ref r.val act).1
  have hp : ∀ a, I.p r a = I.coefK c r.val a := fun a => by simp [p, act, c]
  have ξne : I.ι (I.ξ (rowRep I.A (I.mem c))) ^ r.val ≠ 0 := by
    refine pow_ne_zero _ fun h => ?_
    obtain ⟨k, hk, hpk⟩ := isOfFinOrder_iff_pow_eq_one.mp (I.ξ_torsion (rowRep I.A (I.mem c)))
    have := congrArg (· ^ k) h
    simp only [← map_pow, hpk, map_one, zero_pow hk.ne'] at this
    exact one_ne_zero this
  have active : RowActive I.A (I.mem c) r.val := by
    intro h0
    apply hr
    funext a
    rw [hp]
    apply I.ι.injective
    rw [I.ι_coefK, h0]
    simp
  have key : rowProfileValue I.A (I.mem c) r.val I.k ≠ 0 := I.power.2.1 _ _ active
  rw [I.rowProfileValue_eq] at key
  intro h
  apply key
  have : ∑ a, I.ι (I.p r a) * ((I.value a : ℝ) : ℂ) ^ I.k =
      I.ι (I.ξ (rowRep I.A (I.mem c))) ^ r.val *
        ∑ a, rowProfile I.A (I.mem c) r.val (I.value a : ℝ) * ((I.value a : ℝ) : ℂ) ^ I.k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [hp, I.ι_coefK]
    ring
  rw [this] at h
  exact (mul_eq_zero.mp h).resolve_left ξne

/-- The multiplicities `ν_a = (D L_a)^k`. -/
def ν (a : Fin I.n) : ℕ := I.natLevel a ^ I.k

/-- The level multiplicities are positive. -/
theorem ν_pos (a : Fin I.n) : 0 < I.ν a := pow_pos (I.natLevel_pos a) _

/-- The profile and multiplicities of the ordinary lift are admissible. -/
theorem admissible : AdmissibleProfileMultiplicity I.p I.ν := by
  intro r ⟨a, ha⟩
  have active : I.p r ≠ 0 := fun h => ha (congrFun h a)
  have key := I.powerOK r active
  intro h
  apply key
  have h' := congrArg I.ι h
  rw [map_sum, map_zero] at h'
  have expand : ∀ a, I.ι (I.p r a * (I.ν a : I.P.field.K)) =
      ((I.den : ℂ) ^ I.k) * (I.ι (I.p r a) * ((I.value a : ℝ) : ℂ) ^ I.k) := by
    intro a
    rw [map_mul, map_natCast]
    unfold ν
    push_cast
    have := I.natLevel_cast a
    have cast : ((I.natLevel a : ℕ) : ℂ) = (I.den : ℂ) * ((I.value a : ℚ) : ℂ) := by
      exact_mod_cast congrArg (fun z : ℚ => (z : ℂ)) this
    rw [cast]
    ring
  simp only [expand, ← Finset.mul_sum] at h'
  exact (mul_eq_zero.mp h').resolve_left (pow_ne_zero _ (by exact_mod_cast I.den_pos.ne'))

end Input

end SymPlGH.Structure.OrdinaryLift

end
