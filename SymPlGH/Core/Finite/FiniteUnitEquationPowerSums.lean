module

public import Mathlib

/-!
# Finiteness interfaces for power sums and unit equations

The Evertse–Schlickewei–Schmidt input used by the GH field-closure and
raw-type arguments is finiteness of nondegenerate solutions to a unit
equation.  This file isolates the elementary consequence shared by both
arguments: finiteness of the normalized power-sum tuples forces all
ratios of their bases to have finite multiplicative order.
-/

@[expose] public section

namespace SymPlGH
namespace UnitEquation

variable {ι K : Type*} [Fintype ι] [Field K]

/-- The power sum of a finite family of field elements. -/
def powerSum (a : ι → K) (m : ℕ) : K := ∑ i, a i ^ m

/-- Its normalized summands, defined when the power sum is nonzero. -/
def normalizedPower (a : ι → K) (m : ℕ) (i : ι) : K :=
  a i ^ m / powerSum a m

/-- No nonempty subsum of the coordinates vanishes.  With total sum one,
this is the nondegeneracy condition in the unit-equation theorem. -/
def Nondegenerate (x : ι → K) : Prop :=
  ∀ s : Finset ι, s.Nonempty → (∑ i ∈ s, x i) ≠ 0

/-- The exact set of nondegenerate unit-equation solutions needed by the
two GH arguments.  Evertse–Schlickewei–Schmidt proves this set is finite
when `H` is finitely generated and the field has characteristic zero. -/
def nondegenerateSolutions (H : Subgroup Kˣ) : Set (ι → K) :=
  {x | (∀ i, ∃ u ∈ H, (u : K) = x i) ∧
    (∑ i, x i) = 1 ∧ Nondegenerate x}

/-- Positive exponents for which every nonempty subsum of the power
family is nonzero.  Simultaneous phase approximation makes this set
infinite over `ℂ` for nonzero bases. -/
def goodExponents (a : ι → K) : Set ℕ :=
  {m | 0 < m ∧ ∀ s : Finset ι, s.Nonempty →
    (∑ i ∈ s, a i ^ m) ≠ 0}

/-- Simultaneous phase recurrence: a finite family of nonzero complex
bases has infinitely many positive powers for which every summand has
positive real part, hence no nonempty subsum vanishes. -/
theorem goodExponents_infinite_complex (a : ι → ℂˣ) :
    (goodExponents (fun i => (a i : ℂ))).Infinite := by
  let phase : ι → Circle := fun i => Circle.exp (Complex.arg (a i : ℂ))
  let U : Set (ι → Circle) :=
    {x | ∀ i, 0 < ((x i : Circle) : ℂ).re}
  have hUopen : IsOpen U := by
    have hUeq : U = ⋂ i, {x : ι → Circle | 0 < ((x i : Circle) : ℂ).re} := by
      ext x
      simp [U]
    rw [hUeq]
    apply isOpen_iInter_of_finite
    intro i
    have hcont : Continuous (fun x : ι → Circle => ((x i : Circle) : ℂ).re) :=
      Complex.continuous_re.comp
        (continuous_subtypeVal.comp (continuous_apply i))
    change IsOpen ((fun x : ι → Circle => ((x i : Circle) : ℂ).re) ⁻¹'
      Set.Ioi (0 : ℝ))
    exact isOpen_Ioi.preimage hcont
  have hUone : (1 : ι → Circle) ∈ U := by
    intro i
    simp
  have hfreq : ∃ᶠ m : ℕ in Filter.atTop, phase ^ m ∈ U :=
    (mapClusterPt_iff_frequently.mp (mapClusterPt_one_atTop_pow phase))
      U (hUopen.mem_nhds hUone)
  have hfreq' : ∃ᶠ m : ℕ in Filter.atTop, 0 < m ∧ phase ^ m ∈ U := by
    simpa [and_comm] using hfreq.and_eventually Nat.eventually_pos
  have hinf : {m : ℕ | 0 < m ∧ phase ^ m ∈ U}.Infinite :=
    Nat.frequently_atTop_iff_infinite.mp hfreq'
  apply hinf.mono
  intro m hm
  refine ⟨hm.1, ?_⟩
  have hphase (i : ι) : (‖(a i : ℂ)‖ : ℂ) * (phase i : ℂ) = (a i : ℂ) := by
    change (‖(a i : ℂ)‖ : ℂ) *
      Complex.exp (Complex.arg (a i : ℂ) * Complex.I) = (a i : ℂ)
    exact Complex.norm_mul_exp_arg_mul_I (a i : ℂ)
  have hterm (i : ι) : 0 < ((a i : ℂ) ^ m).re := by
    have hv : 0 < ((phase i : ℂ) ^ m).re := by
      simpa [U, Pi.pow_apply] using hm.2 i
    have hn : 0 < ‖(a i : ℂ)‖ ^ m :=
      pow_pos (norm_pos_iff.mpr (Units.ne_zero (a i))) m
    rw [← hphase i, mul_pow]
    have hrealcoeff : (((‖(a i : ℂ)‖ : ℂ) ^ m).re) = ‖(a i : ℂ)‖ ^ m := by
      rw [← Complex.ofReal_pow]
      exact Complex.ofReal_re _
    have himcoeff : (((‖(a i : ℂ)‖ : ℂ) ^ m).im) = 0 := by
      rw [← Complex.ofReal_pow]
      exact Complex.ofReal_im _
    simpa only [Complex.mul_re, hrealcoeff, himcoeff, zero_mul, sub_zero] using
      mul_pos hn hv
  intro s hs
  have hsum : 0 < (∑ i ∈ s, ((a i : ℂ) ^ m).re : ℝ) :=
    Finset.sum_pos (fun i _ => hterm i) hs
  have hsum' : 0 < (∑ i ∈ s, (a i : ℂ) ^ m).re := by
    simpa using hsum
  exact fun hz => by simp [hz] at hsum'

/-- The ratio of two normalised powers is the `m`-th power of the ratio of the bases. -/
theorem normalizedPower_ratio (a : ι → K) (m : ℕ) (i j : ι)
    (ha : a j ≠ 0) (hp : powerSum a m ≠ 0) :
    normalizedPower a m i / normalizedPower a m j = (a i / a j) ^ m := by
  simp only [normalizedPower, div_pow]
  field_simp

/-- The purely algebraic step after two normalized tuples coincide. -/
theorem ratio_finiteOrder_of_normalizedPower_eq (a : ι → K)
    (m n : ℕ) (hmn : m ≠ n) (i j : ι)
    (hai : a i ≠ 0) (haj : a j ≠ 0) (hpm : powerSum a m ≠ 0)
    (hpn : powerSum a n ≠ 0)
    (heq : normalizedPower a m = normalizedPower a n) :
    IsOfFinOrder (a i / a j) := by
  have hr : (a i / a j) ^ m = (a i / a j) ^ n := by
    rw [← normalizedPower_ratio a m i j haj hpm,
      ← normalizedPower_ratio a n i j haj hpn, heq]
  have hx : a i / a j ≠ 0 := div_ne_zero hai haj
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n - m, by omega, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero m hx)
    calc
      (a i / a j) ^ m * (a i / a j) ^ (n - m) =
          (a i / a j) ^ n := by rw [← pow_add]; congr 1; omega
      _ = (a i / a j) ^ m := hr.symm
      _ = (a i / a j) ^ m * 1 := (mul_one _).symm
  · refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m - n, by omega, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero n hx)
    calc
      (a i / a j) ^ n * (a i / a j) ^ (m - n) =
          (a i / a j) ^ m := by rw [← pow_add]; congr 1; omega
      _ = (a i / a j) ^ n := hr
      _ = (a i / a j) ^ n * 1 := (mul_one _).symm

/-- The common finite-image corollary needed by both GH consumers. -/
theorem ratios_finiteOrder_of_normalizedPowers_finite
    (a : ι → K) (S : Set ℕ) (hS : S.Infinite)
    (hp : ∀ m ∈ S, powerSum a m ≠ 0)
    (hfinite : ((fun m => normalizedPower a m) '' S).Finite)
    (i j : ι) (hai : a i ≠ 0) (haj : a j ≠ 0) :
    IsOfFinOrder (a i / a j) := by
  obtain ⟨m, hm, n, hn, hmn, heq⟩ :=
    hS.exists_ne_map_eq_of_mapsTo (t := (fun m => normalizedPower a m) '' S)
      (fun m hm => ⟨m, hm, rfl⟩) hfinite
  exact ratio_finiteOrder_of_normalizedPower_eq a m n hmn i j hai haj
    (hp m hm) (hp n hn) heq

/-- Membership of a normalized power in the corresponding unit equation.
The supplied group `H` contains the bases and every nonzero power sum. -/
theorem normalizedPower_mem_nondegenerateSolutions
    (H : Subgroup Kˣ) (a : ι → K) (m : ℕ)
    (haH : ∀ i, ∃ u ∈ H, (u : K) = a i)
    (hpH : ∃ u ∈ H, (u : K) = powerSum a m)
    (hp : powerSum a m ≠ 0)
    (hnd : ∀ s : Finset ι, s.Nonempty →
      (∑ i ∈ s, a i ^ m) ≠ 0) :
    normalizedPower a m ∈ nondegenerateSolutions H := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    obtain ⟨u, hu, hui⟩ := haH i
    obtain ⟨v, hv, hvp⟩ := hpH
    refine ⟨u ^ m / v, H.div_mem (H.pow_mem hu m) hv, ?_⟩
    simp [normalizedPower, ← hui, ← hvp]
  · change (∑ i, a i ^ m / powerSum a m) = 1
    rw [← Finset.sum_div]
    exact div_self hp
  · intro s hs
    simp only [normalizedPower, ← Finset.sum_div]
    exact div_ne_zero (hnd s hs) hp

/-- A finite unit-equation solution set supplies the finite-image premise
of the elementary power-sum argument. -/
theorem ratios_finiteOrder_of_unitEquation_finite
    (H : Subgroup Kˣ) (a : ι → K) (S : Set ℕ)
    (hS : S.Infinite)
    (hfinite : (nondegenerateSolutions H : Set (ι → K)).Finite)
    (haH : ∀ i, ∃ u ∈ H, (u : K) = a i)
    (hpH : ∀ m ∈ S, ∃ u ∈ H, (u : K) = powerSum a m)
    (hp : ∀ m ∈ S, powerSum a m ≠ 0)
    (hnd : ∀ m ∈ S, ∀ s : Finset ι, s.Nonempty →
      (∑ i ∈ s, a i ^ m) ≠ 0)
    (i j : ι) (hai : a i ≠ 0) (haj : a j ≠ 0) :
    IsOfFinOrder (a i / a j) := by
  apply ratios_finiteOrder_of_normalizedPowers_finite a S hS hp
    (hfinite.subset ?_) i j hai haj
  rintro x ⟨m, hm, rfl⟩
  exact normalizedPower_mem_nondegenerateSolutions H a m haH
    (hpH m hm) (hp m hm) (hnd m hm)

/-- The finitely generated group generated by a value group and the
finitely many bases of a power sum. -/
def powerSumGroup (G : Subgroup Kˣ) (a : ι → Kˣ) : Subgroup Kˣ :=
  G ⊔ Subgroup.closure (Set.range a)

/-- The power sum group is finitely generated. -/
theorem powerSumGroup_fg (G : Subgroup Kˣ) (a : ι → Kˣ)
    (hG : G.FG) : (powerSumGroup G a).FG := by
  apply hG.sup
  apply (Subgroup.fg_iff _).mpr
  exact ⟨Set.range a, rfl, Set.finite_range a⟩

omit [Fintype ι] in
/-- The bases lie in the power sum group. -/
theorem base_mem_powerSumGroup (G : Subgroup Kˣ) (a : ι → Kˣ) (i : ι) :
    a i ∈ powerSumGroup G a := by
  exact (show Subgroup.closure (Set.range a) ≤ powerSumGroup G a from le_sup_right)
    (Subgroup.subset_closure ⟨i, rfl⟩)

omit [Fintype ι] in
/-- The power sum values lie in the power sum group. -/
theorem value_mem_powerSumGroup (G : Subgroup Kˣ) (a : ι → Kˣ)
    {v : Kˣ} (hv : v ∈ G) : v ∈ powerSumGroup G a :=
  (show G ≤ powerSumGroup G a from le_sup_left) hv

/-- The two consumers need only this coordinatewise, fixed-arity
consequence of Evertse–Schlickewei–Schmidt, rather than its bound or
its general subgroup-of-a-product formulation. -/
theorem ratios_finiteOrder_of_coordinateUnitEquation
    (G : Subgroup Kˣ) (hG : G.FG)
    (hESS : ∀ H : Subgroup Kˣ, H.FG →
      (nondegenerateSolutions (ι := ι) H).Finite)
    (a : ι → Kˣ) (S : Set ℕ) (hS : S.Infinite)
    (hpG : ∀ m ∈ S, ∃ u ∈ G,
      (u : K) = powerSum (fun i => (a i : K)) m)
    (hp : ∀ m ∈ S, powerSum (fun i => (a i : K)) m ≠ 0)
    (hnd : ∀ m ∈ S, ∀ s : Finset ι, s.Nonempty →
      (∑ i ∈ s, (a i : K) ^ m) ≠ 0)
    (i j : ι) :
    IsOfFinOrder ((a i : K) / (a j : K)) := by
  let H := powerSumGroup G a
  apply ratios_finiteOrder_of_unitEquation_finite H
    (fun i => (a i : K)) S hS (hESS H (powerSumGroup_fg G a hG))
  · intro k
    exact ⟨a k, base_mem_powerSumGroup G a k, rfl⟩
  · intro m hm
    obtain ⟨u, hu, hval⟩ := hpG m hm
    exact ⟨u, value_mem_powerSumGroup G a hu, hval⟩
  · exact hp
  · exact hnd
  · exact Units.ne_zero (a i)
  · exact Units.ne_zero (a j)

/-- The precise power-sum form, conditional on the two
arithmetic ingredients: unit-equation finiteness and infinitely many
simultaneously noncancelling powers.  Zero power sums are allowed in
the value-group premise. -/
theorem polya_powerSum_ratios_finiteOrder
    (G : Subgroup Kˣ) (hG : G.FG)
    (hESS : ∀ H : Subgroup Kˣ, H.FG →
      (nondegenerateSolutions (ι := ι) H).Finite)
    (a : ι → Kˣ)
    (hgood : (goodExponents (fun i => (a i : K))).Infinite)
    (hvalues : ∀ m : ℕ, 0 < m →
      (∃ u ∈ G, (u : K) = powerSum (fun i => (a i : K)) m) ∨
        powerSum (fun i => (a i : K)) m = 0)
    (i j : ι) :
    IsOfFinOrder ((a i : K) / (a j : K)) := by
  let S := goodExponents (fun i => (a i : K))
  have hp : ∀ m ∈ S, powerSum (fun i => (a i : K)) m ≠ 0 := by
    intro m hm
    have hh := hm.2 Finset.univ ⟨i, Finset.mem_univ i⟩
    simpa [powerSum] using hh
  have hpG : ∀ m ∈ S, ∃ u ∈ G,
      (u : K) = powerSum (fun i => (a i : K)) m := by
    intro m hm
    rcases hvalues m hm.1 with h | h
    · exact h
    · exact (hp m hm h).elim
  exact ratios_finiteOrder_of_coordinateUnitEquation G hG hESS a S
    hgood hpG hp (fun m hm => hm.2) i j

end UnitEquation
end SymPlGH
