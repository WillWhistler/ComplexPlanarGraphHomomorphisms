module

public import SymPlGH.Paper.Formula.MomentsExplicit

/-!
# The local factor as an exponential polynomial

For Theorem 4.1. The local factor `R(d) = ∑_l c_n(l) u_l^d / F_n(k)`
depends on `d` through the residue `n = d mod h` of a common period `h` of
the row phases and through the powers `u_l^d`. Filtering the residue with
an `h`-th root of unity `ζ`,

  `[d ≡ n mod h] = (1/h) ∑_{j < h} (ζ^j)^d (ζ^j)^{-n}`,

writes it as an exponential polynomial `R(d) = ∑_i a_i β_i^d` with finitely
many constants `a_i`, `β_i` (`localFactor_expPoly`). If the table, the
weight `u` and the constant `c` of the multiplicities are algebraic, so are
all `a_i` and `β_i`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open SymPlGH.Structure SymPlGH.Paper.Formula
open scoped BigOperators ComplexConjugate

/-! ### Algebraic complex numbers -/

/-- The algebraic numbers in `ℂ`, as a subfield over `ℚ`. -/
abbrev algNumbers : IntermediateField ℚ ℂ := algebraicClosure ℚ ℂ

theorem mem_algNumbers {z : ℂ} : z ∈ algNumbers ↔ IsAlgebraic ℚ z := mem_algebraicClosure_iff

theorem torsion_mem_algNumbers {z : ℂ} (h : IsOfFinOrder z) : z ∈ algNumbers := by
  obtain ⟨k, hk, hz⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  exact mem_algNumbers.mpr (IsAlgebraic.of_pow hk (by rw [hz]; exact isAlgebraic_one))

theorem conj_mem_algNumbers {z : ℂ} (h : z ∈ algNumbers) : conj z ∈ algNumbers :=
  mem_algNumbers.mpr ((mem_algNumbers.mp h).algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom)

theorem normSq_mem_algNumbers {z : ℂ} (h : z ∈ algNumbers) :
    ((Complex.normSq z : ℝ) : ℂ) ∈ algNumbers := by
  rw [← Complex.mul_conj]
  exact mul_mem h (conj_mem_algNumbers h)

/-! ### Periodicity and the root-of-unity filter -/

theorem pow_eq_pow_mod_period {z : ℂ} {h : ℕ} (hz : z ^ h = 1) (d : ℕ) : z ^ d = z ^ (d % h) := by
  conv_lhs => rw [← Nat.mod_add_div d h]
  rw [pow_add, pow_mul, hz, one_pow, mul_one]

variable {l r : ℕ} (B : Fin l → Fin r → ℂ)

/-- The profiles depend on the degree only through its residue modulo a
common period of the row phases. -/
theorem rowProfile_mod {h : ℕ} (hh : ∀ x, rowPhase B x ^ h = 1) (o : Fin l) (d : ℕ) :
    rowProfile B o d = rowProfile B o (d % h) := by
  classical
  funext L
  unfold rowProfile
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · exact pow_eq_pow_mod_period (hh x) d
  · rfl

/-- **The root-of-unity filter.** For a primitive `h`-th root of unity `ζ`
and `n < h`, `∑_{j < h} (ζ^j)^d ((ζ^j)^n)⁻¹` is `h` when `d ≡ n mod h` and
zero otherwise. -/
theorem root_filter {h : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ h) (d : ℕ) {n : ℕ} (hn : n < h) :
    (∑ j : Fin h, (ζ ^ (j : ℕ)) ^ d * ((ζ ^ (j : ℕ)) ^ n)⁻¹) = if d % h = n then
        (h : ℂ) else 0 := by
  have hz : ζ ≠ 0 := hζ.ne_zero (by omega)
  set w := ζ ^ d * (ζ ^ n)⁻¹ with hw
  have term : ∀ j : ℕ, (ζ ^ j) ^ d * ((ζ ^ j) ^ n)⁻¹ = w ^ j := by
    intro j
    rw [hw, mul_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm j d,
      mul_comm j n]
  simp only [term]
  rw [Fin.sum_univ_eq_sum_range (fun j => w ^ j) h]
  have hpos : 0 < h := by omega
  have hw1 : w = 1 ↔ d % h = n := by
    rw [hw, mul_inv_eq_one₀ (pow_ne_zero _ hz), pow_eq_pow_mod_period hζ.pow_eq_one d]
    constructor
    · intro e
      have := hζ.pow_inj (Nat.mod_lt d hpos) hn e
      exact this
    · intro e
      rw [e]
  split_ifs with hd
  · rw [hw1.mpr hd]
    simp
  · have hne : w ≠ 1 := fun e => hd (hw1.mp e)
    rw [geom_sum_eq hne]
    have : w ^ h = 1 := by
      rw [hw, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm d h, mul_comm n h, pow_mul,
        pow_mul, hζ.pow_eq_one, one_pow, one_pow, inv_one, mul_one]
    rw [this, sub_self, zero_div]

/-! ### The local factor -/

/-- **The local factor is an exponential polynomial** (for Theorem 4.1). Under
the profile law and the choice of the power, if the row phases are roots of
unity, then `R(d) = ∑_i a_i β_i^d` for every degree `d`, with finitely many
constants `a_i, β_i`. They are algebraic when the table, the weight `u` and
the constant `c` are. The bases are `ζ^j u_l`, with `ζ` a root of unity of
the period of the phases and `u_l` the weight at the level `l`. -/
theorem localFactor_expPoly (law : RowProfileLaw B) {k : ℕ}
    (power : ∀ x d, RowActive B x d → rowProfileValue B x d k ≠ 0) {c : ℝ} (hc : 0 < c)
    (u : Fin l → ℂ) (htor : ∀ x, IsOfFinOrder (rowPhase B x))
    (hB : ∀ x y, IsAlgebraic ℚ (B x y)) (hcalg : IsAlgebraic ℚ (c : ℂ))
    (hu : ∀ x, IsAlgebraic ℚ (u x)) :
    ∃ (ι : Type) (_ : Fintype ι) (a β : ι → ℂ), (∀ i, IsAlgebraic ℚ (a i)) ∧
      (∀ i, IsAlgebraic ℚ (β i)) ∧ ∀ d, localFactor B u c k d = ∑ i, a i * β i ^ d := by
  classical
  -- a common period
  let h : ℕ := ∏ x, orderOf (rowPhase B x)
  have hpos : 0 < h := Finset.prod_pos fun x _ => (htor x).orderOf_pos
  have hh : ∀ x, rowPhase B x ^ h = 1 := fun x =>
    orderOf_dvd_iff_pow_eq_one.mp (Finset.dvd_prod_of_mem _ (Finset.mem_univ x))
  set S := Finset.univ.image (rowLevel B) with hS
  let D : Fin l → ℕ → ℂ := fun o n =>
    ∑ L ∈ S, rowProfile B o n L * ((c * L : ℝ) : ℂ) ^ k
  let coef : ℕ → ℝ → ℂ := fun n L =>
    if hact : ∃ o, RowActive B o n then
      rowProfile B (Classical.choose hact) n L / D (Classical.choose hact) n
    else 0
  let v : ℝ → ℂ := levelFunction B u
  -- the local factor through the residue
  have step : ∀ d, localFactor B u c k d = ∑ L ∈ S, coef (d % h) L * v L ^ d := by
    intro d
    by_cases hact : ∃ o, RowActive B o (d % h)
    · set o := Classical.choose hact with ho
      have act : RowActive B o d := by
        unfold RowActive
        rw [rowProfile_mod B hh o d]
        exact Classical.choose_spec hact
      rw [localFactor_eq_of_active law power hc u act, rowProfile_mod B hh o d, Finset.sum_div]
      refine Finset.sum_congr rfl fun L _ => ?_
      simp only [coef, hact, ↓reduceDIte, ← ho, D]
      ring
    · have none : ∀ o, ¬ RowActive B o d := fun o ho => hact ⟨o, by
        unfold RowActive at ho ⊢
        rwa [← rowProfile_mod B hh o d]⟩
      rw [localFactor_eq_zero none]
      symm
      refine Finset.sum_eq_zero fun L _ => ?_
      simp only [coef, hact, ↓reduceDIte, zero_mul]
  -- the filter
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / h)
  have hζ : IsPrimitiveRoot ζ h := Complex.isPrimitiveRoot_exp h hpos.ne'
  let a : Fin h × Fin h × {L // L ∈ S} → ℂ := fun i =>
    coef i.1 i.2.2.1 * ((ζ ^ (i.2.1 : ℕ)) ^ (i.1 : ℕ))⁻¹ / (h : ℂ)
  let β : Fin h × Fin h × {L // L ∈ S} → ℂ := fun i => ζ ^ (i.2.1 : ℕ) * v i.2.2.1
  have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  refine ⟨Fin h × Fin h × {L // L ∈ S}, inferInstance, a, β, ?_, ?_, fun d => ?_⟩
  rotate_left
  · -- the bases
    intro i
    rw [← mem_algNumbers]
    refine mul_mem (pow_mem (torsion_mem_algNumbers (hζ.isOfFinOrder hpos.ne')) _) ?_
    simp only [v, levelFunction]
    split_ifs
    · exact mem_algNumbers.mpr (hu _)
    · exact zero_mem _
  · -- the identity
    rw [step d]
    have hsel : ∀ L ∈ S, coef (d % h) L * v L ^ d =
        ∑ n : Fin h, (if d % h = n then 1 else 0) * (coef n L * v L ^ d) := by
      intro L _
      rw [Finset.sum_eq_single ⟨d % h, Nat.mod_lt d hpos⟩]
      · simp
      · intro n _ hn
        have : d % h ≠ n := fun e => hn (Fin.ext e.symm)
        simp [this]
      · simp
    rw [Finset.sum_congr rfl hsel]
    have hfil : ∀ n : Fin h, (if d % h = (n : ℕ) then (1 : ℂ) else 0) =
        (∑ j : Fin h, (ζ ^ (j : ℕ)) ^ d * ((ζ ^ (j : ℕ)) ^ (n : ℕ))⁻¹) / h := by
      intro n
      rw [root_filter hζ d n.2]
      split_ifs
      · exact (div_self hhC).symm
      · exact (zero_div _).symm
    simp only [hfil, Finset.sum_div, Finset.sum_mul]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine (Finset.sum_coe_sort S _).symm.trans ?_
    refine Finset.sum_congr rfl fun L _ => ?_
    simp only [a, β, mul_pow]
    field_simp
  · -- the coefficients
    intro i
    rw [← mem_algNumbers]
    have hprof : ∀ o n L, rowProfile B o n L ∈ algNumbers := by
      intro o n L
      unfold rowProfile
      refine sum_mem fun x _ => ?_
      split_ifs
      · exact pow_mem (torsion_mem_algNumbers (htor x)) _
      · exact zero_mem _
    have hlev : ∀ L ∈ S, ((c * L : ℝ) : ℂ) ∈ algNumbers := by
      intro L hL
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hL
      rw [Complex.ofReal_mul]
      refine mul_mem (mem_algNumbers.mpr hcalg) ?_
      unfold rowLevel
      rw [Complex.ofReal_sum]
      exact sum_mem fun y _ => normSq_mem_algNumbers (mem_algNumbers.mpr (hB x y))
    have hcoef : ∀ n L, coef n L ∈ algNumbers := by
      intro n L
      simp only [coef]
      split_ifs
      · refine div_mem (hprof _ _ _) (sum_mem fun L' hL' => mul_mem (hprof _ _ _) ?_)
        exact pow_mem (hlev L' hL') _
      · exact zero_mem _
    refine div_mem (mul_mem (hcoef _ _) (inv_mem (pow_mem (pow_mem
      (torsion_mem_algNumbers (hζ.isOfFinOrder hpos.ne')) _) _))) ?_
    exact natCast_mem _ _

end SymPlGH.Paper.Witnesses
