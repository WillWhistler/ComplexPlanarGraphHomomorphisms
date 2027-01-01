module

public import SymPlGH.Core.AlgebraicPowerSumRigidity
public import SymPlGH.Core.NumberFieldPositiveMatrixTracePump
public import SymPlGH.Hardness.Ordinary.TraceUnits

/-!
# Power sums (Lemma 30.2)

(a) Let `a_1, …, a_r` and `d_1, …, d_r` be positive real algebraic numbers. If the sums
`∑_i d_i a_i^ν` lie in one finitely generated group of nonzero algebraic numbers for infinitely
many exponents `ν ≥ 1`, then `a_1 = ⋯ = a_r`.

(b) Let `N` be a square matrix over a number field `K` and `φ : K → ℂ` an embedding such that
`φ(N)` is positive semidefinite with at least two distinct positive eigenvalues. Then for every
finite subset `T` of `K` the trace `Tr N^ν` is a unit of `ℤ[T]` for only finitely many `ν ≥ 1`,
and for every finitely generated subgroup of `Kˣ` it lies in that subgroup for only finitely many
`ν ≥ 1`.

The proof of (a) is the printed one: in a number field containing the generators of the group,
the `a_i` and the `d_i`, the numbers `x_i = a_i^ν / s_ν`, `s_ν = ∑_i d_i a_i^ν`, are units of a
finitely generated group with `∑_i d_i x_i = 1` and no vanishing subsum (every term is positive).
The unit equation has finitely many such solutions, so two exponents `ν < ν'` give the same
tuple, and `a_i^{ν' - ν} = s_{ν'} / s_ν` for every `i`. Part (b) applies (a) to the positive
eigenvalues; a unit of `ℤ[T]` is an `S`-unit for a finite set `S` of places.

* `weighted_powerSums_bases_equal`: part (a).
* `trace_pow_mem_finite`, `trace_pow_isRingUnit_finite`: the two clauses of part (b).
* `lemma_30_2_b`: part (b).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PowerSums

open SymPlGH.UnitEquation SymPlGH.Hardness.Ordinary
open scoped BigOperators ComplexOrder

/-- Positive reals whose powers are proportional with one ratio at two exponents are equal. -/
theorem eq_of_cross {p q sx sy : ℝ} (hp : 0 < p) (hq : 0 < q) (hsx : 0 < sx) {x y : ℕ}
    (hxy : x < y) (h1 : p ^ x * sy = p ^ y * sx) (h2 : q ^ x * sy = q ^ y * sx) : p = q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hxy
  have hk : k + 1 ≠ 0 := by omega
  have e1 : p ^ (k + 1) = sy / sx := by
    rw [eq_div_iff hsx.ne']
    have : p ^ x * sy = p ^ x * (p ^ (k + 1) * sx) := by
      rw [h1, show x + k + 1 = x + (k + 1) by omega, pow_add]; ring
    exact (mul_left_cancel₀ (pow_ne_zero _ hp.ne') this).symm
  have e2 : q ^ (k + 1) = sy / sx := by
    rw [eq_div_iff hsx.ne']
    have : q ^ x * sy = q ^ x * (q ^ (k + 1) * sx) := by
      rw [h2, show x + k + 1 = x + (k + 1) by omega, pow_add]; ring
    exact (mul_left_cancel₀ (pow_ne_zero _ hq.ne') this).symm
  exact (pow_left_inj₀ hp.le hq.le hk).mp (e1.trans e2.symm)

/-- **Lemma 30.2(a)** (power sums). Let `a_1, …, a_r` be positive real algebraic numbers and
`d_1, …, d_r` positive real algebraic numbers. If the sums `∑_i d_i a_i^ν` lie in one finitely
generated group `G` of nonzero algebraic numbers for infinitely many exponents `ν ≥ 1`, then
`a_1 = ⋯ = a_r`. -/
theorem weighted_powerSums_bases_equal {ι : Type} [Fintype ι]
    (G : Subgroup ℂˣ) (hG : G.FG) (hGalg : ∀ u ∈ G, IsAlgebraic ℚ (u : ℂ))
    (a d : ι → ℝ) (haAlg : ∀ i, IsAlgebraic ℚ (a i : ℂ)) (hdAlg : ∀ i, IsAlgebraic ℚ (d i : ℂ))
    (ha : ∀ i, 0 < a i) (hd : ∀ i, 0 < d i)
    (hinf : {ν : ℕ | 0 < ν ∧ ∃ u ∈ G, (u : ℂ) = ∑ i, (d i : ℂ) * (a i : ℂ) ^ ν}.Infinite)
    (i j : ι) : a i = a j := by
  obtain ⟨s, hclosure, hs⟩ := (Subgroup.fg_iff G).mp hG
  let fam : ι ⊕ ι → ℂˣ := Sum.elim
    (fun k => Units.mk0 (a k : ℂ) (by exact_mod_cast (ha k).ne'))
    (fun k => Units.mk0 (d k : ℂ) (by exact_mod_cast (hd k).ne'))
  have hfam : ∀ k, IsAlgebraic ℚ (fam k : ℂ) := by
    rintro (k | k)
    · exact haAlg k
    · exact hdAlg k
  have hsa : ∀ u ∈ s, IsAlgebraic ℚ (u : ℂ) := fun u hu =>
    hGalg u (hclosure ▸ Subgroup.subset_closure hu)
  set F := IntermediateField.adjoin ℚ (paletteSet fam s) with hF
  let _ : NumberField F := palette_numberField fam hs hfam hsa
  let A : ι → Fˣ := fun k => liftedBases fam s (Sum.inl k)
  let D : ι → Fˣ := fun k => liftedBases fam s (Sum.inr k)
  have hAval : ∀ k, (((A k : F)) : ℂ) = a k := fun k => by
    have := congrArg Units.val (map_liftedBases fam s (Sum.inl k))
    simpa [fam, A] using this
  have hDval : ∀ k, (((D k : F)) : ℂ) = d k := fun k => by
    have := congrArg Units.val (map_liftedBases fam s (Sum.inr k))
    simpa [fam, D] using this
  -- the group of the unit equation
  have : Finite s := hs.to_subtype
  let Γ : Subgroup Fˣ :=
    Subgroup.closure (Set.range (liftedGenerators fam s) ∪ Set.range A)
  have hΓ : Γ.FG := (Subgroup.fg_iff _).mpr
    ⟨_, rfl, (Set.finite_range _).union (Set.finite_range _)⟩
  have hLΓ : liftedGroup fam s ≤ Γ :=
    Subgroup.closure_mono Set.subset_union_left
  have hAΓ : ∀ k, A k ∈ Γ := fun k =>
    Subgroup.subset_closure (Set.mem_union_right _ ⟨k, rfl⟩)
  -- the sums
  let sR : ℕ → ℝ := fun ν => ∑ k, d k * a k ^ ν
  have hsR : ∀ ν, 0 < sR ν := fun ν => by
    have : Nonempty ι := ⟨i⟩
    exact Finset.sum_pos (fun k _ => mul_pos (hd k) (pow_pos (ha k) ν)) Finset.univ_nonempty
  set S := {ν : ℕ | 0 < ν ∧ ∃ u ∈ G, (u : ℂ) = ∑ k, (d k : ℂ) * (a k : ℂ) ^ ν} with hSdef
  have hmap := liftedGroup_map fam G hclosure
  have hv : ∀ ν ∈ S, ∃ w : Fˣ, w ∈ liftedGroup fam s ∧ (((w : F)) : ℂ) = sR ν := by
    rintro ν ⟨-, u, hu, hval⟩
    rw [← hmap] at hu
    obtain ⟨w, hw, hwu⟩ := Subgroup.mem_map.mp hu
    refine ⟨w, hw, ?_⟩
    have := congrArg Units.val hwu
    simp only [Units.coe_map, MonoidHom.coe_ofClass] at this
    rw [show (((w : F)) : ℂ) = F.val (w : F) from rfl, this, hval]
    simp [sR]
  choose! w hwmem hwval using hv
  let X : ℕ → ι → Fˣ := fun ν k => A k ^ ν * (w ν)⁻¹
  have hXval : ∀ ν ∈ S, ∀ k, (((X ν k : F)) : ℂ) = ((a k ^ ν / sR ν : ℝ) : ℂ) := by
    intro ν hν k
    simp only [X, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
      IntermediateField.coe_mul, IntermediateField.coe_pow, IntermediateField.coe_inv, hAval,
      hwval ν hν]
    push_cast
    ring
  -- the solutions of the unit equation
  have hfin := NumberField.finite_setOf_sum_mem_eq_one Γ hΓ D
  have hmaps : Set.MapsTo X S {x : ι → Fˣ | (∀ k, x k ∈ Γ) ∧ ∑ k, (D k : F) * x k = 1 ∧
      ∀ I : Finset ι, I.Nonempty → ∑ k ∈ I, (D k : F) * x k ≠ 0} := by
    intro ν hν
    have hsum : ∀ I : Finset ι, (((∑ k ∈ I, (D k : F) * X ν k : F)) : ℂ) =
        ((∑ k ∈ I, d k * (a k ^ ν / sR ν) : ℝ) : ℂ) := fun I => by
      change F.val (∑ k ∈ I, (D k : F) * X ν k) = _
      rw [map_sum]
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul]
      change (((D k : F)) : ℂ) * (((X ν k : F)) : ℂ) = _
      rw [hDval, hXval ν hν k]
      push_cast
      ring
    refine ⟨fun k => Subgroup.mul_mem _ (Subgroup.pow_mem _ (hAΓ k) _)
      (Subgroup.inv_mem _ (hLΓ (hwmem ν hν))), ?_, fun I hI h0 => ?_⟩
    · apply Subtype.val_injective
      rw [hsum, IntermediateField.coe_one]
      have : ∑ k, d k * (a k ^ ν / sR ν) = 1 := by
        simp only [mul_div_assoc', ← Finset.sum_div]
        exact div_self (hsR ν).ne'
      rw [this, Complex.ofReal_one]
    · have h1 := congrArg (fun z : F => (z : ℂ)) h0
      simp only [IntermediateField.coe_zero] at h1
      rw [hsum] at h1
      have hpos : 0 < ∑ k ∈ I, d k * (a k ^ ν / sR ν) :=
        Finset.sum_pos (fun k _ => mul_pos (hd k) (div_pos (pow_pos (ha k) ν) (hsR ν))) hI
      exact hpos.ne' (by exact_mod_cast h1)
  obtain ⟨x, hx, y, hy, hxy, hXeq⟩ := hinf.exists_ne_map_eq_of_mapsTo hmaps hfin
  -- the cross relations
  have cross : ∀ k, a k ^ x * sR y = a k ^ y * sR x := by
    intro k
    have h1 := congrArg (fun z : Fˣ => (((z : F)) : ℂ)) (congrFun hXeq k)
    simp only [hXval x hx, hXval y hy] at h1
    have h2 : a k ^ x / sR x = a k ^ y / sR y := by exact_mod_cast h1
    field_simp [(hsR x).ne', (hsR y).ne'] at h2
    linarith
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · exact eq_of_cross (ha i) (ha j) (hsR x) hlt (cross i) (cross j)
  · exact eq_of_cross (ha i) (ha j) (hsR y) hlt (cross i).symm (cross j).symm

/-- The image of a matrix trace under a ring homomorphism. -/
theorem map_trace {K L : Type*} [Field K] [Field L] (φ : K →+* L) {q : ℕ}
    (M : Matrix (Fin q) (Fin q) K) : φ (Matrix.trace M) = Matrix.trace (M.map φ) := by
  simp [Matrix.trace, map_sum]

/-- **Lemma 30.2(b), second clause.** Let `N` be a square matrix over a number field `K` and
`φ : K → ℂ` an embedding such that `φ(N)` is positive semidefinite with at least two distinct
positive eigenvalues. Then for every finitely generated subgroup `H` of `Kˣ`, the trace
`Tr N^ν` lies in `H` for only finitely many `ν ≥ 1`. -/
theorem trace_pow_mem_finite {K : Type*} [Field K] [NumberField K] {q : ℕ}
    (φ : K →+* ℂ) (N : Matrix (Fin q) (Fin q) K) (hN : (N.map φ).PosSemidef) (i j : Fin q)
    (hi : 0 < hN.isHermitian.eigenvalues i) (hj : 0 < hN.isHermitian.eigenvalues j)
    (hij : hN.isHermitian.eigenvalues i ≠ hN.isHermitian.eigenvalues j)
    (H : Subgroup Kˣ) (hH : H.FG) :
    {ν : ℕ | 0 < ν ∧ ∃ u ∈ H, (u : K) = Matrix.trace (N ^ ν)}.Finite := by
  by_contra hinf
  rw [Set.not_finite] at hinf
  let G : Subgroup ℂˣ := H.map (Units.map (φ : K →* ℂ))
  have hG : G.FG := by
    obtain ⟨S, hS, hSf⟩ := (Subgroup.fg_iff H).mp hH
    refine (Subgroup.fg_iff G).mpr ⟨_, ?_, hSf.image (Units.map (φ : K →* ℂ))⟩
    rw [← MonoidHom.map_closure, hS]
  have hGalg : ∀ u ∈ G, IsAlgebraic ℚ (u : ℂ) := by
    intro u hu
    obtain ⟨v, -, rfl⟩ := Subgroup.mem_map.mp hu
    exact (Algebra.IsAlgebraic.isAlgebraic (v : K)).algHom φ.toRatAlgHom
  let ι := {k : Fin q // 0 < hN.isHermitian.eigenvalues k}
  let a : ι → ℝ := fun k => hN.isHermitian.eigenvalues k.1
  have key := weighted_powerSums_bases_equal G hG hGalg a (fun _ => 1)
    (fun k => numberField_matrix_hermitian_eigenvalues_algebraic φ N hN.isHermitian k.1)
    (fun _ => by simpa using isAlgebraic_one) (fun k => k.2) (fun _ => one_pos)
    (hinf.mono ?_) ⟨i, hi⟩ ⟨j, hj⟩
  · exact hij key
  · rintro ν ⟨hν, u, hu, hval⟩
    refine ⟨hν, Units.map (φ : K →* ℂ) u, Subgroup.mem_map_of_mem _ hu, ?_⟩
    simp only [Units.coe_map, MonoidHom.coe_ofClass, hval, map_trace, Matrix.map_pow]
    rw [posSemidef_trace_pow_eq_positive_eigenvalue_sum _ hN ν hν]
    simp only [a, Complex.ofReal_one, one_mul]
    rfl

/-- **Lemma 30.2(b), first clause.** Under the hypotheses of `trace_pow_mem_finite`, for every
finite subset `T` of `K` the trace `Tr N^ν` is a unit of the ring `ℤ[T]` generated by `T` for only
finitely many `ν ≥ 1`. -/
theorem trace_pow_isRingUnit_finite {K : Type*} [Field K] [NumberField K] {q : ℕ}
    (φ : K →+* ℂ) (N : Matrix (Fin q) (Fin q) K) (hN : (N.map φ).PosSemidef) (i j : Fin q)
    (hi : 0 < hN.isHermitian.eigenvalues i) (hj : 0 < hN.isHermitian.eigenvalues j)
    (hij : hN.isHermitian.eigenvalues i ≠ hN.isHermitian.eigenvalues j) (T : Finset K) :
    {ν : ℕ | 0 < ν ∧ IsRingUnit (Subring.closure (T : Set K)) (Matrix.trace (N ^ ν))}.Finite := by
  refine (trace_pow_mem_finite φ N hN i j hi hj hij _
    (numberField_sUnit_subgroup_fg K _ (badPlaces_finite T))).subset ?_
  rintro ν ⟨hν, hu⟩
  exact ⟨hν, _, mk0_mem_unit_of_isRingUnit T hu, rfl⟩

/-- **Lemma 30.2(b)** (power sums). Let `N` be a square matrix with entries in a number field `K`,
and let `φ : K → ℂ` be an embedding such that `φ(N)` is positive semidefinite with at least two
distinct positive eigenvalues. Then, for every finite subset `T` of `K`, the trace `Tr N^ν` is a
unit of the ring `ℤ[T]` for only finitely many exponents `ν ≥ 1`; and for every finitely generated
subgroup of the multiplicative group of `K`, the trace `Tr N^ν` lies in it for only finitely many
`ν ≥ 1`. -/
theorem lemma_30_2_b {K : Type*} [Field K] [NumberField K] {q : ℕ}
    (φ : K →+* ℂ) (N : Matrix (Fin q) (Fin q) K) (hN : (N.map φ).PosSemidef) (i j : Fin q)
    (hi : 0 < hN.isHermitian.eigenvalues i) (hj : 0 < hN.isHermitian.eigenvalues j)
    (hij : hN.isHermitian.eigenvalues i ≠ hN.isHermitian.eigenvalues j) :
    (∀ T : Finset K,
      {ν : ℕ | 0 < ν ∧ IsRingUnit (Subring.closure (T : Set K)) (Matrix.trace (N ^ ν))}.Finite) ∧
    ∀ H : Subgroup Kˣ, H.FG →
      {ν : ℕ | 0 < ν ∧ ∃ u ∈ H, (u : K) = Matrix.trace (N ^ ν)}.Finite :=
  ⟨trace_pow_isRingUnit_finite φ N hN i j hi hj hij,
    fun H hH => trace_pow_mem_finite φ N hN i j hi hj hij H hH⟩

end SymPlGH.Paper.PowerSums
