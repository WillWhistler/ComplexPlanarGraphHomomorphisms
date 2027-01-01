module

public import SymPlGH.Paper.OrderEightSteps.PlaneCheck

@[expose] public section

noncomputable section

/-!
# Torsion transforms on `𝔽₂²` (Lemma 50.27)

For a function `h` on `𝔽₂²` its transform is `ĥ(u) = ∑_y h(y) (-1)^(u₀ y₀ + u₁ y₁)`, and `𝒱` is the
set of `0`, the four numbers `±1, ±i` and the four numbers `(1 + i) ζ` with `ζ ∈ {±1, ±i}`.

**Lemma 50.27.** Let `h` be a function on `𝔽₂²` with values in `𝒱`, not identically zero, whose
transform is torsion. Then (i) the nonzero values of `h` have one absolute value; (ii) the support
of `h` is a point, a set of two points or `𝔽₂²`, hence a coset of a subgroup; (iii) if `h` vanishes
nowhere, then `h(00) h(11) = ± h(10) h(01)`; (iv) `h` is of the form (Q). If moreover the nonzero
values of `h` have absolute value `1`, the nonzero values of `ĥ` have one squared absolute value,
the level: `1` if the support is a point; `4` or `2` if it has two points, as the quotient of the two
values is real or not; and `16 / 2ᵉ` if `h` vanishes nowhere, `e` the rank over `𝔽₂` of the matrix
`(b₀₀ b₀₁; b₀₁ b₁₁)` with `b₀₀ = 1` iff `h(10) = ± i h(00)`, `b₁₁ = 1` iff `h(01) = ± i h(00)` and
`b₀₁ = 1` iff `h(00) h(11) = -h(10) h(01)`.

The proof is the finite check `plane_check` over the `9⁴` functions with values in `𝒱`, computed
over `ℤ[i]`.
-/

namespace SymPlGH.Paper.OrderEightSteps

open SymPlGH.Paper.OrderEightFamily SymPlGH.Paper.QuadraticPhase SymPlGH

/-- The transform `ĥ(u) = ∑_y h(y) (-1)^(u₀ y₀ + u₁ y₁)`. -/
noncomputable def planeTransform (h : Plane → ℂ) (u : Plane) : ℂ :=
  ∑ y, h y * (-1 : ℂ) ^ (planeSign u y).val

/-- The set `𝒱`. -/
def planeValues : Set ℂ :=
  {z | z = 0 ∨ IsFourthRoot z ∨ ∃ ζ, IsFourthRoot ζ ∧ z = (1 + Complex.I) * ζ}

open scoped Classical in
/-- The matrix `(b₀₀ b₀₁; b₀₁ b₁₁)` of the level. -/
noncomputable def planeLevelMatrix (h : Plane → ℂ) : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  !![if h (1, 0) = Complex.I * h (0, 0) ∨ h (1, 0) = -Complex.I * h (0, 0) then 1 else 0,
     if h (0, 0) * h (1, 1) = -(h (1, 0) * h (0, 1)) then 1 else 0;
     if h (0, 0) * h (1, 1) = -(h (1, 0) * h (0, 1)) then 1 else 0,
     if h (0, 1) = Complex.I * h (0, 0) ∨ h (0, 1) = -Complex.I * h (0, 0) then 1 else 0]

/-! ### The rank of a symmetric matrix of order two over `𝔽₂` -/

theorem zmod2_cases (s : ZMod 2) : s = 0 ∨ s = 1 := by revert s; decide

theorem rank_le_one_of_vecMulVec {A : Matrix (Fin 2) (Fin 2) (ZMod 2)} (v : Fin 2 → ZMod 2)
    (h : A = Matrix.vecMulVec v v) : A.rank ≤ 1 := h ▸ Matrix.rank_vecMulVec_le v v

theorem one_le_rank_of_entry {A : Matrix (Fin 2) (Fin 2) (ZMod 2)} (i j : Fin 2) (h : A i j = 1) :
    1 ≤ A.rank := by
  have hs : A.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j) = 1 := by
    ext a b; fin_cases a; fin_cases b; simp [h]
  have := Matrix.rank_submatrix_le A (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)
  rw [hs, Matrix.rank_one, Fintype.card_fin] at this
  exact this

theorem rank_sym_two (a b c : ZMod 2) :
    (!![a, b; b, c] : Matrix (Fin 2) (Fin 2) (ZMod 2)).rank = rankTwo (a, b, c) := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    rcases zmod2_cases c with rfl | rfl
  · have : (!![0, 0; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [this, Matrix.rank_zero]; decide
  · refine le_antisymm ?_ ?_
    · refine (rank_le_one_of_vecMulVec ![0, 1] ?_).trans (by decide)
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    · exact (by decide : rankTwo (0, 0, 1) ≤ 1).trans (one_le_rank_of_entry 1 1 rfl)
  all_goals first
    | (rw [Matrix.rank_of_det_ne_zero (by rw [Matrix.det_fin_two_of]; decide), Fintype.card_fin];
       decide)
    | (refine le_antisymm ?_ ?_
       · refine (rank_le_one_of_vecMulVec ![1, 0] ?_).trans (by decide)
         ext i j; fin_cases i <;> fin_cases j <;> rfl
       · exact (by decide : rankTwo (1, 0, 0) ≤ 1).trans (one_le_rank_of_entry 0 0 rfl))
    | (refine le_antisymm ?_ ?_
       · refine (rank_le_one_of_vecMulVec ![1, 1] ?_).trans (by decide)
         ext i j; fin_cases i <;> fin_cases j <;> rfl
       · exact (by decide : rankTwo (1, 1, 1) ≤ 1).trans (one_le_rank_of_entry 0 0 rfl))

/-! ### From `ℂ` to `ℤ[i]` -/

theorem neg_one_pow_val (s : ZMod 2) :
    (-1 : ℂ) ^ s.val = ((if s = 0 then 1 else -1 : GaussianInt) : ℂ) := by
  rcases zmod2_cases s with rfl | rfl
  · simp
  · rw [show (1 : ZMod 2).val = 1 from rfl]; simp

theorem planeTransform_coe (g : Plane → GaussianInt) (u : Plane) :
    planeTransform (fun y => (g y : ℂ)) u = (gaussTransform g u : ℂ) := by
  simp only [planeTransform, gaussTransform, map_sum, map_mul, neg_one_pow_val]

theorem planeValue_coe : ∀ z ∈ planeValues, ∃ i : Fin 9, z = (planeValue i : ℂ) := by
  intro z hz
  rcases hz with rfl | hz | ⟨ζ, hζ, rfl⟩
  · exact ⟨0, by simp [planeValue]⟩
  · rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨1, by simp [planeValue]⟩
    · exact ⟨3, by simp [planeValue]⟩
    · exact ⟨2, by simp [planeValue, GaussianInt.toComplex_def']⟩
    · exact ⟨4, by simp [planeValue, GaussianInt.toComplex_def']⟩
  · rcases hζ with rfl | rfl | rfl | rfl
    · exact ⟨5, by simp [planeValue, GaussianInt.toComplex_def']⟩
    · exact ⟨7, by simp [planeValue, GaussianInt.toComplex_def']; ring⟩
    · exact ⟨6, by simp [planeValue, GaussianInt.toComplex_def']; ring_nf; simp [Complex.I_sq]; ring⟩
    · exact ⟨8, by simp [planeValue, GaussianInt.toComplex_def']; ring_nf; simp [Complex.I_sq]; ring⟩

theorem plane_cases (y : Plane) : y = (0, 0) ∨ y = (1, 0) ∨ y = (0, 1) ∨ y = (1, 1) := by
  revert y; decide

theorem exists_codes {h : Plane → ℂ} (hV : ∀ y, h y ∈ planeValues) :
    ∃ a b c d : Fin 9, h = fun y => (codeFn a b c d y : ℂ) := by
  obtain ⟨a, ha⟩ := planeValue_coe _ (hV (0, 0))
  obtain ⟨b, hb⟩ := planeValue_coe _ (hV (1, 0))
  obtain ⟨c, hc⟩ := planeValue_coe _ (hV (0, 1))
  obtain ⟨d, hd⟩ := planeValue_coe _ (hV (1, 1))
  refine ⟨a, b, c, d, funext fun y => ?_⟩
  rcases plane_cases y with rfl | rfl | rfl | rfl
  · rw [ha]; simp [codeFn]
  · rw [hb]; simp [codeFn]
  · rw [hc]; simp [codeFn]
  · rw [hd]; simp [codeFn]

theorem coe_ne_zero_iff {x : GaussianInt} : (x : ℂ) ≠ 0 ↔ x ≠ 0 := by
  rw [Ne, GaussianInt.toComplex_eq_zero]

theorem real_quotient_iff {x y : GaussianInt} (hx : ‖(x : ℂ)‖ = 1) (hy : ‖(y : ℂ)‖ = 1) :
    (∃ t : ℝ, (y : ℂ) = t * x) ↔ (y = x ∨ y = -x) := by
  constructor
  · rintro ⟨t, ht⟩
    have hn := congrArg norm ht
    rw [norm_mul, hx, hy, mul_one, Complex.norm_real, Real.norm_eq_abs] at hn
    rcases abs_eq (zero_le_one) |>.1 hn.symm with h | h
    · left; rw [h] at ht; exact GaussianInt.toComplex_inj.1 (by simpa using ht)
    · right; rw [h] at ht; exact GaussianInt.toComplex_inj.1 (by simpa using ht)
  · rintro (rfl | rfl)
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩

theorem planeLevelMatrix_coe (g : Plane → GaussianInt) :
    planeLevelMatrix (fun y => (g y : ℂ)) =
      !![(gaussLevelEntries g).1, (gaussLevelEntries g).2.1;
        (gaussLevelEntries g).2.1, (gaussLevelEntries g).2.2] := by
  have hI : Complex.I = ((⟨0, 1⟩ : GaussianInt) : ℂ) := by simp [GaussianInt.toComplex_def']
  have hnI : -Complex.I = ((⟨0, -1⟩ : GaussianInt) : ℂ) := by simp [GaussianInt.toComplex_def']
  have e1 : ∀ x z : GaussianInt, ((x : ℂ) = Complex.I * z ∨ (x : ℂ) = -(Complex.I * z)) ↔
      SkewTo x z := by
    intro x z
    unfold SkewTo
    rw [← GaussianInt.toComplex_inj, ← GaussianInt.toComplex_inj (x := x)]
    simp [GaussianInt.toComplex_def']
  have e2 : ∀ p q r s : GaussianInt, ((p : ℂ) * s = -((q : ℂ) * r)) ↔ p * s = -(q * r) := by
    intro p q r s
    rw [← map_mul, ← map_mul, ← map_neg, GaussianInt.toComplex_inj]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeLevelMatrix, gaussLevelEntries, e1, e2]

/-! ### Lemma 50.27 -/

/-- **Torsion transforms on `𝔽₂²`** (Lemma 50.27). -/
theorem plane_torsion (h : Plane → ℂ) (hV : ∀ y, h y ∈ planeValues) (hne : ∃ y, h y ≠ 0)
    (hT : HasTorsionRatios (planeTransform h)) :
    (∀ y y', h y ≠ 0 → h y' ≠ 0 → ‖h y‖ = ‖h y'‖) ∧
    (((Finset.univ.filter fun y => h y ≠ 0).card = 1 ∨
        (Finset.univ.filter fun y => h y ≠ 0).card = 2 ∨
        (Finset.univ.filter fun y => h y ≠ 0).card = 4) ∧
      ∃ (K : AddSubgroup Plane) (a₀ : Plane), ∀ y, h y ≠ 0 ↔ y - a₀ ∈ K) ∧
    ((∀ y, h y ≠ 0) → h (0, 0) * h (1, 1) = h (1, 0) * h (0, 1) ∨
      h (0, 0) * h (1, 1) = -(h (1, 0) * h (0, 1))) ∧
    IsQuadraticMark h ∧
    ((∀ y, h y ≠ 0 → ‖h y‖ = 1) → ∃ L : ℝ,
      (∀ u, planeTransform h u ≠ 0 → Complex.normSq (planeTransform h u) = L) ∧
      (∀ y, (∀ y', h y' ≠ 0 ↔ y' = y) → L = 1) ∧
      (∀ y y', y ≠ y' → (∀ y'', h y'' ≠ 0 ↔ y'' = y ∨ y'' = y') →
        ((∃ t : ℝ, h y' = t * h y) → L = 4) ∧ ((¬ ∃ t : ℝ, h y' = t * h y) → L = 2)) ∧
      ((∀ y, h y ≠ 0) → L = 16 / 2 ^ (planeLevelMatrix h).rank)) := by
  obtain ⟨a, b, c, d, rfl⟩ := exists_codes hV
  set g := codeFn a b c d with hg
  have hne' : ∃ y, g y ≠ 0 := by
    obtain ⟨y, hy⟩ := hne; exact ⟨y, coe_ne_zero_iff.1 hy⟩
  have hT' : GaussTorsion (gaussTransform g) := by
    refine gaussTorsion_of_hasTorsionRatios ?_
    have : (fun u => (gaussTransform g u : ℂ)) = planeTransform fun y => (g y : ℂ) := by
      funext u; rw [planeTransform_coe]
    rw [this]; exact hT
  obtain ⟨hi, hii, hiii, hiv, hlev⟩ := plane_check a b c d hne' hT'
  rw [← hg] at hi hii hiii hiv hlev
  have hsupp : (Finset.univ.filter fun y => (g y : ℂ) ≠ 0) =
      Finset.univ.filter fun y => g y ≠ 0 := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, coe_ne_zero_iff]
  refine ⟨fun y y' hy hy' => ?_, ⟨?_, ?_⟩, fun hall => ?_, isQuadraticMark_of_test hiv,
    fun hn1 => ?_⟩
  · exact gauss_norm_eq_iff.1 (hi y y' (coe_ne_zero_iff.1 hy) (coe_ne_zero_iff.1 hy'))
  · rw [hsupp]; exact hii
  · rcases hiv with h0 | ⟨a₀, ha₀, hadd, hneg, -, -⟩
    · obtain ⟨y, hy⟩ := hne'; exact absurd (h0 y) hy
    have hzero : g (a₀ + 0) ≠ 0 := by rwa [add_zero]
    let K : AddSubgroup Plane :=
      { carrier := {u | g (a₀ + u) ≠ 0}
        add_mem' := fun {u v} hu hv => hadd u v hu hv
        zero_mem' := hzero
        neg_mem' := fun {u} hu => hneg u hu }
    refine ⟨K, a₀, fun y => ?_⟩
    show (g y : ℂ) ≠ 0 ↔ g (a₀ + (y - a₀)) ≠ 0
    rw [add_sub_cancel, coe_ne_zero_iff]
  · rcases hiii (fun y => coe_ne_zero_iff.1 (hall y)) with e | e
    · left; simp only [← map_mul, e]
    · right; simp only [← map_mul, ← map_neg, e]
  · have hn1' : ∀ y, g y ≠ 0 → (g y).norm = 1 := by
      intro y hy
      have := hn1 y (coe_ne_zero_iff.2 hy)
      have h1 : ‖((1 : GaussianInt) : ℂ)‖ = 1 := by simp
      have := gauss_norm_eq_iff.2 (this.trans h1.symm)
      simpa using this
    obtain ⟨u₀, hu₀, hall, h1, h2, h4⟩ := hlev hn1'
    refine ⟨((gaussTransform g u₀).norm : ℝ), fun u hu => ?_, fun y hy => ?_,
      fun y y' hyy hy => ?_, fun hall' => ?_⟩
    · rw [planeTransform_coe] at hu ⊢
      rw [← GaussianInt.intCast_real_norm, hall u (coe_ne_zero_iff.1 hu)]
    · have := h1 y fun y' => by rw [← coe_ne_zero_iff]; exact hy y'
      rw [this]; norm_num
    · have hy2 : ∀ y'', g y'' ≠ 0 ↔ y'' = y ∨ y'' = y' := fun y'' => by
        rw [← coe_ne_zero_iff]; exact hy y''
      obtain ⟨e4, e2⟩ := h2 y y' hyy hy2
      have hyn : (g y : ℂ) ≠ 0 := (hy y).2 (Or.inl rfl)
      have hy'n : (g y' : ℂ) ≠ 0 := (hy y').2 (Or.inr rfl)
      have hq := real_quotient_iff (hn1 y hyn) (hn1 y' hy'n)
      refine ⟨fun ht => ?_, fun ht => ?_⟩
      · rw [e4 (hq.1 ht)]; norm_num
      · rw [e2 (fun h => ht (hq.2 h))]; norm_num
    · have h16 := h4 fun y => coe_ne_zero_iff.1 (hall' y)
      rw [planeLevelMatrix_coe, rank_sym_two]
      have h16' : ((gaussTransform g u₀).norm : ℝ) * 2 ^ rankTwo (gaussLevelEntries g) = 16 := by
        exact_mod_cast h16
      rw [eq_div_iff (by positivity)]
      exact h16'

end SymPlGH.Paper.OrderEightSteps
