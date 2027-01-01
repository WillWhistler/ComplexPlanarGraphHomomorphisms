module

public import SymPlGH.Core.ProjectiveFrame

/-!
# Zero-aware rays of finite arrays

The ray of an array is its projective class, with the zero array kept
apart (Lemma 7.10). Two descriptions
are used. Over an arbitrary field `projectiveRay` is the
span of the array, and two arrays have the same ray exactly when the
zero tests agree and all two-coordinate minors vanish. Hence a field
extension creates no new proportionalities. Over `ℂ` a nonzero array
`f` also has the normalized rank-one matrix
`f i * conj (f j) / ∑ |f|^2`, and equality of these matrices is
proportionality. The zero array has the zero matrix.

Finiteness of ray sets is preserved by finite unions of fixed linear
images, hence by finitely many equality patterns, and is reflected by
injective linear maps (`finite_projectiveRay_image`,
`finite_projectiveRay_of_injective_linear_image` in
`SymPlGH.Core.ProjectiveFrame`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.FiniteType

open scoped ComplexConjugate BigOperators

section Fibres

variable {α β γ : Type*}

private theorem choose_image_spec {S : Set α} {u : α → β} {b : β} (hb : b ∈ u '' S) :
    Classical.choose hb ∈ S ∧ u (Classical.choose hb) = b :=
  Classical.choose_spec hb

private theorem image_finite_of_fibres {δ ε : Type*} (S : Set α) (u : α → δ) (v : α → ε)
    (h : ∀ x ∈ S, ∀ y ∈ S, u x = u y → v x = v y) (hfin : (u '' S).Finite) :
    (v '' S).Finite := by
  apply (hfin.dependent_image (fun b hb => v (Classical.choose hb))).subset
  rintro c ⟨x, hx, rfl⟩
  have hb : u x ∈ u '' S := ⟨x, hx, rfl⟩
  exact ⟨u x, hb, h _ (choose_image_spec hb).1 _ hx (choose_image_spec hb).2⟩

/-- Two maps with the same fibres on `S` have images of the same
finiteness. -/
theorem image_finite_iff_of_fibres (S : Set α) (u : α → β) (v : α → γ)
    (fibres : ∀ x ∈ S, ∀ y ∈ S, u x = u y ↔ v x = v y) :
    (u '' S).Finite ↔ (v '' S).Finite :=
  ⟨image_finite_of_fibres S u v (fun x hx y hy => (fibres x hx y hy).mp),
    image_finite_of_fibres S v u (fun x hx y hy => (fibres x hx y hy).mpr)⟩

/-- Two maps with the same fibres on `S` have images of the same
cardinality. -/
theorem image_ncard_eq_of_fibres (S : Set α) (u : α → β) (v : α → γ)
    (fibres : ∀ x ∈ S, ∀ y ∈ S, u x = u y ↔ v x = v y) :
    (u '' S).ncard = (v '' S).ncard := by
  apply Set.ncard_congr (fun b hb => v (Classical.choose hb))
  · intro b hb
    exact ⟨_, (choose_image_spec hb).1, rfl⟩
  · intro a b ha hb hab
    rw [← (choose_image_spec ha).2, ← (choose_image_spec hb).2]
    exact (fibres _ (choose_image_spec ha).1 _ (choose_image_spec hb).1).mpr hab
  · rintro c ⟨x, hx, rfl⟩
    have hb : u x ∈ u '' S := ⟨x, hx, rfl⟩
    exact ⟨u x, hb, (fibres _ (choose_image_spec hb).1 _ hx).mp (choose_image_spec hb).2⟩

end Fibres

section Minors

variable {ι : Type*} {K : Type*} [Field K]

/-- Proportionality by two-coordinate minors, with the zero array kept
apart. -/
theorem projectiveRay_eq_iff_minors (f g : ι → K) :
    projectiveRay K f = projectiveRay K g ↔
      ((f = 0 ↔ g = 0) ∧ ∀ i j, f i * g j = f j * g i) := by
  rw [projectiveRay_eq_iff]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨⟨fun h => by simp [h], fun h => ?_⟩, fun i j => ?_⟩
    · exact (smul_eq_zero.mp h).resolve_left c.ne_zero
    · simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul]
      ring
  · rintro ⟨hz, hm⟩
    by_cases hf : f = 0
    · exact ⟨1, by rw [hf, hz.mp hf, smul_zero]⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hf
      have hi : f i ≠ 0 := hi
      have hgi : g i ≠ 0 := by
        intro hgi
        apply hf
        apply hz.mpr
        funext j
        have h := hm i j
        rw [hgi, mul_zero] at h
        exact (mul_eq_zero.mp h).resolve_left hi
      refine ⟨Units.mk0 (g i / f i) (div_ne_zero hgi hi), ?_⟩
      funext j
      simp only [Units.smul_def, Units.val_mk0, Pi.smul_apply, smul_eq_mul]
      have h := hm i j
      field_simp
      linear_combination -h

variable {K' : Type*} [Field K']

/-- A field homomorphism creates no new proportionalities: rays of
arrays agree after the map exactly when they agree before it. -/
theorem projectiveRay_map_eq_iff (φ : K →+* K') (f g : ι → K) :
    projectiveRay K' (fun i => φ (f i)) = projectiveRay K' (fun i => φ (g i)) ↔
      projectiveRay K f = projectiveRay K g := by
  rw [projectiveRay_eq_iff_minors, projectiveRay_eq_iff_minors]
  have zero (f : ι → K) : (fun i => φ (f i)) = 0 ↔ f = 0 := by
    constructor
    · intro h
      funext i
      exact (map_eq_zero φ).mp (congrFun h i)
    · intro h
      funext i
      simp [h]
  rw [zero f, zero g]
  refine and_congr Iff.rfl (forall_congr' fun i => forall_congr' fun j => ?_)
  rw [← map_mul, ← map_mul]
  exact φ.injective.eq_iff

/-- Finiteness of the ray set is unchanged by a field homomorphism. -/
theorem finite_projectiveRay_map_iff (φ : K →+* K') (S : Set (ι → K)) :
    (projectiveRay K' '' ((fun f i => φ (f i)) '' S)).Finite ↔
      (projectiveRay K '' S).Finite := by
  rw [Set.image_image]
  exact image_finite_iff_of_fibres S _ _
    (fun f _ g _ => projectiveRay_map_eq_iff φ f g)

/-- The number of rays is unchanged by a field homomorphism. -/
theorem ncard_projectiveRay_map (φ : K →+* K') (S : Set (ι → K)) :
    (projectiveRay K' '' ((fun f i => φ (f i)) '' S)).ncard =
      (projectiveRay K '' S).ncard := by
  rw [Set.image_image]
  exact image_ncard_eq_of_fibres S _ _
    (fun f _ g _ => projectiveRay_map_eq_iff φ f g)

end Minors

section Unions

variable {α : Type*} {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

end Unions

section Normalized

variable {ι : Type*} [Fintype ι]

/-- The squared norm on all assignments. -/
def sqNorm (f : ι → ℂ) : ℝ := ∑ i, Complex.normSq (f i)

/-- The squared norm is nonnegative. -/
theorem sqNorm_nonneg (f : ι → ℂ) : 0 ≤ sqNorm f :=
  Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (f i)

/-- The squared norm vanishes exactly for the zero vector. -/
theorem sqNorm_eq_zero_iff (f : ι → ℂ) : sqNorm f = 0 ↔ f = 0 := by
  unfold sqNorm
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg (f i)]
  constructor
  · intro h
    funext i
    exact Complex.normSq_eq_zero.mp (h i (Finset.mem_univ i))
  · rintro rfl i _
    simp

/-- The squared norm of `c f` is `|c|²` times that of `f`. -/
theorem sqNorm_smul (c : ℂ) (f : ι → ℂ) :
    sqNorm (c • f) = Complex.normSq c * sqNorm f := by
  simp only [sqNorm, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Finset.mul_sum]

/-- The normalized rank-one matrix of an array. The zero array has
the zero matrix, since division by zero is zero. -/
def normRay (f : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => f i * conj (f j) / (sqNorm f : ℂ)

/-- The normalised ray matrix of `f` has entry `(i, j)` equal to `f i * conj (f j) / ‖f‖²`. -/
theorem normRay_apply (f : ι → ℂ) (i j : ι) :
    normRay f i j = f i * conj (f j) / (sqNorm f : ℂ) := rfl

/-- The normalised ray matrix of `f` has diagonal entry `|f i|² / ‖f‖²`. -/
theorem normRay_apply_self (f : ι → ℂ) (i : ι) :
    normRay f i i = ((Complex.normSq (f i) / sqNorm f : ℝ) : ℂ) := by
  rw [normRay_apply, Complex.mul_conj, Complex.ofReal_div]

/-- The normalised ray of zero is zero. -/
@[simp] theorem normRay_zero : normRay (0 : ι → ℂ) = 0 := by
  ext i j
  simp [normRay_apply]

/-- The normalised ray vanishes exactly at zero. -/
theorem normRay_eq_zero_iff (f : ι → ℂ) : normRay f = 0 ↔ f = 0 := by
  constructor
  · intro h
    by_contra hf
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hf
    have hi : f i ≠ 0 := hi
    have hd := congrFun (congrFun h i) i
    rw [normRay_apply_self, Matrix.zero_apply, Complex.ofReal_eq_zero] at hd
    have hn : sqNorm f ≠ 0 := fun h0 => hf ((sqNorm_eq_zero_iff f).mp h0)
    exact (Complex.normSq_pos.mpr hi).ne' ((div_eq_zero_iff.mp hd).resolve_right hn)
  · rintro rfl
    exact normRay_zero

/-- Scaling does not change the normalised ray. -/
theorem normRay_smul {c : ℂ} (hc : c ≠ 0) (f : ι → ℂ) :
    normRay (c • f) = normRay f := by
  ext i j
  rw [normRay_apply, normRay_apply, sqNorm_smul]
  have hcc : (Complex.normSq c : ℂ) = c * conj c := (Complex.mul_conj c).symm
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.ofReal_mul, hcc]
  have hc' : conj c ≠ 0 := (map_ne_zero _).mpr hc
  by_cases hf : (sqNorm f : ℂ) = 0
  · simp [hf]
  · field_simp

/-- Equality of normalized matrices of a nonzero array gives
proportionality, by comparing one nonzero column. -/
theorem exists_smul_of_normRay_eq {f g : ι → ℂ} (hf : f ≠ 0)
    (h : normRay f = normRay g) : ∃ c : ℂˣ, c • f = g := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hf
  have hi : f i ≠ 0 := hi
  have hfn : (sqNorm f : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr fun h0 => hf ((sqNorm_eq_zero_iff f).mp h0)
  have hgi : g i ≠ 0 := by
    intro hgi
    have hd := congrFun (congrFun h i) i
    rw [normRay_apply_self, normRay_apply_self, hgi, Complex.normSq_zero, zero_div,
      Complex.ofReal_zero, Complex.ofReal_eq_zero] at hd
    exact (Complex.normSq_pos.mpr hi).ne'
      ((div_eq_zero_iff.mp hd).resolve_right (by exact_mod_cast hfn))
  have hg : g ≠ 0 := fun h0 => hgi (by rw [h0]; rfl)
  have hgn : (sqNorm g : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr fun h0 => hg ((sqNorm_eq_zero_iff g).mp h0)
  have hfi' : conj (f i) ≠ 0 := (map_ne_zero _).mpr hi
  have hgi' : conj (g i) ≠ 0 := (map_ne_zero _).mpr hgi
  let c : ℂ := conj (f i) * (sqNorm g : ℂ) / ((sqNorm f : ℂ) * conj (g i))
  have hc : c ≠ 0 := div_ne_zero (mul_ne_zero hfi' hgn) (mul_ne_zero hfn hgi')
  refine ⟨Units.mk0 c hc, ?_⟩
  funext k
  have hk := congrFun (congrFun h k) i
  rw [normRay_apply, normRay_apply] at hk
  simp only [Units.smul_def, Units.val_mk0, Pi.smul_apply, smul_eq_mul, c]
  field_simp at hk ⊢
  linear_combination hk

/-- The bridge to `projectiveRay`: two complex arrays span the same
ray exactly when their normalized matrices agree, including zero. -/
theorem projectiveRay_eq_iff_normRay_eq (f g : ι → ℂ) :
    projectiveRay ℂ f = projectiveRay ℂ g ↔ normRay f = normRay g := by
  rw [projectiveRay_eq_iff]
  constructor
  · rintro ⟨c, rfl⟩
    exact (normRay_smul c.ne_zero f).symm
  · intro h
    by_cases hf : f = 0
    · have hg : g = 0 := by
        rw [← normRay_eq_zero_iff, ← h, hf, normRay_zero]
      exact ⟨1, by rw [hf, hg, smul_zero]⟩
    · exact exists_smul_of_normRay_eq hf h

/-- A set has finitely many projective rays exactly when it has finitely many normalized rays. -/
theorem finite_projectiveRay_iff_normRay (S : Set (ι → ℂ)) :
    (projectiveRay ℂ '' S).Finite ↔ (normRay '' S).Finite :=
  image_finite_iff_of_fibres S _ _ fun f _ g _ => projectiveRay_eq_iff_normRay_eq f g

/-- The number of projective rays equals the number of normalized rays. -/
theorem ncard_projectiveRay_eq_normRay (S : Set (ι → ℂ)) :
    (projectiveRay ℂ '' S).ncard = (normRay '' S).ncard :=
  image_ncard_eq_of_fibres S _ _ fun f _ g _ => projectiveRay_eq_iff_normRay_eq f g

end Normalized

end SymPlGH.FiniteType
