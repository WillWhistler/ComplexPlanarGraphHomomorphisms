module

public import SymPlGH.Paper.QuadraticPhase
public import SymPlGH.Core.Finite.FiniteGroupCopyEasyMarkFactorClosure

@[expose] public section

noncomputable section

/-!
# Closure of quadratic phases

Products of quadratic phases on one coset, and restrictions to subcosets, are
quadratic phases. For functions that are zero or a scalar times a quadratic phase
on a coset and zero off it (*quadratic marks*), the class is closed under
products, restriction to a subcoset and summing out one coordinate (Lemma 10.9). The class agrees
with the library's `GroupCopyEasyMark`, whose
closure theorems give the last two statements.
-/

namespace SymPlGH.Paper.QuadraticPhase

open SymPlGH.Core

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

section Phases

variable {K : AddSubgroup A} {a₀ : A} {z w : A → ℂ}

theorem secondDiff_mul (a u v : A) :
    secondDiff (fun a => z a * w a) a u v = secondDiff z a u v * secondDiff w a u v := by
  unfold secondDiff; rw [div_mul_div_comm]; ring_nf

/-- The product of two quadratic phases on one coset is a quadratic phase. -/
theorem IsQuadraticPhase.mul (hz : IsQuadraticPhase K a₀ z) (hw : IsQuadraticPhase K a₀ w) :
    IsQuadraticPhase K a₀ (fun a => z a * w a) := by
  refine ⟨fun u hu => ?_, fun c hc u hu v hv => ?_⟩
  · simp only [norm_mul, hz.norm_one u hu, hw.norm_one u hu, mul_one]
  · rw [secondDiff_mul, secondDiff_mul, hz.base c hc u hu v hv, hw.base c hc u hu v hv]

/-- The restriction of a quadratic phase to a subcoset `a₀ + c + K'`, with `K' ≤ K`
and `c ∈ K`, is a quadratic phase. -/
theorem IsQuadraticPhase.restrict (hz : IsQuadraticPhase K a₀ z) {K' : AddSubgroup A}
    (hK : K' ≤ K) {c : A} (hc : c ∈ K) : IsQuadraticPhase K' (a₀ + c) z := by
  obtain ⟨h1, -⟩ := hz.rebase hc
  exact ⟨fun u hu => h1.norm_one u (hK hu), fun c' hc' u hu v hv =>
    h1.base c' (hK hc') u (hK hu) v (hK hv)⟩

/-- A constant of absolute value one is a quadratic phase on every coset. -/
theorem isQuadraticPhase_const {t : ℂ} (ht : ‖t‖ = 1) (K : AddSubgroup A) (a₀ : A) :
    IsQuadraticPhase K a₀ (fun _ => t) :=
  ⟨fun _ _ => ht, fun _ _ _ _ _ _ => rfl⟩

end Phases

/-- A **quadratic mark**: the zero function, or a function that is a nonzero
scalar times a quadratic phase on a coset `a₀ + K` and zero off the coset. -/
def IsQuadraticMark (m : A → ℂ) : Prop :=
  m = 0 ∨ ∃ (K : AddSubgroup A) (a₀ : A) (c : ℂ) (z : A → ℂ), c ≠ 0 ∧
    IsQuadraticPhase K a₀ z ∧ (∀ u ∈ K, m (a₀ + u) = c * z (a₀ + u)) ∧
      ∀ a, a - a₀ ∉ K → m a = 0

/-- Quadratic marks are exactly the library's zero-or-quadratic-coset marks. -/
theorem isQuadraticMark_iff (m : A → ℂ) : IsQuadraticMark m ↔ GroupCopyEasyMark m := by
  constructor
  · rintro (h | ⟨K, a₀, c, z, hc, hz, hon, hoff⟩)
    · exact Or.inl h
    have hq := ((isQuadraticPhase_tfae hz.norm_one).out 1 4).mp hz
    have h0 := ne_zero_base hz.norm_one
    refine Or.inr ⟨{
      subgroup := K, shift := a₀, scalar := c * z a₀, scalar_ne_zero := mul_ne_zero hc h0,
      phase := normalized K a₀ z, phase_quadratic := hq,
      on_coset := fun x => ?_, outside_coset := hoff }⟩
    rw [hon x.1 x.2, normalized]
    field_simp
  · rintro (h | ⟨⟨Q⟩⟩)
    · exact Or.inl h
    classical
    let z : A → ℂ := fun a => if h : a - Q.shift ∈ Q.subgroup then Q.phase ⟨_, h⟩ else 1
    have zval : ∀ u (hu : u ∈ Q.subgroup), z (Q.shift + u) = Q.phase ⟨u, hu⟩ := by
      intro u hu
      have hu' : Q.shift + u - Q.shift ∈ Q.subgroup := by simpa using hu
      simp only [z, hu', ↓reduceDIte]
      congr 1
      exact Subtype.ext (by simp)
    have hn : ∀ u ∈ Q.subgroup, ‖z (Q.shift + u)‖ = 1 := fun u hu => by
      rw [zval u hu]; exact Q.phase_quadratic.norm_one _
    have hnorm : normalized Q.subgroup Q.shift z = Q.phase := by
      funext x
      have e0 := zval 0 Q.subgroup.zero_mem
      rw [add_zero] at e0
      rw [normalized, zval x.1 x.2, e0]
      have : (⟨0, Q.subgroup.zero_mem⟩ : Q.subgroup) = 0 := rfl
      rw [this, Q.phase_quadratic.at_zero, div_one]
    have hz : IsQuadraticPhase Q.subgroup Q.shift z :=
      ((isQuadraticPhase_tfae hn).out 1 4).mpr (hnorm ▸ Q.phase_quadratic)
    refine Or.inr ⟨Q.subgroup, Q.shift, Q.scalar, z, Q.scalar_ne_zero, hz, fun u hu => ?_,
      Q.outside_coset⟩
    rw [zval u hu]
    exact Q.on_coset ⟨u, hu⟩

/-- **Closure under products.** -/
theorem IsQuadraticMark.mul {f g : A → ℂ} (hf : IsQuadraticMark f) (hg : IsQuadraticMark g) :
    IsQuadraticMark (fun a => f a * g a) := by
  rw [isQuadraticMark_iff] at *
  exact groupCopyEasyMark_mul hf hg

/-- The indicator of a coset `b + K'` is a quadratic mark. -/
theorem isQuadraticMark_cosetIndicator (K' : AddSubgroup A) (b : A) [DecidablePred (· ∈ K')] :
    IsQuadraticMark (fun a => if a - b ∈ K' then (1 : ℂ) else 0) := by
  refine Or.inr ⟨K', b, 1, fun _ => 1, one_ne_zero, isQuadraticPhase_const (by simp) K' b,
    fun u hu => ?_, fun a ha => ?_⟩
  · simp [hu]
  · simp [ha]

/-- **Closure under restriction to a subcoset.** -/
theorem IsQuadraticMark.restrict {f : A → ℂ} (hf : IsQuadraticMark f) (K' : AddSubgroup A) (b : A)
    [DecidablePred (· ∈ K')] :
    IsQuadraticMark (fun a => f a * if a - b ∈ K' then (1 : ℂ) else 0) :=
  hf.mul (isQuadraticMark_cosetIndicator K' b)

/-- Pulling back along an additive map keeps a quadratic mark. -/
theorem IsQuadraticMark.comp {f : A → ℂ} (hf : IsQuadraticMark f) (φ : B →+ A) :
    IsQuadraticMark (fun b => f (φ b)) := by
  rw [isQuadraticMark_iff] at *
  exact groupCopyEasyMark_compAddHom hf φ

/-- **Summing out the second coordinate.** -/
theorem IsQuadraticMark.sum_snd [Fintype A] [Fintype B] {m : A × B → ℂ}
    (hm : IsQuadraticMark m) : IsQuadraticMark (fun a => ∑ b : B, m (a, b)) := by
  rw [isQuadraticMark_iff] at *
  exact groupCopyEasyMark_sum_snd hm

/-- **Summing out the first coordinate.** -/
theorem IsQuadraticMark.sum_fst [Fintype A] [Fintype B] {m : A × B → ℂ}
    (hm : IsQuadraticMark m) : IsQuadraticMark (fun b => ∑ a : A, m (a, b)) :=
  (hm.comp (AddEquiv.prodComm (M := B) (N := A)).toAddMonoidHom).sum_snd

/-- Finite products of quadratic marks. -/
theorem isQuadraticMark_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → A → ℂ)
    (hf : ∀ i ∈ s, IsQuadraticMark (f i)) : IsQuadraticMark (fun a => ∏ i ∈ s, f i a) := by
  rw [isQuadraticMark_iff]
  exact groupCopyEasyMark_finset_prod s f fun i hi => (isQuadraticMark_iff _).mp (hf i hi)

end SymPlGH.Paper.QuadraticPhase
