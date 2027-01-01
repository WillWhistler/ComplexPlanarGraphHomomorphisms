module

public import SymPlGH.FiniteType.TraceFamilySheet
public import SymPlGH.FiniteType.ReturnExport
public import SymPlGH.Paper.OpeningGram

/-!
# A matrix with a pump has infinite type; pumps and projections

A *pump* of a twinned Hadamard matrix `D` in a presentation, on the chosen
side, is a connected two-terminal value at two distinct terminals of that
side, both of degree exactly the full period of the presentation, which is a
nonzero complex multiple of a real, entrywise nonnegative, positive
semidefinite matrix with two distinct positive eigenvalues (`IsPump`).

* **A matrix with a pump has infinite type** (`ordinary_infinite_of_hasPump`,
  `sorted_infinite_of_hasPump`, `EdgeProblem.not_frt_of_hasPump`). The serial
  powers of the pump are again such values up to scalars; if the two-terminal
  values lay on finitely many lines, two of these powers would be
  proportional, so every quotient of two nonzero eigenvalues of the pump
  would be a root of unity. A pump has two distinct positive eigenvalues, so
  there are infinitely many lines of two-terminal values.
* **Pumps and projections** (`EdgeProblem.frt_iff_projectionTest`,
  `EdgeProblem.frt_iff_not_hasPump`). If every one-terminal value on the
  chosen side is torsion, the following are equivalent: `D` has finite type;
  every positive semidefinite complex multiple of a connected two-terminal
  value at two distinct terminals of degree exactly the period is a multiple
  of a projection; `D` has no pump. Finite type makes the nonzero
  eigenvalues of each such value differ by roots of unity, so a positive
  semidefinite one has one positive eigenvalue; a multiple of a projection is
  not a multiple of a pump; and without finite type the return theorem
  (Section 26) produces a pump.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.PumpType

open SymPlGH.FiniteType SymPlGH.Assembly SymPlGH Matrix Polynomial
open scoped ComplexConjugate ComplexOrder

section Spectral

variable {C : Type} [Fintype C] [DecidableEq C]

/-- `A` is a real multiple of a Hermitian projection. -/
def IsProjectionMultiple (A : Matrix C C ℂ) : Prop :=
  ∃ (s : ℝ) (P : Matrix C C ℂ), P.IsHermitian ∧ P * P = P ∧ A = (s : ℂ) • P

/-- A matrix with `A * A = s • A` has a single nonzero eigenvalue `s`, so its
nonzero eigenvalues differ by roots of unity. -/
theorem eigenRatiosTorsion_of_mul_self {A : Matrix C C ℂ} {s : ℂ} (h : A * A = s • A) :
    EigenRatiosTorsion A := by
  have key : ∀ a ∈ A.charpoly.roots, a ≠ 0 → a = s := by
    intro a ha ha0
    obtain ⟨v, hv0, hv⟩ := (mem_roots_charpoly_iff A a).mp ha
    have e : (A * A) *ᵥ v = (s • A) *ᵥ v := by rw [h]
    rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, Matrix.smul_mulVec, hv,
      smul_smul, smul_smul] at e
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
    have ei := congrFun e i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ei hi
    have : a * a = s * a := mul_right_cancel₀ hi ei
    exact mul_right_cancel₀ ha0 this
  intro a ha b hb ha0 hb0
  rw [key a ha ha0, key b hb hb0, div_self (key a ha ha0 ▸ ha0)]
  exact IsOfFinOrder.one

/-- A multiple of a projection has its nonzero eigenvalues equal. -/
theorem IsProjectionMultiple.eigen_ratios_torsion {A : Matrix C C ℂ} (h : IsProjectionMultiple A) :
    EigenRatiosTorsion A := by
  obtain ⟨s, P, -, hP, rfl⟩ := h
  apply eigenRatiosTorsion_of_mul_self (s := (s : ℂ))
  rw [Matrix.smul_mul, Matrix.mul_smul, hP, smul_smul]

/-- **A positive semidefinite matrix whose nonzero eigenvalues differ by
roots of unity is a multiple of a projection**: its positive eigenvalues are
equal, to `s` say, so `A * A = s A` by the spectral theorem. -/
theorem isProjectionMultiple_of_eigenRatiosTorsion {A : Matrix C C ℂ} (hA : A.PosSemidef)
    (h : EigenRatiosTorsion A) : IsProjectionMultiple A := by
  set H := hA.isHermitian
  have hroot : ∀ k, ((H.eigenvalues k : ℝ) : ℂ) ∈ A.charpoly.roots := by
    intro k
    rw [H.roots_charpoly_eq_eigenvalues]
    exact Multiset.mem_map.mpr ⟨k, Finset.mem_univ_val k, rfl⟩
  have heq : ∀ i j, 0 < H.eigenvalues i → 0 < H.eigenvalues j →
      H.eigenvalues i = H.eigenvalues j := by
    intro i j hi hj
    have ht := h _ (hroot i) _ (hroot j) (by exact_mod_cast hi.ne') (by exact_mod_cast hj.ne')
    rw [← Complex.ofReal_div] at ht
    have h1 := OpeningGram.eq_one_of_isOfFinOrder_ofReal (div_nonneg hi.le hj.le) ht
    exact (div_eq_one_iff_eq hj.ne').mp h1
  by_cases hpos : ∃ i, 0 < H.eigenvalues i
  · obtain ⟨i₀, hi₀⟩ := hpos
    set s := H.eigenvalues i₀ with hs
    have hk : ∀ k, H.eigenvalues k * H.eigenvalues k = s * H.eigenvalues k := by
      intro k
      rcases (hA.eigenvalues_nonneg k).eq_or_lt with h0 | h0
      · rw [← h0, mul_zero, mul_zero]
      · rw [heq k i₀ h0 hi₀]
    have hDD : diagonal (RCLike.ofReal ∘ H.eigenvalues : C → ℂ) *
        diagonal (RCLike.ofReal ∘ H.eigenvalues : C → ℂ) =
        (s : ℂ) • diagonal (RCLike.ofReal ∘ H.eigenvalues : C → ℂ) := by
      rw [diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, Function.comp_apply]
        rw [← RCLike.ofReal_mul, hk i, RCLike.ofReal_mul]
        rfl
      · simp [diagonal_apply_ne _ hij]
    have hAA : A * A = (s : ℂ) • A := by
      have key : ∀ (φ : Matrix C C ℂ ≃⋆ₐ[ℂ] Matrix C C ℂ) (D : Matrix C C ℂ), A = φ D →
          D * D = (s : ℂ) • D → A * A = (s : ℂ) • A := by
        intro φ D e hD
        rw [e, ← map_mul, hD, map_smul]
      exact key _ _ H.spectral_theorem hDD
    have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hi₀.ne'
    refine ⟨s, ((s : ℂ)⁻¹) • A, ?_, ?_, ?_⟩
    · unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_smul, H.eq, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    · rw [Matrix.smul_mul, Matrix.mul_smul, hAA, smul_smul, smul_smul]
      congr 1
      field_simp
    · rw [smul_smul, mul_inv_cancel₀ hs0, one_smul]
  · push Not at hpos
    have hz : H.eigenvalues = 0 := funext fun k => le_antisymm (hpos k) (hA.eigenvalues_nonneg k)
    have hA0 : A = 0 := H.eigenvalues_eq_zero_iff.mp hz
    exact ⟨0, 0, isHermitian_zero, by simp, by simp [hA0]⟩

/-- The complex image of a real positive semidefinite matrix is positive
semidefinite. -/
theorem posSemidef_map_ofReal {N : Matrix C C ℝ} (hN : N.PosSemidef) :
    (N.map Complex.ofReal).PosSemidef := by
  have H := hN.isHermitian
  obtain ⟨U, d, hd, e⟩ : ∃ (U : Matrix C C ℝ) (d : C → ℝ), (∀ k, 0 ≤ d k) ∧
      N = U * diagonal d * Uᴴ := by
    refine ⟨(H.eigenvectorUnitary : Matrix C C ℝ), RCLike.ofReal ∘ H.eigenvalues,
      fun k => by simpa using hN.eigenvalues_nonneg k, ?_⟩
    have := H.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    rw [← Matrix.star_eq_conjTranspose, ← Unitary.coe_star]
    exact this
  subst e
  have hmap : (U * diagonal d * Uᴴ).map Complex.ofReal =
      U.map Complex.ofReal * diagonal (fun k => (d k : ℂ)) * (U.map Complex.ofReal)ᴴ := by
    ext i j
    simp only [Matrix.map_apply]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.map_apply, star_trivial,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.star_def, Complex.conj_ofReal]
  rw [hmap]
  exact (Matrix.PosSemidef.diagonal fun k => Complex.zero_le_real.mpr
    (hd k)).mul_mul_conjTranspose_same _

end Spectral

section Family

variable {C K : Type} [Fintype C] [DecidableEq C] [Field K] (ι : K →+* ℂ)
  (Ex : Set (Matrix C C K))

/-- **A pump in a family of tables**: a table of the family whose complex
image is a nonzero complex multiple of a real `IsPump` matrix. -/
def HasPump : Prop :=
  ∃ t ∈ Ex, ∃ (N : Matrix C C ℝ) (c : ℂ), c ≠ 0 ∧ IsPump N ∧
    t.map ι = c • N.map Complex.ofReal

/-- **The projection test on a family**: every positive semidefinite complex
multiple of the complex image of a table of the family is a multiple of a
projection. -/
def ProjectionTest : Prop :=
  ∀ t ∈ Ex, ∀ c : ℂ, (c • t.map ι).PosSemidef → IsProjectionMultiple (c • t.map ι)

variable {ι Ex}

theorem projectionTest_of_spectral (spec : ∀ t ∈ Ex, EigenRatiosTorsion (t.map ι)) :
    ProjectionTest ι Ex := by
  intro t ht c hpsd
  by_cases hc : c = 0
  · subst hc
    exact ⟨0, 0, isHermitian_zero, by simp, by simp⟩
  · exact isProjectionMultiple_of_eigenRatiosTorsion hpsd ((spec t ht).smul hc)

theorem not_hasPump_of_projectionTest (hP : ProjectionTest ι Ex) : ¬ HasPump ι Ex := by
  rintro ⟨t, ht, N, c, hc, hN, he⟩
  have e : c⁻¹ • t.map ι = N.map Complex.ofReal := by
    rw [he, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hpsd : (c⁻¹ • t.map ι).PosSemidef := by
    rw [e]
    exact posSemidef_map_ofReal hN.2.1
  have hproj := (hP t ht c⁻¹ hpsd).eigen_ratios_torsion
  rw [e] at hproj
  exact not_isPump_of_eigenRatiosTorsion hproj hN

theorem not_hasPump_of_spectral (spec : ∀ t ∈ Ex, EigenRatiosTorsion (t.map ι)) :
    ¬ HasPump ι Ex := by
  rintro ⟨t, ht, N, c, hc, hN, he⟩
  have hs := (spec t ht).smul (inv_ne_zero hc)
  rw [he, smul_smul, inv_mul_cancel₀ hc, one_smul] at hs
  exact not_isPump_of_eigenRatiosTorsion hs hN

end Family

section Ordinary

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- With finitely many lines of two-terminal values, every exact table of an
ordinary sheet has nonzero eigenvalues that differ by roots of unity: two of
its serial powers are proportional. -/
theorem ordinary_spectral_of_finite
    (fin : (projectiveRay K '' ordinaryMarkedTensors M 2).Finite) :
    ∀ t ∈ ordinaryExactTables M L.period, EigenRatiosTorsion (t.map ι) := by
  intro t ht
  apply eigenRatiosTorsion_of_finiteRays (ordinary_serialClosed L) _ ht
  refine fin.subset ?_
  rintro _ ⟨_, ⟨t', ht', rfl⟩, rfl⟩
  obtain ⟨f, hf, htf⟩ := ordinary_exact_mem ht'
  refine ⟨f, hf, ?_⟩
  congr 1
  funext x
  show f x = t' (x 0) (x 1)
  rw [htf]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- **A matrix with a pump has infinite type, ordinary mode**: if an ordinary
sheet has a pump at the period of a presentation, its two-terminal values lie
on infinitely many lines. -/
theorem ordinary_infinite_of_hasPump (hp : HasPump ι (ordinaryExactTables M L.period)) :
    (projectiveRay K '' ordinaryMarkedTensors M 2).Infinite := fun fin =>
  not_hasPump_of_spectral (ordinary_spectral_of_finite L fin) hp

/-- A matrix with a pump does not have finite type, ordinary mode. -/
theorem ordinary_not_frt_of_hasPump (hp : HasPump ι (ordinaryExactTables M L.period)) :
    ¬ OrdinaryFRT M := fun frt =>
  ordinary_infinite_of_hasPump L hp ((ordinaryFRT_iff_distinct M).mp frt 2)

/-- **Pumps and projections, ordinary mode, first form**: if every one-terminal
value is torsion, finite type is the projection test on the exact tables at the
period of a presentation. -/
theorem ordinary_frt_iff_projectionTest [NumberField K]
    (unary : ∀ f ∈ ordinaryMarkedTensors M 1, HasTorsionRatios f) :
    OrdinaryFRT M ↔ ProjectionTest ι (ordinaryExactTables M L.period) := by
  constructor
  · intro frt
    exact projectionTest_of_spectral
      (ordinary_spectral_of_finite L ((ordinaryFRT_iff_distinct M).mp frt 2))
  · intro hP
    by_contra notFRT
    exact not_hasPump_of_projectionTest hP (ordinary_actualReturn L unary notFRT).pump_form

/-- **Pumps and projections, ordinary mode, second form**: if every
one-terminal value is torsion, finite type is the absence of a pump at the
period of a presentation. -/
theorem ordinary_frt_iff_not_hasPump [NumberField K]
    (unary : ∀ f ∈ ordinaryMarkedTensors M 1, HasTorsionRatios f) :
    OrdinaryFRT M ↔ ¬ HasPump ι (ordinaryExactTables M L.period) := by
  constructor
  · exact fun frt hp => ordinary_not_frt_of_hasPump L hp frt
  · intro hp
    by_contra notFRT
    exact hp (ordinary_actualReturn L unary notFRT).pump_form

end Ordinary

section Sorted

variable {l r : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {B : Fin l → Fin r → K}
  (P : PeriodicLift fun x y => ι (B x y))

/-- With finitely many lines of two-terminal values at two row terminals,
every exact table of a sorted sheet has nonzero eigenvalues that differ by
roots of unity. -/
theorem sorted_spectral_of_finite
    (fin : (projectiveRay K '' sortedMarkedTensors (Matrix.of B)
      (fun _ : Fin 2 => (0 : Fin 2))).Finite) :
    ∀ t ∈ sortedExactTables (Matrix.of B) P.period, EigenRatiosTorsion (t.map ι) := by
  intro t ht
  apply eigenRatiosTorsion_of_finiteRays (sorted_serialClosed P) _ ht
  refine (finite_projectiveRay_image K restrictRows _ fin).subset ?_
  rintro _ ⟨_, ⟨t', ht', rfl⟩, rfl⟩
  obtain ⟨f, hf, htf⟩ := sorted_exact_mem ht'
  refine ⟨restrictRows f, ⟨f, hf, rfl⟩, ?_⟩
  congr 1
  funext x
  show f (fun i => Sum.inl (x i)) = t' (x 0) (x 1)
  rw [htf]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- **A matrix with a pump has infinite type, bipartite mode**: if a sorted
sheet has a pump at the period of a presentation, its values at two row
terminals lie on infinitely many lines. -/
theorem sorted_infinite_of_hasPump (hp : HasPump ι (sortedExactTables (Matrix.of B) P.period)) :
    (projectiveRay K '' sortedMarkedTensors (Matrix.of B)
      (fun _ : Fin 2 => (0 : Fin 2))).Infinite :=
  fun fin => not_hasPump_of_spectral (sorted_spectral_of_finite P fin) hp

/-- A matrix with a pump does not have finite type, bipartite mode. -/
theorem sorted_not_frt_of_hasPump (hp : HasPump ι (sortedExactTables (Matrix.of B) P.period)) :
    ¬ SortedFRT (Matrix.of B) := fun frt =>
  sorted_infinite_of_hasPump P hp ((sortedFRT_iff_distinct _).mp frt 2 (fun _ => 0))

/-- **Pumps and projections, bipartite mode, first form.** -/
theorem sorted_frt_iff_projectionTest [NumberField K]
    (unary : ∀ f ∈ sortedMarkedTensors (Matrix.of B) (fun _ : Fin 1 => (0 : Fin 2)),
      HasTorsionRatios f) :
    SortedFRT (Matrix.of B) ↔ ProjectionTest ι (sortedExactTables (Matrix.of B) P.period) := by
  constructor
  · intro frt
    exact projectionTest_of_spectral
      (sorted_spectral_of_finite P ((sortedFRT_iff_distinct _).mp frt 2 (fun _ => 0)))
  · intro hP
    by_contra notFRT
    exact not_hasPump_of_projectionTest hP (sorted_actualReturn P unary notFRT).pump_form

/-- **Pumps and projections, bipartite mode, second form.** -/
theorem sorted_frt_iff_not_hasPump [NumberField K]
    (unary : ∀ f ∈ sortedMarkedTensors (Matrix.of B) (fun _ : Fin 1 => (0 : Fin 2)),
      HasTorsionRatios f) :
    SortedFRT (Matrix.of B) ↔ ¬ HasPump ι (sortedExactTables (Matrix.of B) P.period) := by
  constructor
  · exact fun frt hp => sorted_not_frt_of_hasPump P hp frt
  · intro hp
    by_contra notFRT
    exact hp (sorted_actualReturn P unary notFRT).pump_form

end Sorted

end SymPlGH.Paper.PumpType

/-! ### The statements for an edge problem -/

namespace SymPlGH.Assembly

open SymPlGH.FiniteType SymPlGH.Paper.PumpType

/-- **A pump of an edge problem**: a pump at the period of some presentation
of the edge, on the chosen side (the row side in the bipartite kind). -/
def EdgeProblem.HasPump : EdgeProblem → Prop
  | .ordinary P => ∃ L : OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y),
      SymPlGH.Paper.PumpType.HasPump P.field.complexEmbedding
        (ordinaryExactTables (Matrix.of P.interaction.table) L.period)
  | .sorted F B => ∃ L : PeriodicLift fun x y => F.complexEmbedding (B x y),
      SymPlGH.Paper.PumpType.HasPump F.complexEmbedding (sortedExactTables (Matrix.of B) L.period)

/-- **The projection test of an edge problem**: at the period of every
presentation of the edge, every positive semidefinite complex multiple of a
connected two-terminal value at two distinct terminals of the chosen side,
both of degree exactly the period, is a multiple of a projection. -/
def EdgeProblem.ProjectionTest : EdgeProblem → Prop
  | .ordinary P => ∀ L : OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y),
      SymPlGH.Paper.PumpType.ProjectionTest P.field.complexEmbedding
        (ordinaryExactTables (Matrix.of P.interaction.table) L.period)
  | .sorted F B => ∀ L : PeriodicLift fun x y => F.complexEmbedding (B x y),
      SymPlGH.Paper.PumpType.ProjectionTest F.complexEmbedding
        (sortedExactTables (Matrix.of B) L.period)

/-- **A matrix with a pump has infinite type.** -/
theorem EdgeProblem.not_frt_of_hasPump (S : EdgeProblem) (hp : S.HasPump) : ¬ S.FRT := by
  cases S with
  | ordinary P =>
    obtain ⟨L, hL⟩ := hp
    exact ordinary_not_frt_of_hasPump L hL
  | sorted F B =>
    obtain ⟨L, hL⟩ := hp
    exact sorted_not_frt_of_hasPump L hL

/-- **Pumps and projections, first form**: for a sheet whose one-terminal
values on the chosen side are torsion, finite type is the projection test. -/
theorem EdgeProblem.frt_iff_projectionTest (S : EdgeProblem) (h : S.IsSheet)
    (unary : S.UnaryTest) : S.FRT ↔ S.ProjectionTest := by
  cases S with
  | ordinary P =>
    have := SymPlGH.FiniteType.ExactFieldPresentation.numberField P.field
    constructor
    · intro frt L
      exact (ordinary_frt_iff_projectionTest L unary).mp frt
    · intro hP
      exact (ordinary_frt_iff_projectionTest (Classical.choice h) unary).mpr (hP _)
  | sorted F B =>
    have := SymPlGH.FiniteType.ExactFieldPresentation.numberField F
    constructor
    · intro frt L
      exact (sorted_frt_iff_projectionTest L unary).mp frt
    · intro hP
      exact (sorted_frt_iff_projectionTest (Classical.choice h) unary).mpr (hP _)

/-- **Pumps and projections, second form**: for a sheet whose one-terminal
values on the chosen side are torsion, finite type is the absence of a pump. -/
theorem EdgeProblem.frt_iff_not_hasPump (S : EdgeProblem) (h : S.IsSheet)
    (unary : S.UnaryTest) : S.FRT ↔ ¬ S.HasPump := by
  refine ⟨fun frt hp => S.not_frt_of_hasPump hp frt, fun hp => ?_⟩
  cases S with
  | ordinary P =>
    have := SymPlGH.FiniteType.ExactFieldPresentation.numberField P.field
    exact (ordinary_frt_iff_not_hasPump (Classical.choice h) unary).mpr
      fun hL => hp ⟨Classical.choice h, hL⟩
  | sorted F B =>
    have := SymPlGH.FiniteType.ExactFieldPresentation.numberField F
    exact (sorted_frt_iff_not_hasPump (Classical.choice h) unary).mpr
      fun hL => hp ⟨Classical.choice h, hL⟩

end SymPlGH.Assembly
