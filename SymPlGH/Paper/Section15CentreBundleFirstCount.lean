module

public import SymPlGH.Paper.Section15CentreBundleSlices
public import SymPlGH.Paper.Section15StepsLiftsPsiHostChart
public import SymPlGH.Paper.Section15CutsCentreEndCutTrace
public import SymPlGH.Paper.Section15PairsOfLoopsFineCut
public import SymPlGH.Paper.Section15CentreWireNative
public import SymPlGH.Paper.Section15BundlesCentreProducts
public import SymPlGH.Paper.Section15BundlesLabelsActDef
public import SymPlGH.Paper.Section15StepsBundlesLongerListsLemma
public import SymPlGH.Paper.Section15PiecesBundleCount
public import SymPlGH.Paper.Section15GradeZeroSameCentre
public import SymPlGH.Paper.Section15FinePassagesBases
public import SymPlGH.Paper.Section15CentreCupSymm
public import SymPlGH.Paper.Section15CentreScaleInverse
public import SymPlGH.Paper.Section15CentreBundleStepTwo
public import SymPlGH.Paper.Section15CentreBundleChartGlue

/-!
# Lemma 15.69, the first count for the bundle of the centre

The labels of the bundle of the centre act on the dual leg through the lift (`liftDualSlices`). Their map
`K ↦ Σ_t ς_t K ς_t^*` is the end cut of Step 4 on the carrier of the host, read through the chart of the doubled wire,
and so the first count `Σ_t |tr ς_t|²` is the trace of the end cut.

* `mapTrace_of_hatV`: the trace of a map read through an isometric chart is the trace of the map on the chart;
* `hatV_endCutOf`, `hatV_cEndCutPass`: the end cut read through the matrices `ĥ = Q_ψ P_φ` of the host carrier is
  `x̂ ↦ s Σ_{a, a'} î_{a'}^* (β_{a a'} x)^ î_a`, `β` the host cable compressed to the centre;
* `centreHat`, `centreBundleSlices`: the matrices of the centre on the leg and the slices of the labels of its bundle;
* `centreBundleSlices_mapTrace`: `Σ_t |tr ς_t|²` is the trace of the end cut at the scale `k² d_B`;
* `RNatCell.centreBundle_firstCount`: **Lemma 15.69, the first count**, `Σ_t |tr ς_t|² = d ct`, for every orthonormal
  basis of the labels of the bundle of the centre, on the leg and on the dual leg.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Hats

variable {H n : Type} [Fintype H] [DecidableEq H] [Fintype n] [DecidableEq n]

/-- **The matrix of a vector of the doubled wire**: `x̂ = Σ_h x(h) ĥ`, for matrices `ĥ` of the coordinates. -/
def hatV (lh : H → Matrix n n ℂ) (v : H → ℂ) : Matrix n n ℂ := ∑ h, v h • lh h

/-- **The coordinates of a matrix on the matrices of the coordinates**: `f tr(ĥ^* Y)`. -/
def coefV (lh : H → Matrix n n ℂ) (f : ℂ) (Y : Matrix n n ℂ) : H → ℂ := fun h => f * ((lh h)ᴴ * Y).trace

theorem hatV_add (lh : H → Matrix n n ℂ) (v w : H → ℂ) : hatV lh (v + w) = hatV lh v + hatV lh w := by
  simp only [hatV, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem hatV_smul (lh : H → Matrix n n ℂ) (x : ℂ) (v : H → ℂ) : hatV lh (x • v) = x • hatV lh v := by
  simp only [hatV, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem hatV_sum (lh : H → Matrix n n ℂ) {ι : Type} (t : Finset ι) (v : ι → H → ℂ) :
    hatV lh (∑ k ∈ t, v k) = ∑ k ∈ t, hatV lh (v k) := by
  simp only [hatV, Finset.sum_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem hatV_apply (lh : H → Matrix n n ℂ) (v : H → ℂ) (i j : n) : hatV lh v i j = ∑ h, v h * lh h i j := by
  simp only [hatV, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

theorem trace_conjTranspose_mul_apply (A B : Matrix n n ℂ) : (Aᴴ * B).trace = ∑ i, ∑ j, star (A j i) * B j i := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]

variable {lh : H → Matrix n n ℂ} {f : ℂ}

/-- The coordinates of `x̂` are `x`, for matrices of the coordinates orthogonal with the squared norm `f⁻¹`. -/
theorem coefV_hatV (horth : ∀ h h', ((lh h)ᴴ * lh h').trace = if h = h' then f⁻¹ else 0) (hf : f ≠ 0)
    (v : H → ℂ) : coefV lh f (hatV lh v) = v := by
  funext h
  simp only [coefV, hatV, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, horth,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  field_simp

/-- A matrix in the span of the matrices of the coordinates is the matrix of its coordinates. -/
theorem hatV_coefV (horth : ∀ h h', ((lh h)ᴴ * lh h').trace = if h = h' then f⁻¹ else 0) (hf : f ≠ 0)
    {Y : Matrix n n ℂ} {v : H → ℂ} (hY : Y = hatV lh v) : hatV lh (coefV lh f Y) = Y := by
  rw [hY, coefV_hatV horth hf]

/-- **The trace of a map read through the coordinates** (`D H Dᴴ`, `Dᴴ D = 1`): if `(Φ K)ᵀ = (E c(Kᵀ))^` for every
matrix `K`, `c` the coordinates, then the trace `Σ_{i,j} Φ(E_ij)(i, j)` of `Φ` is the trace of `E`. -/
theorem mapTrace_of_hatV (horth : ∀ h h', ((lh h)ᴴ * lh h').trace = if h = h' then f⁻¹ else 0) (hf : f ≠ 0)
    (Φ : Matrix n n ℂ → Matrix n n ℂ) (E : Matrix H H ℂ)
    (hΦ : ∀ K, (Φ K)ᵀ = hatV lh (E *ᵥ coefV lh f Kᵀ)) :
    ∑ i, ∑ j, Φ (Matrix.single i j (1 : ℂ)) i j = E.trace := by
  have hc : ∀ (i j : n) (h : H), coefV lh f (Matrix.single i j (1 : ℂ))ᵀ h = f * star (lh h j i) := by
    intro i j h
    rw [Matrix.transpose_single, coefV, trace_conjTranspose_mul_apply]
    congr 1
    rw [Finset.sum_eq_single i (fun b _ hb => Finset.sum_eq_zero fun a _ => by
      simp [Matrix.single_apply, Ne.symm hb]) (by simp)]
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  have e1 : ∀ i j, Φ (Matrix.single i j (1 : ℂ)) i j =
      ∑ h, ∑ h', E h h' * f * (star (lh h' j i) * lh h j i) := by
    intro i j
    have := congrFun (congrFun (hΦ (Matrix.single i j (1 : ℂ))) j) i
    rw [Matrix.transpose_apply] at this
    rw [this, hatV_apply]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [Matrix.mulVec, dotProduct, hc, Finset.sum_mul]
    exact Finset.sum_congr rfl fun h' _ => by ring
  have sw : ∀ (g : n → H → H → ℂ), ∑ i, ∑ h, ∑ h', g i h h' = ∑ h, ∑ h', ∑ i, g i h h' := by
    intro g
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun h _ => Finset.sum_comm
  calc ∑ i, ∑ j, Φ (Matrix.single i j (1 : ℂ)) i j
      = ∑ i, ∑ j, ∑ h, ∑ h', E h h' * f * (star (lh h' j i) * lh h j i) := by simp only [e1]
    _ = ∑ h, ∑ h', ∑ i, ∑ j, E h h' * f * (star (lh h' j i) * lh h j i) := by
        rw [← sw]
        exact Finset.sum_congr rfl fun i _ => sw _
    _ = ∑ h, ∑ h', E h h' * f * ((lh h')ᴴ * lh h).trace := by
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
        rw [trace_conjTranspose_mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    _ = E.trace := by
        rw [Matrix.trace]
        refine Finset.sum_congr rfl fun h _ => ?_
        simp only [horth, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [Matrix.diag_apply, mul_assoc, mul_inv_cancel₀ hf, mul_one]

end Hats

section Cup

variable {H n : Type} [Fintype H] [DecidableEq H] [Fintype n] [DecidableEq n]
  {lh : H → Matrix n n ℂ} {f : ℂ} (m : Matrix H (H × H) ℂ)

/-- **The cup read as a matrix**: `J(r, t) = (m^* 𝟙)(r, t)`. -/
def hostCupRead (r t : H) : ℂ := ∑ z, star (m z (r, t))

/-- **The cup applied to the conjugate of a vector**: `(J x̄)(r) = Σ_t J(r, t) x̄(t)`. -/
def conjRead (x : H → ℂ) : H → ℂ := fun r => ∑ t, hostCupRead m r t * star (x t)

variable (horth : ∀ h h', ((lh h)ᴴ * lh h').trace = if h = h' then f⁻¹ else 0) (hf : f ≠ 0)
  (hmul : ∀ a b, lh a * lh b = hatV lh (fun z => m z (a, b)))

include horth hf hmul in
theorem mulEntry_eq (z r t : H) : m z (r, t) = f * ((lh z)ᴴ * (lh r * lh t)).trace := by
  have h := congrFun (coefV_hatV horth hf (fun z => m z (r, t))) z
  rw [← hmul] at h
  exact h.symm

include horth hf hmul in
theorem hostCupRead_eq (hsum : ∑ h, lh h = 1) (r t : H) : hostCupRead m r t = star (f * (lh r * lh t).trace) := by
  have e : ∑ z, f * ((lh z)ᴴ * (lh r * lh t)).trace = f * (lh r * lh t).trace := by
    rw [← Finset.mul_sum, ← Matrix.trace_sum, ← Finset.sum_mul, ← Matrix.conjTranspose_sum, hsum,
      Matrix.conjTranspose_one, Matrix.one_mul]
  rw [hostCupRead, ← e, star_sum]
  exact Finset.sum_congr rfl fun z _ => by rw [mulEntry_eq m horth hf hmul]

theorem hatV_adj_mem (hadj : ∀ h, ∃ c : H → ℂ, (lh h)ᴴ = hatV lh c) (x : H → ℂ) :
    ∃ c : H → ℂ, (hatV lh x)ᴴ = hatV lh c := by
  choose c hc using hadj
  refine ⟨∑ h, star (x h) • c h, ?_⟩
  rw [hatV_sum]
  simp only [hatV_smul, ← hc]
  rw [hatV, Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_smul]

include horth hf hmul in
/-- **The cup carries the conjugate to the adjoint**: `(J x̄)^ = x̂^*`. -/
theorem hatV_conjRead (hfr : star f = f) (hsum : ∑ h, lh h = 1)
    (hadj : ∀ h, ∃ c : H → ℂ, (lh h)ᴴ = hatV lh c) (x : H → ℂ) :
    hatV lh (conjRead m x) = (hatV lh x)ᴴ := by
  obtain ⟨c, hc⟩ := hatV_adj_mem hadj x
  rw [← hatV_coefV horth hf hc]
  congr 1
  funext r
  have e1 : (lh r * hatV lh x).trace = ∑ t, x t * (lh r * lh t).trace := by
    simp only [hatV, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  have e2 : conjRead m x r = star (f * (lh r * hatV lh x).trace) := by
    rw [conjRead, e1, Finset.mul_sum, star_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hostCupRead_eq m horth hf hmul hsum, star_mul', star_mul', star_mul']
    ring
  rw [e2, coefV, ← Matrix.conjTranspose_mul, Matrix.trace_conjTranspose, star_mul', hfr,
    Matrix.trace_mul_comm]

end Cup

section EndCut

variable {H n Xo : Type} [Fintype H] [DecidableEq H] [Fintype n] [DecidableEq n] [Fintype Xo] [DecidableEq Xo]
  {lh : H → Matrix n n ℂ} {f : ℂ} (m : Matrix H (H × H) ℂ)

/-- **The end cut** `x ↦ m(m(Ω₁ ⊗ C'(Ω₂ ⊗ x)₁) ⊗ C'(Ω₂ ⊗ x)₂)` with the cup `Ω` and the passage `C'`. -/
def endCutOf (Cp : Matrix (H × H) (H × H) ℂ) (Ω : Matrix (H × H) Unit ℂ) : Matrix H H ℂ :=
  m * (m ⊗ₖ (1 : Matrix H H ℂ)) * Coord.permMatrix (Equiv.prodAssoc H H H).symm *
    ((1 : Matrix H H ℂ) ⊗ₖ Cp) * Coord.permMatrix (Equiv.prodAssoc H H H) * (Ω ⊗ₖ (1 : Matrix H H ℂ)) *
    Coord.permMatrix (Equiv.punitProd H).symm

theorem endCutOf_eq (Cp : Matrix (H × H) (H × H) ℂ) (Ω : Matrix (H × H) Unit ℂ) :
    endCutOf m Cp Ω = m * (m ⊗ₖ (1 : Matrix H H ℂ)) *
      Matrix.of (fun (q : (H × H) × H) (x : H) => ∑ p₂, Ω (q.1.1, p₂) () * Cp (q.1.2, q.2) (p₂, x)) := by
  unfold endCutOf
  simp only [Matrix.mul_assoc]
  congr 2
  rw [Coord.permMatrix_mul, Coord.mul_permMatrix, Coord.permMatrix_mul]
  ext ⟨⟨p₁, y₁⟩, y₂⟩ x
  simp only [Matrix.submatrix_apply, id, Matrix.mul_apply, Matrix.of_apply, Equiv.prodAssoc_symm_apply,
    Equiv.prodAssoc_apply, Equiv.punitProd_symm_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Coord.permMatrix]
  simp only [Equiv.symm_symm, Equiv.prodAssoc_apply]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem endCutOf_mulVec (Cp : Matrix (H × H) (H × H) ℂ) (Ω : Matrix (H × H) Unit ℂ) (v : H → ℂ) :
    endCutOf m Cp Ω *ᵥ v = m *ᵥ ((m ⊗ₖ (1 : Matrix H H ℂ)) *ᵥ
      fun q : (H × H) × H => ∑ p₂, ∑ x, Ω (q.1.1, p₂) () * Cp (q.1.2, q.2) (p₂, x) * v x) := by
  rw [endCutOf_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  congr 2
  funext q
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
  exact Finset.sum_comm

variable {m}
variable (hmul : ∀ a b, lh a * lh b = hatV lh (fun z => m z (a, b)))

include hmul in
theorem hatV_mul_mulVec (w : H × H → ℂ) : hatV lh (m *ᵥ w) = ∑ a, ∑ b, w (a, b) • (lh a * lh b) := by
  calc hatV lh (m *ᵥ w) = ∑ z, ∑ a, ∑ b, (w (a, b) * m z (a, b)) • lh z := by
        simp only [hatV, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_smul]
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [mul_comm]
    _ = ∑ a, ∑ b, ∑ z, (w (a, b) * m z (a, b)) • lh z := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ b, w (a, b) • (lh a * lh b) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [hmul, hatV, Finset.smul_sum]
        exact Finset.sum_congr rfl fun z _ => by rw [smul_smul]

omit [DecidableEq H] in
theorem sum_reorder4 {Mo : Type} [AddCommMonoid Mo] (X : H → H → H → H → Mo) :
    ∑ a, ∑ y₂, ∑ p, ∑ y₁, X a y₂ p y₁ = ∑ p, ∑ y₁, ∑ y₂, ∑ a, X a y₂ p y₁ := by
  calc ∑ a, ∑ y₂, ∑ p, ∑ y₁, X a y₂ p y₁ = ∑ y₂, ∑ a, ∑ p, ∑ y₁, X a y₂ p y₁ := Finset.sum_comm
    _ = ∑ y₂, ∑ p, ∑ a, ∑ y₁, X a y₂ p y₁ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ y₂, ∑ p, ∑ y₁, ∑ a, X a y₂ p y₁ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ p, ∑ y₂, ∑ y₁, ∑ a, X a y₂ p y₁ := Finset.sum_comm
    _ = ∑ p, ∑ y₁, ∑ y₂, ∑ a, X a y₂ p y₁ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

include hmul in
theorem hatV_mul_mul_mulVec (T : (H × H) × H → ℂ) :
    hatV lh (m *ᵥ ((m ⊗ₖ (1 : Matrix H H ℂ)) *ᵥ T)) =
      ∑ p, ∑ y₁, ∑ y₂, T ((p, y₁), y₂) • (lh p * lh y₁ * lh y₂) := by
  rw [hatV_mul_mulVec hmul]
  have e : ∀ a y₂, ((m ⊗ₖ (1 : Matrix H H ℂ)) *ᵥ T) (a, y₂) = ∑ p, ∑ y₁, m a (p, y₁) * T ((p, y₁), y₂) := by
    intro a y₂
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [e, Finset.sum_smul]
  rw [sum_reorder4 (fun a y₂ p y₁ => (m a (p, y₁) * T ((p, y₁), y₂)) • (lh a * lh y₂))]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
  have h2 := congrArg (fun A => A * lh y₂) (hmul p y₁)
  simp only [hatV, Finset.sum_mul, Matrix.smul_mul] at h2
  rw [h2, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_smul, mul_comm]

omit [DecidableEq H] in
theorem sum_three_hat (A B C : H → ℂ) :
    ∑ p, ∑ y₁, ∑ y₂, (A p * B y₁ * C y₂) • (lh p * lh y₁ * lh y₂) = hatV lh A * hatV lh B * hatV lh C := by
  rw [hatV, hatV, hatV, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y₂ _ => ?_
  rw [smul_mul_smul_comm, smul_mul_smul_comm]

omit [DecidableEq H] in
theorem sum_out2 {K A Mo : Type} [Fintype K] [Fintype A] [AddCommMonoid Mo] (F : H → K → A → Mo) :
    ∑ x, ∑ k, ∑ a, F x k a = ∑ k, ∑ a, ∑ x, F x k a := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [DecidableEq H] in
theorem sum_rev3H {Mo : Type} [AddCommMonoid Mo] {A B : Type} [Fintype A] [Fintype B] (F : H → A → B → Mo) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ b, ∑ a, F a b c := by
  calc ∑ a, ∑ b, ∑ c, F a b c = ∑ a, ∑ c, ∑ b, F a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, F a b c := Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ a, F a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem mul_kronOne_entry {A B C D : Type} [Fintype B] [Fintype C] [DecidableEq C] (M : Matrix A (B × C) ℂ)
    (N : Matrix B D ℂ) (a : A) (d : D) (c : C) :
    (M * (N ⊗ₖ (1 : Matrix C C ℂ))) a (d, c) = ∑ b, M a (b, c) * N b d := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem oneKron_mul_entry_apply {A B D E : Type} [Fintype A] [DecidableEq A] [Fintype D] (N : Matrix B D ℂ)
    (M : Matrix (A × D) E ℂ) (a : A) (b : B) (e : E) :
    (((1 : Matrix A A ℂ) ⊗ₖ N) * M) (a, b) e = ∑ d, N b d * M (a, d) e := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem kronOne_mul_entry {A B D E : Type} [Fintype A] [Fintype D] [DecidableEq D] (N : Matrix B A ℂ)
    (M : Matrix (A × D) E ℂ) (b : B) (d : D) (e : E) :
    ((N ⊗ₖ (1 : Matrix D D ℂ)) * M) (b, d) e = ∑ a, N b a * M (a, d) e := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem passageBlock_mulVec_apply {U Y : Type} [Fintype Y] (Pm : Matrix (Y × U) (U × Y) ℂ) (a k : U) (v : Y → ℂ)
    (y : Y) : (passageBlock Pm a k *ᵥ v) y = ∑ x, Pm (y, a) (k, x) * v x := rfl

/-- The column of ones. -/
abbrev onesCol' (H : Type) : Matrix H Unit ℂ := Matrix.of fun _ _ => 1

variable (horth : ∀ h h', ((lh h)ᴴ * lh h').trace = if h = h' then f⁻¹ else 0) (hf : f ≠ 0)

include horth hf hmul in
/-- **The end cut read through the matrices of the coordinates** (Section 15.12, Step 4): for the cup
`Ω = s (Z ⊗ P) m^* 𝟙` of the
centre `Z = i i^*`, cut by the vacuum `P` (`P J = J Pᵀ`, `(Z ⊗ 1) (P ⊗ P) m^* 𝟙 = (1 ⊗ Z) (P ⊗ P) m^* 𝟙`), and a
passage `C` natural for `Z`, the end cut `x ↦ m(m(Ω₁ ⊗ C(P Ω₂ ⊗ x)₁) ⊗ C(P Ω₂ ⊗ x)₂)` is read as
`x̂ ↦ s Σ_{a, a'} î_{a'}^* (β_{a a'} x)^ î_a`, `β = (1 ⊗ i^*) C (i ⊗ 1)` the passage compressed to the centre. -/
theorem hatV_endCutOf (hfr : star f = f) (hsum : ∑ h, lh h = 1) (hadj : ∀ h, ∃ c : H → ℂ, (lh h)ᴴ = hatV lh c)
    (Cb : Matrix (H × H) (H × H) ℂ) (P : Matrix H H ℂ) (i : Matrix H Xo ℂ) (s : ℂ)
    (hi : iᴴ * i = 1) (hPh : Pᴴ = P) (hPP : P * P = P) (hPi : P * i = i)
    (hnat : Cb * ((i * iᴴ) ⊗ₖ (1 : Matrix H H ℂ)) = ((1 : Matrix H H ℂ) ⊗ₖ (i * iᴴ)) * Cb)
    (hPJ : (P ⊗ₖ (1 : Matrix H H ℂ)) * (mᴴ * onesCol' H) = ((1 : Matrix H H ℂ) ⊗ₖ P) * (mᴴ * onesCol' H))
    (hsym : ((i * iᴴ) ⊗ₖ (1 : Matrix H H ℂ)) * ((P ⊗ₖ P) * (mᴴ * onesCol' H)) =
      ((1 : Matrix H H ℂ) ⊗ₖ (i * iᴴ)) * ((P ⊗ₖ P) * (mᴴ * onesCol' H)))
    (v : H → ℂ) :
    hatV lh (endCutOf m (Cb * (P ⊗ₖ (1 : Matrix H H ℂ))) (s • (((i * iᴴ) ⊗ₖ P) * (mᴴ * onesCol' H))) *ᵥ v) =
      s • ∑ a, ∑ a', (hatV lh (fun h => i h a'))ᴴ *
        hatV lh (passageBlock (((1 : Matrix H H ℂ) ⊗ₖ iᴴ) * Cb * (i ⊗ₖ (1 : Matrix H H ℂ))) a a' *ᵥ v) *
          hatV lh (fun h => i h a) := by
  set Z := i * iᴴ with hZ
  set β := ((1 : Matrix H H ℂ) ⊗ₖ iᴴ) * Cb * (i ⊗ₖ (1 : Matrix H H ℂ)) with hβ
  have hiP : iᴴ * P = iᴴ := by
    have := congrArg Matrix.conjTranspose hPi
    rwa [Matrix.conjTranspose_mul, hPh] at this
  have hZP : Z * P = Z := by rw [hZ, Matrix.mul_assoc, hiP]
  have hZi : Z * i = i := by rw [hZ, Matrix.mul_assoc, hi, Matrix.mul_one]
  -- the cup of the centre
  have hcup : (Z ⊗ₖ P) * (mᴴ * onesCol' H) = ((1 : Matrix H H ℂ) ⊗ₖ Z) * (mᴴ * onesCol' H) := by
    generalize mᴴ * onesCol' H = O at hPJ hsym ⊢
    have hPP' : (P ⊗ₖ P) * O = (P ⊗ₖ (1 : Matrix H H ℂ)) * O := by
      calc (P ⊗ₖ P) * O = (P ⊗ₖ (1 : Matrix H H ℂ)) * (((1 : Matrix H H ℂ) ⊗ₖ P) * O) := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
        _ = (P ⊗ₖ (1 : Matrix H H ℂ)) * O := by
            rw [← hPJ, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hPP, Matrix.one_mul]
    calc (Z ⊗ₖ P) * O = (Z ⊗ₖ (1 : Matrix H H ℂ)) * (((1 : Matrix H H ℂ) ⊗ₖ P) * O) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      _ = (Z ⊗ₖ (1 : Matrix H H ℂ)) * ((P ⊗ₖ P) * O) := by rw [← hPJ, hPP']
      _ = ((1 : Matrix H H ℂ) ⊗ₖ Z) * ((P ⊗ₖ P) * O) := hsym
      _ = ((1 : Matrix H H ℂ) ⊗ₖ Z) * (((1 : Matrix H H ℂ) ⊗ₖ P) * O) := by rw [hPP', hPJ]
      _ = ((1 : Matrix H H ℂ) ⊗ₖ Z) * O := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hZP]
  have hΩ : ∀ p₁ p₂, (s • ((Z ⊗ₖ P) * (mᴴ * onesCol' H))) (p₁, p₂) () =
      s * ∑ k, conjRead m (fun h => i h k) p₁ * i p₂ k := by
    intro p₁ p₂
    rw [Matrix.smul_apply, hcup, smul_eq_mul]
    congr 1
    simp only [hZ, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, Matrix.conjTranspose_apply, Matrix.of_apply, mul_one, conjRead, hostCupRead,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  -- the passage on the centre
  have hcab : Cb * (P ⊗ₖ (1 : Matrix H H ℂ)) * (i ⊗ₖ (1 : Matrix H H ℂ)) = ((1 : Matrix H H ℂ) ⊗ₖ i) * β := by
    calc Cb * (P ⊗ₖ (1 : Matrix H H ℂ)) * (i ⊗ₖ (1 : Matrix H H ℂ)) = Cb * (Z ⊗ₖ (1 : Matrix H H ℂ)) *
          (i ⊗ₖ (1 : Matrix H H ℂ)) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hPi, hZi]
      _ = ((1 : Matrix H H ℂ) ⊗ₖ i) * β := by
          rw [hnat, hβ, hZ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hcabE : ∀ k x y₁ y₂, ∑ p₂, (Cb * (P ⊗ₖ (1 : Matrix H H ℂ))) (y₁, y₂) (p₂, x) * i p₂ k =
      ∑ a, i y₂ a * β (y₁, a) (k, x) := by
    intro k x y₁ y₂
    have e := congrFun (congrFun hcab (y₁, y₂)) (k, x)
    rw [mul_kronOne_entry, oneKron_mul_entry_apply] at e
    exact e
  -- assemble
  rw [endCutOf_mulVec, hatV_mul_mul_mulVec hmul]
  set c : Xo → H → ℂ := fun k => conjRead m (fun h => i h k) with hc
  have hT : ∀ p₁ y₁ y₂, ∑ p₂, ∑ x, (s • ((Z ⊗ₖ P) * (mᴴ * onesCol' H))) (p₁, p₂) () *
      (Cb * (P ⊗ₖ (1 : Matrix H H ℂ))) (y₁, y₂) (p₂, x) * v x =
      s * ∑ k, ∑ a, c k p₁ * (passageBlock β a k *ᵥ v) y₁ * i y₂ a := by
    intro p₁ y₁ y₂
    simp only [hΩ]
    calc ∑ p₂, ∑ x, s * (∑ k, c k p₁ * i p₂ k) * (Cb * (P ⊗ₖ (1 : Matrix H H ℂ))) (y₁, y₂) (p₂, x) * v x
        = s * ∑ k, c k p₁ * ∑ x, (∑ p₂, (Cb * (P ⊗ₖ (1 : Matrix H H ℂ))) (y₁, y₂) (p₂, x) * i p₂ k) * v x := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [sum_rev3H]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p₂ _ => ?_
          ring
      _ = s * ∑ k, ∑ a, c k p₁ * (passageBlock β a k *ᵥ v) y₁ * i y₂ a := by
          simp only [hcabE, passageBlock_mulVec_apply, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => by ring
  have hT' : ∀ p₁ y₁ y₂, (∑ p₂, ∑ x, (s • ((Z ⊗ₖ P) * (mᴴ * onesCol' H))) (p₁, p₂) () *
      (Cb * (P ⊗ₖ (1 : Matrix H H ℂ))) (y₁, y₂) (p₂, x) * v x) • (lh p₁ * lh y₁ * lh y₂) =
      s • ∑ k, ∑ a, (c k p₁ * (passageBlock β a k *ᵥ v) y₁ * i y₂ a) • (lh p₁ * lh y₁ * lh y₂) := by
    intro p₁ y₁ y₂
    rw [hT, ← smul_smul, Finset.sum_smul]
    simp only [Finset.sum_smul]
  simp only [hT']
  simp only [← Finset.smul_sum]
  congr 1
  calc ∑ p, ∑ y₁, ∑ y₂, ∑ k, ∑ a, (c k p * (passageBlock β a k *ᵥ v) y₁ * i y₂ a) • (lh p * lh y₁ * lh y₂)
      = ∑ p, ∑ y₁, ∑ k, ∑ a, ∑ y₂, (c k p * (passageBlock β a k *ᵥ v) y₁ * i y₂ a) • (lh p * lh y₁ * lh y₂) :=
        Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun y₁ _ =>
          sum_out2 (fun y₂ k a => (c k p * (passageBlock β a k *ᵥ v) y₁ * i y₂ a) • (lh p * lh y₁ * lh y₂))
    _ = ∑ p, ∑ k, ∑ a, ∑ y₁, ∑ y₂, (c k p * (passageBlock β a k *ᵥ v) y₁ * i y₂ a) • (lh p * lh y₁ * lh y₂) :=
        Finset.sum_congr rfl fun p _ =>
          sum_out2 (fun y₁ k a => ∑ y₂, (c k p * (passageBlock β a k *ᵥ v) y₁ * i y₂ a) • (lh p * lh y₁ * lh y₂))
    _ = ∑ k, ∑ a, ∑ p, ∑ y₁, ∑ y₂, (c k p * (passageBlock β a k *ᵥ v) y₁ * i y₂ a) • (lh p * lh y₁ * lh y₂) :=
        sum_out2 (fun p k a => ∑ y₁, ∑ y₂, (c k p * (passageBlock β a k *ᵥ v) y₁ * i y₂ a) •
          (lh p * lh y₁ * lh y₂))
    _ = ∑ k, ∑ a, hatV lh (c k) * hatV lh (passageBlock β a k *ᵥ v) * hatV lh (fun h => i h a) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ =>
          sum_three_hat (c k) (passageBlock β a k *ᵥ v) (fun h => i h a)
    _ = ∑ a, ∑ a', (hatV lh (fun h => i h a'))ᴴ * hatV lh (passageBlock β a a' *ᵥ v) *
          hatV lh (fun h => i h a) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
        rw [hc, hatV_conjRead m horth hf hmul hfr hsum hadj]

end EndCut

section Kit

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] {M : pair.ShoreMatrices C finite S.charts}
  (d : FineCodeData M.X S.charts.right S.charts.left)

/-- **The matrix `ĥ = Q_ψ P_φ` of a coordinate `h = (ψ, φ)` of the host carrier** (the unital chart `f^{-1/2} χ`). -/
def lhH (h : FineCodeData.HostLabel pair.rightSupport pair.leftSupport) : Matrix (Fin q) (Fin q) ℂ :=
  loopHat d true ((hostEquiv d).symm h)

/-- The number `f = |S| |T| / q` of fine classes in a coarse class, as a complex number. -/
abbrev fC (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)) : ℂ :=
  ((fnum pair.rightSupport pair.leftSupport : ℝ) : ℂ)

theorem lhH_eq (h : FineCodeData.HostLabel pair.rightSupport pair.leftSupport) :
    lhH d h = fineColumnCorner S.charts.left h.1 * fineRowCorner S.charts.right h.2 := rfl

include S in
theorem fC_ne : fC pair ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (fnum_pos S.charts.right S.charts.left).ne'

theorem fC_star : star (fC pair) = fC pair := Complex.conj_ofReal _

theorem lhH_orth (h h' : FineCodeData.HostLabel pair.rightSupport pair.leftSupport) :
    ((lhH d h)ᴴ * lhH d h').trace = if h = h' then (fC pair)⁻¹ else 0 := by
  have e := doubledChart_isometry S.charts.right S.charts.left S.charts.rightForm S.charts.leftForm M.hadamard
    (Matrix.of fun u (_ : Unit) => if u = (h.1, h.2) then 1 else 0)
    (Matrix.of fun u (_ : Unit) => if u = (h'.1, h'.2) then 1 else 0)
  rw [doubledChart_single, doubledChart_single, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.trace_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (fnum_pos S.charts.right S.charts.left).le] at e
  rw [lhH_eq, lhH_eq]
  have hr : ((Matrix.of fun u (_ : Unit) => if u = (h.1, h.2) then (1 : ℂ) else 0)ᴴ *
      Matrix.of fun u (_ : Unit) => if u = (h'.1, h'.2) then (1 : ℂ) else 0) () () = if h = h' then 1 else 0 := by
    rw [Matrix.mul_apply]
    by_cases hh : h = h'
    · simp [hh]
    · simp [hh, Ne.symm hh]
  rw [hr, smul_eq_mul] at e
  by_cases hh : h = h'
  · rw [ite_eq_left hh] at e ⊢
    exact eq_inv_of_mul_eq_one_left (by rwa [mul_comm] at e)
  · rw [ite_eq_right hh] at e ⊢
    exact (mul_eq_zero.mp e).resolve_left (fC_ne (S := S))

theorem lhH_mul (a b : FineCodeData.HostLabel pair.rightSupport pair.leftSupport) :
    lhH d a * lhH d b = hatV (lhH d) (fun z => d.hostProductMat z (a, b)) := by
  rw [lhH_eq, lhH_eq, fineHostBasis_mul S.charts.right S.charts.left S.charts.rightForm S.charts.leftForm M.hadamard
    (a.1, a.2) (b.1, b.2), hatV, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a.1 (fun z₁ _ hz => Finset.sum_eq_zero fun z₂ _ => by
    rw [FineCodeData.hostProductMat_apply, ite_eq_right (fun h => hz h.1), zero_smul]) (by simp)]
  rw [Finset.sum_eq_single b.2 (fun z₂ _ hz => by
    rw [FineCodeData.hostProductMat_apply, ite_eq_right (fun h => hz h.2), zero_smul]) (by simp)]
  rw [FineCodeData.hostProductMat_apply, ite_eq_left ⟨rfl, rfl⟩, lhH_eq]
  congr 1
  show _ = (d.F.exchange false true).exchange _ _
  rw [d.twist]

theorem lhH_sum : ∑ h, lhH d h = 1 := by
  rw [← sum_loopHat d true]
  exact Fintype.sum_equiv (hostEquiv d).symm _ _ fun _ => rfl

theorem lhH_adj (h : FineCodeData.HostLabel pair.rightSupport pair.leftSupport) :
    ∃ c : FineCodeData.HostLabel pair.rightSupport pair.leftSupport → ℂ, (lhH d h)ᴴ = hatV (lhH d) c := by
  obtain ⟨-, -, hC, hD, -, -⟩ := pair.classRefinement M.hadamard S.charts
  have hrange := doubledChart_range S.charts.right S.charts.left S.charts.rightForm S.charts.leftForm M.hadamard hC hD
  have hs : (((Real.sqrt (fnum pair.rightSupport pair.leftSupport)) : ℝ) : ℂ) ≠ 0 := by
    have := Real.sqrt_pos.mpr (fnum_pos S.charts.right S.charts.left)
    exact_mod_cast this.ne'
  have hmem : lhH d h ∈ doubledAlgebra S.charts.right S.charts.left := by
    have h1 := (hrange (doubledChart S.charts.right S.charts.left
      (Matrix.of fun u (_ : Unit) => if u = (h.1, h.2) then 1 else 0))).2 ⟨_, rfl⟩
    rw [doubledChart_single] at h1
    have h2 := (doubledAlgebra S.charts.right S.charts.left).smul_mem
      ((((Real.sqrt (fnum pair.rightSupport pair.leftSupport)) : ℝ) : ℂ))⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hs, one_smul, ← lhH_eq] at h2
  obtain ⟨w, hw⟩ := (hrange _).1 (doubledAlgebra_conjTranspose_mem S.charts.right S.charts.left S.charts.rightForm
    hC hD hmem)
  refine ⟨fun u => fineHostRoot pair.rightSupport pair.leftSupport * w u (), ?_⟩
  rw [← hw, doubledChart, fineHostMat, hatV, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.refl _) _ _ fun u => ?_
  rw [smul_smul, lhH_eq]
  rfl

end Kit

section CutFacts

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  (c : FineCut d)

theorem hUnit_eq_ones : hUnit c = onesCol' (FineCodeData.HostLabel S T) := by
  rw [hUnit, SymPlGH.Paper.Section15.FineCut.mat_cHostUnit c]
  ext ⟨a, b⟩ u
  simp [columnTensor_apply, onesCol]

/-- **The matrix of the end cut through the passage of the vacuum on the carriers.** -/
theorem mat_cEndCutPass (s : ℂ) :
    PassedCarrier.mat (c.cEndCutPass s) = endCutOf (hMul c) (hCab c * (hVac c ⊗ₖ (1 : Matrix _ _ ℂ)))
      (s • ((Section15.FineCut.natZ c ⊗ₖ hVac c) * ((hMul c)ᴴ * onesCol' (FineCodeData.HostLabel S T)))) := by
  have hΩ : (Section15.FineCut.natZ c ⊗ₖ hVac c) * ((hMul c)ᴴ * onesCol' (FineCodeData.HostLabel S T)) =
      ((Section15.FineCut.loopMat c * Section15.FineCut.natE c) ⊗ₖ hVac c) * (hMul c)ᴴ * hUnit c := by
    rw [Section15.FineCut.natZ_eq_loop c, hUnit_eq_ones c, Matrix.mul_assoc]
  rw [hΩ]
  rfl

end CutFacts

section CutCup

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  (c : FineCut d)

theorem hMul_eq_loopMul (z a b : FineCodeData.HostLabel S T) :
    hMul c z (a, b) = loopMul d true ((hostEquiv d).symm z) ((hostEquiv d).symm a, (hostEquiv d).symm b) := by
  rw [loopMul_eq_cHostMul c]
  show hMul c z (a, b) = hMul c ((hostEquiv d) ((hostEquiv d).symm z))
    ((hostEquiv d) ((hostEquiv d).symm a), (hostEquiv d) ((hostEquiv d).symm b))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem hVac_eq_gradeZero (a b : FineCodeData.HostLabel S T) :
    hVac c a b = gradeZeroProj d (loopWord true) ((hostEquiv d).symm a) ((hostEquiv d).symm b) := by
  rw [gradeZeroProj_eq_cVacE c]
  show hVac c a b = hVac c ((hostEquiv d) ((hostEquiv d).symm a)) ((hostEquiv d) ((hostEquiv d).symm b))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem cupCol_apply (r t : FineCodeData.HostLabel S T) (u : Unit) :
    ((hMul c)ᴴ * onesCol' (FineCodeData.HostLabel S T)) (r, t) u =
      loopCupV d true ((hostEquiv d).symm r) ((hostEquiv d).symm t) := by
  rw [← loopMul_adj_ones]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, mul_one]
  exact Fintype.sum_equiv (hostEquiv d).symm _ _ fun x => by rw [hMul_eq_loopMul]

/-- **The cup of the host commutes with the vacuum**: `(P ⊗ 1) m^* 𝟙 = (1 ⊗ P) m^* 𝟙` (`P J = J Pᵀ`). -/
theorem cup_vac_comm :
    (hVac c ⊗ₖ (1 : Matrix _ _ ℂ)) * ((hMul c)ᴴ * onesCol' (FineCodeData.HostLabel S T)) =
      ((1 : Matrix _ _ ℂ) ⊗ₖ hVac c) * ((hMul c)ᴴ * onesCol' (FineCodeData.HostLabel S T)) := by
  ext ⟨r, t⟩ u
  rw [kronOne_mul_entry, oneKron_mul_entry_apply]
  have h1 := congrFun (congrFun (loopCupV_comm d true) ((hostEquiv d).symm r)) ((hostEquiv d).symm t)
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at h1
  calc ∑ a, hVac c r a * ((hMul c)ᴴ * onesCol' (FineCodeData.HostLabel S T)) (a, t) u
      = ∑ w, gradeZeroProj d (loopWord true) ((hostEquiv d).symm r) w * loopCupV d true w ((hostEquiv d).symm t) :=
        Fintype.sum_equiv (hostEquiv d).symm _ _ fun a => by rw [hVac_eq_gradeZero, cupCol_apply]
    _ = ∑ w, loopCupV d true ((hostEquiv d).symm r) w * gradeZeroProj d (loopWord true) ((hostEquiv d).symm t) w := h1
    _ = ∑ b, hVac c t b * ((hMul c)ᴴ * onesCol' (FineCodeData.HostLabel S T)) (r, b) u :=
        (Fintype.sum_equiv (hostEquiv d).symm _ _ fun b => by
          rw [hVac_eq_gradeZero, cupCol_apply, mul_comm]).symm

end CutCup

section CellEndCut

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] {M : pair.ShoreMatrices C finite S.charts}
  {d : FineCodeData M.X S.charts.right S.charts.left} (c : FineCut d)

include S in
/-- **The end cut through the passage of the vacuum, read through the matrices of the coordinates of the host**
(Section 15.12, Step 4; Lemma 15.69): for an isometry `i` onto the centre `Z = natZ`,
`(E x)^ = s Σ_{a, a'} î_{a'}^* (β_{a a'} x)^ î_a`, `β = (1 ⊗ i^*) C (i ⊗ 1)` the host cable compressed
to the centre. -/
theorem hatV_cEndCutPass (s : ℂ) {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    (i : Matrix (FineCodeData.HostLabel pair.rightSupport pair.leftSupport) Xo ℂ) (hi : iᴴ * i = 1)
    (hZ : i * iᴴ = Section15.FineCut.natZ c)
    (v : FineCodeData.HostLabel pair.rightSupport pair.leftSupport → ℂ) :
    hatV (lhH d) (PassedCarrier.mat (c.cEndCutPass s) *ᵥ v) =
      s • ∑ a, ∑ a', (hatV (lhH d) (fun h => i h a'))ᴴ *
        hatV (lhH d) (passageBlock (((1 : Matrix _ _ ℂ) ⊗ₖ iᴴ) * hCab c * (i ⊗ₖ (1 : Matrix _ _ ℂ))) a a' *ᵥ v) *
          hatV (lhH d) (fun h => i h a) := by
  have hm : hMul c = d.hostProductMat := Section15.FineCut.mat_cHostMul c
  have hmul : ∀ a b, lhH d a * lhH d b = hatV (lhH d) (fun z => hMul c z (a, b)) := by
    intro a b; rw [hm]; exact lhH_mul d a b
  have hPi : hVac c * i = i := by
    have h1 : hVac c * (i * iᴴ) = i * iᴴ := by rw [hZ]; exact Section15.FineCut.natE_natZ c
    calc hVac c * i = hVac c * (i * iᴴ) * i := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hi, Matrix.mul_one]
      _ = i := by rw [h1, Matrix.mul_assoc, hi, Matrix.mul_one]
  have hnat : hCab c * ((i * iᴴ) ⊗ₖ (1 : Matrix _ _ ℂ)) = ((1 : Matrix _ _ ℂ) ⊗ₖ (i * iᴴ)) * hCab c := by
    rw [hZ]; exact Section15.FineCut.cable_natZ c
  rw [mat_cEndCutPass c s, ← hZ]
  have hsym := cup_natZ_symm c
  rw [hUnit_eq_ones c, ← hZ] at hsym
  exact hatV_endCutOf hmul (lhH_orth (S := S) d) (fC_ne (S := S)) fC_star (lhH_sum d) (lhH_adj d) (hCab c) (hVac c)
    i s hi
    (hVac_herm c) (hVac_idem c) hPi hnat (cup_vac_comm c) hsym v

end CellEndCut

section Bundle

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Structure

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

/-- **The matrices of the centre on `V`** (the unital chart): the element `x` of the centre acts by
`x̂ = Σ_w ι(w, x) ŵ`, `ŵ = Q_ψ P_φ`, `ι` the inclusion of the centre into the doubled wire. -/
def centreHat (hpc : IsPlace M bundleSort pc) (x : (centreBundle M xfer roots conj keep positive d hpc).X.Xo) :
    Matrix (Fin q) (Fin q) ℂ :=
  ∑ w, (centreBundle M xfer roots conj keep positive d hpc).X.incl w x • loopHat d true w

/-- **The slices of the labels of the bundle of the centre** (Lemma 15.69): the matrices by which the labels of the
bundle of the centre act on the dual leg, the centre acting through its own product (CA3), so that its unit acts as
the identity: `ς_t = c^{-1/2} σ_t`, `σ_t` the action of the lift through `ψ` with the matrices `x̂` of the centre at
the junction (`liftDualSlices`) and `c` the Gram of the product of the centre. -/
def centreBundleSlices (hpc : IsPlace M bundleSort pc)
    (t : (centreBundle M xfer roots conj keep positive d hpc).base.Λ.L) :
    Matrix (strType q [false]) (strType q [false]) ℂ :=
  liftDualSlices (centreBundle M xfer roots conj keep positive d hpc).base
    ((((Real.sqrt (centreScale M xfer roots conj keep positive d hpc)) : ℝ) : ℂ))⁻¹
    (centreHat M xfer roots conj keep positive d hpc) t

/-- The inclusion of the centre read on the coordinates of the host carrier. -/
abbrev centreInclH (hpc : IsPlace M bundleSort pc) :
    Matrix (FineCodeData.HostLabel pair.rightSupport pair.leftSupport)
      (centreBundle M xfer roots conj keep positive d hpc).X.Xo ℂ :=
  Matrix.of fun h x => (centreBundle M xfer roots conj keep positive d hpc).X.incl ((hostEquiv d).symm h) x

theorem centreHat_eq (hpc : IsPlace M bundleSort pc) (x : (centreBundle M xfer roots conj keep positive d hpc).X.Xo) :
    centreHat M xfer roots conj keep positive d hpc x =
      hatV (lhH d) (fun h => centreInclH M xfer roots conj keep positive d hpc h x) := by
  unfold centreHat hatV lhH
  exact Fintype.sum_equiv (hostEquiv d) _ _ fun w => by simp

theorem centreInclH_iso (hpc : IsPlace M bundleSort pc) :
    (centreInclH M xfer roots conj keep positive d hpc)ᴴ * centreInclH M xfer roots conj keep positive d hpc = 1 := by
  rw [← (centreBundle M xfer roots conj keep positive d hpc).X.iso]
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  exact Fintype.sum_equiv (hostEquiv d).symm _ _ fun _ => rfl

theorem centreInclH_proj (hpc : IsPlace M bundleSort pc) (c : FineCut d) :
    centreInclH M xfer roots conj keep positive d hpc * (centreInclH M xfer roots conj keep positive d hpc)ᴴ =
      Section15.FineCut.natZ c := by
  have h := centreRange_range (M := M) (d := d) (sort := bundleSort) (pc := pc)
    (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T)) xfer conj keep
  rw [centreProj_eq_cutNatZ c] at h
  ext a b
  have e := congrFun (congrFun h ((hostEquiv d).symm a)) ((hostEquiv d).symm b)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply] at e
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  exact e

end Bundle

section Count

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Structure

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

/-- **The passage of the centre through the doubled wire, read on the host carrier** (Lemmas 15.61, 15.63): the
block of the
compressed passage `c_{X,𝖢}` is the block of the host cable compressed to the centre. -/
theorem centre_loopCross_block (hpc : IsPlace M bundleSort pc) (c : FineCut d)
    (a a' : (centreBundle M xfer roots conj keep positive d hpc).X.Xo) (w w' : stringWire d (loopWord true)) :
    passageBlock ((centreBundle M xfer roots conj keep positive d hpc).X.loopCross true) a a' w w' =
      passageBlock (((1 : Matrix _ _ ℂ) ⊗ₖ (centreInclH M xfer roots conj keep positive d hpc)ᴴ) * hCab c *
        (centreInclH M xfer roots conj keep positive d hpc ⊗ₖ (1 : Matrix _ _ ℂ))) a a'
        (hostEquiv d w) (hostEquiv d w') := by
  unfold passageBlock GradeZeroRange.loopCross
  rw [Matrix.mul_assoc, Matrix.mul_assoc, oneKron_mul_entry_apply, oneKron_mul_entry_apply]
  simp only [mul_kronOne_entry]
  rw [show stringCross d (centreBundle M xfer roots conj keep positive d hpc).X.word (loopWord true) =
    loopCross d true from rfl, loopCross_eq_cHostCable c]
  refine Fintype.sum_equiv (hostEquiv d) _ _ fun v => ?_
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Equiv.symm_apply_apply]
  congr 1
  refine Fintype.sum_equiv (hostEquiv d) _ _ fun v' => ?_
  simp only [Matrix.of_apply, Equiv.symm_apply_apply]
  rfl

theorem centre_block_hat (hpc : IsPlace M bundleSort pc) (c : FineCut d)
    (a a' : (centreBundle M xfer roots conj keep positive d hpc).X.Xo) (Y : Matrix (Fin q) (Fin q) ℂ) :
    ∑ w, (passageBlock ((centreBundle M xfer roots conj keep positive d hpc).X.loopCross true) a a' *ᵥ
        (fun w : stringWire d chartWord => (fnum pair.rightSupport pair.leftSupport : ℂ) *
          ∑ i, ∑ j, star (loopHat d true w i j) * Y i j)) w • loopHat d true w =
      hatV (lhH d) (passageBlock (((1 : Matrix _ _ ℂ) ⊗ₖ (centreInclH M xfer roots conj keep positive d hpc)ᴴ) *
        hCab c * (centreInclH M xfer roots conj keep positive d hpc ⊗ₖ (1 : Matrix _ _ ℂ))) a a' *ᵥ
          coefV (lhH d) (fC pair) Y) := by
  have hl : ∀ w, lhH d (hostEquiv d w) = loopHat d true w := fun w => by simp [lhH]
  unfold hatV
  refine Fintype.sum_equiv (hostEquiv d) _ _ fun w => ?_
  rw [hl]
  congr 1
  simp only [Matrix.mulVec, dotProduct]
  refine Fintype.sum_equiv (hostEquiv d) _ _ fun w' => ?_
  rw [centre_loopCross_block M xfer roots conj keep positive d hpc c a a' w w']
  congr 1
  rw [coefV, trace_conjTranspose_mul_apply, hl, Finset.sum_comm]

/-- **Lemma 15.69, the first count for the bundle of the centre, as the trace of the end cut** (Section 15.12, Steps 4
and 6): the
slices `ς_t` of the labels of the bundle of the centre have `Σ_t |tr ς_t|² = tr E`, `E` the end cut through the
passage of the vacuum on the carrier of the host at the scale `k² d_B`. -/
theorem centreBundleSlices_mapTrace (lxfer : LocalToFine D period M.X hl hr) (hpc : IsPlace M bundleSort pc)
    (c : FineCut d) :
    ∑ t, star (centreBundleSlices M xfer roots conj keep positive d hpc t).trace *
        (centreBundleSlices M xfer roots conj keep positive d hpc t).trace =
      (PassedCarrier.mat (c.cEndCutPass (((c.vacuum.k : ℂ)) ^ 2 * (c.vacuum.V.dB : ℂ)))).trace := by
  set α : ℂ := ((Real.sqrt (centreScale M xfer roots conj keep positive d hpc) : ℝ) : ℂ)⁻¹ with hα
  have hs : α * star α = ((c.vacuum.k : ℂ)) ^ 2 * (c.vacuum.V.dB : ℂ) := by
    rw [← centreScale_inv_eq M xfer roots conj keep positive d hpc c]
    have hpos := centreScale_pos M xfer roots conj keep positive d hpc
    rw [hα, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hpos.le]
  rw [← hs]
  set σ := centreBundleSlices M xfer roots conj keep positive d hpc with hσ
  set lh' : FineCodeData.HostLabel pair.rightSupport pair.leftSupport → Matrix (strType q [false])
    (strType q [false]) ℂ := fun h => legRead (lhH d h) with hlh'
  have hhat : ∀ v, hatV lh' v = legRead (hatV (lhH d) v) := by
    intro v
    simp only [hatV, hlh', legRead_sum, legRead_smul]
  have hcoef : ∀ K : Matrix (strType q [false]) (strType q [false]) ℂ,
      coefV lh' (fC pair) K = coefV (lhH d) (fC pair) (vdMat K) := by
    intro K
    funext h
    simp only [coefV, hlh']
    rw [← legRead_vdMat K, legRead_conjTranspose, legRead_mul, trace_legRead, vdMat_legRead]
  have horth' : ∀ h h', ((lh' h)ᴴ * lh' h').trace = if h = h' then (fC pair)⁻¹ else 0 := by
    intro h h'
    simp only [hlh']
    rw [legRead_conjTranspose, legRead_mul, trace_legRead]
    exact lhH_orth (S := S) d h h'
  have hΦ : ∀ K : Matrix (strType q [false]) (strType q [false]) ℂ, (∑ t, σ t * K * (σ t)ᴴ)ᵀ =
      legRead (hatV (lhH d) (PassedCarrier.mat (c.cEndCutPass (α * star α)) *ᵥ
        coefV (lhH d) (fC pair) (vdMat K)ᵀ)) := by
    intro K
    have h1 := liftDualSlices_channel_closed_transpose hpc (centreBundle M xfer roots conj keep positive d hpc).base
      (longerHostHyps M xfer roots conj keep positive d bundleSort hpc
        (centreBundle M xfer roots conj keep positive d hpc).X) α
      (centreHat M xfer roots conj keep positive d hpc) K
    rw [hσ]
    unfold centreBundleSlices
    rw [h1]
    refine congrArg legRead ?_
    simp only [hostLegMat_block_dualLeg xfer roots conj keep positive lxfer hpc
      (centreBundle M xfer roots conj keep positive d hpc).X K,
      centre_block_hat M xfer roots conj keep positive d hpc c, centreHat_eq M xfer roots conj keep positive d hpc]
    exact (hatV_cEndCutPass (S := S) c (α * star α) (centreInclH M xfer roots conj keep positive d hpc)
      (centreInclH_iso M xfer roots conj keep positive d hpc)
      (centreInclH_proj M xfer roots conj keep positive d hpc c) _).symm
  rw [sum_normSq_trace_eq_mapTrace]
  refine mapTrace_of_hatV horth' (fC_ne (S := S)) (fun K => ∑ t, σ t * K * (σ t)ᴴ) _ fun K => ?_
  have hT : vdMat Kᵀ = (vdMat K)ᵀ := by ext a b; rfl
  rw [hΦ, hhat, hcoef, hT]
  rfl

end Count

end SymPlGH.Paper.Section15Steps

namespace SymPlGH.Paper.Section15

namespace RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Record.RNatCell SymPlGH.Paper.Section15Steps

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)

set_option quotPrecheck false

set_option hygiene false in
local notation "ZB" => centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)

variable (hper : 2 < period) (Hg : CellLetterData Yc Yc.gradeWordCode Yc.gradeLetterPasses)
  (Hz : CellLetterData Yc (zWordCode Yc) (centreLetterPasses Yc)) (comp : Fin 2 → CellSortCode Yc) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Yc (Yc.cellSorts Hg Hz comp (.comp j)).K (Yc.cellSorts Hg Hz comp (.comp j)).Pw (kc j))

set_option hygiene false in
local notation "DtS" => cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)

set_option hygiene false in
local notation "GZ" => ((FineCut.centreCornerAt Yc.jFineCut).centreRefinedCut
  ((FineCut.centreCornerAt Yc.jFineCut).realizable (FineCut.readersRealizable _))
  (FineCut.summandBalanced Yc.jFineCut)).cutAlg.G

set_option hygiene false in
local notation "ςB" => centreBundleSlices Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror

/-- **The first count for the bundle of the centre, as the trace of the end cut** (Section 15.12, Steps 4 and 6): at
the cell, the
slices of the labels of the bundle of the centre at a place have `Σ_t |tr ς_t|² = tr E`, `E` the end cut through
the passage of the vacuum on the carrier of the host at the scale `k² d_B`. -/
theorem centreBundle_firstCount_endCut {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ}
    (hpc : IsPlace Yc.M bundleSort pc) :
    ∑ t, star (ςB hpc t).trace * (ςB hpc t).trace =
      (PassedCarrier.mat (Yc.jFineCut.cEndCutPass Yc.jEndScale)).trace :=
  centreBundleSlices_mapTrace Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
    Yc.jFineCut

open Classical in
set_option maxHeartbeats 4000000 in
/-- **Lemma 15.69, the first count, for the bundle of the centre** (Lemma 15.17(b)). At the cell, at a place of the
lists of one label of each side, let `ς_t` be the matrices by which the vectors of an orthonormal basis of the labels
of the bundle of the centre act on the leg when the centre acts through its own product (CA3), its unit acting as
the identity: the labels act through the lift `ψ`, the elements of the centre at the junction by their matrices on
the leg (`centreBundleSlices`, on the dual leg; on `V` the label acts by the transpose, with the same trace). For
every orthonormal basis of the labels of the bundle, given by a unitary change `U` of coordinates,
`Σ_t |tr ς_t|² = d ct` with `ct = |Γ₀| |S| |T| / (d |Γ|)`; on the leg and on the dual leg. -/
theorem centreBundle_firstCount (L : CrossLaws (DtS)) (a : Fin (ZB).r)
    {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc) :
    (∀ (ι : Type) [Fintype ι]
      (U : Matrix (centreBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc).base.Λ.L ι ℂ),
      U * Uᴴ = 1 →
      ∑ t, star (∑ z, U z t • ςB hpc z).trace * (∑ z, U z t • ςB hpc z).trace =
        (Yc.hostDB : ℂ) * (((Finset.univ.filter fun g => g ∈ summandStabilizer (ZB) a).card : ℂ) *
          ((pair.rightSupport.card : ℂ) * pair.leftSupport.card) /
          ((Yc.hostDB : ℂ) * (Fintype.card (GZ) : ℂ)))) ∧
    (∀ (ι : Type) [Fintype ι]
      (U : Matrix (centreBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc).base.Λ.L ι ℂ),
      U * Uᴴ = 1 →
      ∑ t, star ((∑ z, U z t • ςB hpc z)ᵀ).trace * ((∑ z, U z t • ςB hpc z)ᵀ).trace =
        (Yc.hostDB : ℂ) * (((Finset.univ.filter fun g => g ∈ summandStabilizer (ZB) a).card : ℂ) *
          ((pair.rightSupport.card : ℂ) * pair.leftSupport.card) /
          ((Yc.hostDB : ℂ) * (Fintype.card (GZ) : ℂ)))) := by
  have main : ∀ (ι : Type) [Fintype ι]
      (U : Matrix (centreBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc).base.Λ.L ι ℂ),
      U * Uᴴ = 1 →
      ∑ t, star (∑ z, U z t • ςB hpc z).trace * (∑ z, U z t • ςB hpc z).trace =
        (Yc.hostDB : ℂ) * (((Finset.univ.filter fun g => g ∈ summandStabilizer (ZB) a).card : ℂ) *
          ((pair.rightSupport.card : ℂ) * pair.leftSupport.card) /
          ((Yc.hostDB : ℂ) * (Fintype.card (GZ) : ℂ))) := by
    intro ι _ U hU
    rw [sum_normSq_trace_unitary _ U hU, centreBundle_firstCount_endCut Yc hpc,
      ← firstCount_eq_endCutTrace Yc hper Hg Hz comp kc Dd L 0]
    exact (pieces_b_grades Yc hper Hg Hz comp kc Dd L a).2.2.2.2.2 0
  exact ⟨main, fun ι _ U hU =>
    (Finset.sum_congr rfl fun t _ => by rw [Matrix.trace_transpose]).trans (main ι U hU)⟩

end RNatCell

end SymPlGH.Paper.Section15
