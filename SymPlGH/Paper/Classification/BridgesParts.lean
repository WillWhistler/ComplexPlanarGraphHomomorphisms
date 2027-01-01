module

public import SymPlGH.Statement.Classification
public import SymPlGH.Paper.NormalForm.Multiplicities
public import SymPlGH.Paper.NormalForm.TypesForm

/-!
# Every normal form has a Hadamard part

For multiplicities `n` that are positive, depend only on the magnitude and keep
every nonzero profile of bit vector `0` from cancelling (they exist over the
algebraic numbers, `exists_admissibleMultiplicities`), the twins at bit vector
`0` with the twin `k` taken `n_k` times form a Hadamard part. Its sums of
powers at degree `d` are `ε d a` times the number `∑_ρ n(ρ) (π d) ρ`, which is
not zero unless every twin class vanishes at `d`. The colours are renumbered to
`Fin r`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Classification

open PlanarCounting.Statement SymPlGH.Paper

variable {bits order : ℕ}

theorem IsRootOfUnity.isOfFinOrder {z : Qbar} (h : SymPlGH.Classification.IsRootOfUnity z) : IsOfFinOrder z := by
  obtain ⟨n, hn, h⟩ := h
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, h⟩

theorem isRootOfUnity_of_isOfFinOrder {z : Qbar} (h : IsOfFinOrder z) : SymPlGH.Classification.IsRootOfUnity z :=
  isOfFinOrder_iff_pow_eq_one.1 h

theorem profile_eq_phaseProfile {e m t : ℕ} (magnitude : Fin t → Qbar)
    (phase : (Fin e → Fin 2) → Fin m → Fin t → Qbar) (s : Fin e → Fin 2) (a : Fin m) (d : ℕ) :
    profile magnitude phase s a d = phaseProfile phase magnitude s a d := rfl

theorem sign_zero {e : ℕ} (b : Fin e → Bool) : sign b 0 = 1 :=
  Finset.prod_eq_one fun j _ => by simp

/-! ### The power sums of the twins with multiplicities -/

namespace Twins

variable (T : Twins bits order)

/-- With admissible multiplicities, `∑_k n_k θ_{(0,a,k)}^d = ε d a * ∑_ρ n(ρ) (π d) ρ`. -/
theorem sum_mul_pow_zero {n : Fin T.count → ℕ}
    (hn : AdmissibleMultiplicities T.phase T.magnitude n) (a : Fin order) (d : ℕ) :
    ∑ k, (n k : Qbar) * T.phase 0 a k ^ d =
      T.multiplier d a * profileForm T.magnitude n (T.profileVector d) := by
  rw [sum_mul_pow_eq_profileForm T.phase T.magnitude n hn.2.1 0 a d, ← profile_eq_phaseProfile,
    T.laws, sign_zero, one_mul, profileForm_smul]

/-- The number `∑_ρ n(ρ) (π d) ρ` is not zero at a degree at which some twin
class does not vanish. -/
theorem profileForm_ne_zero {n : Fin T.count → ℕ}
    (hn : AdmissibleMultiplicities T.phase T.magnitude n) {d : ℕ} (hd : ¬ T.Vanishes d) :
    profileForm T.magnitude n (T.profileVector d) ≠ 0 := by
  intro h0
  refine hd fun s a => ?_
  rw [T.laws]
  by_cases hε : T.multiplier d a = 0
  · rw [hε, mul_zero, zero_smul]
  by_cases hπ : T.profileVector d = 0
  · rw [hπ, smul_zero]
  exfalso
  obtain ⟨ρ, hρ⟩ := Function.ne_iff.1 hπ
  refine hn.2.2 a d ?_ ?_
  · rw [← profile_eq_phaseProfile, T.laws, sign_zero, one_mul]
    intro h
    exact mul_ne_zero hε hρ (by simpa using congrFun h ρ)
  · rw [T.sum_mul_pow_zero hn, h0, mul_zero]

end Twins

/-! ### Copies of the twins, numbered -/

/-- The copies of the twins, `n_k` of the twin `k`, numbered. -/
def copyEquiv {t : ℕ} (n : Fin t → ℕ) : Fin (∑ k, n k) ≃ Σ k : Fin t, Fin (n k) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

theorem sum_copyEquiv_pow {m t : ℕ} (n : Fin t → ℕ) (θ : Fin m → Fin t → Qbar) (a : Fin m)
    (d : ℕ) : ∑ j, θ a (copyEquiv n j).1 ^ d = ∑ k, (n k : Qbar) * θ a k ^ d := by
  rw [(copyEquiv n).sum_comp (fun x => θ a x.1 ^ d), Fintype.sum_sigma]
  simp

theorem sum_pos_of_pos {t : ℕ} (ht : 0 < t) {n : Fin t → ℕ} (hn : ∀ k, 0 < n k) :
    0 < ∑ k, n k :=
  Finset.sum_pos (fun k _ => hn k) ⟨⟨0, ht⟩, Finset.mem_univ _⟩

/-- The twinned matrix `θ (a, j) θ (a', j') H a a'` on `Fin (m * N)`, the colour
`i` read as the pair `finProdFinEquiv.symm i`. -/
def twinnedMatrix {m N : ℕ} (H : Fin m → Fin m → Qbar) (ψ : Fin m → Fin N → Qbar) :
    Fin (m * N) → Fin (m * N) → Qbar :=
  fun x y => ψ (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 *
    ψ (finProdFinEquiv.symm y).1 (finProdFinEquiv.symm y).2 *
    H (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm y).1

/-- The twinned matrix as a matrix with twins, scalar one. -/
def twinnedMatrixTwinned {m N : ℕ} (hN : 0 < N) (H : Fin m → Fin m → Qbar)
    (ψ : Fin m → Fin N → Qbar) (hψ : ∀ a k, SymPlGH.Classification.IsRootOfUnity (ψ a k)) :
    Twinned H (twinnedMatrix H ψ) where
  twins := N
  twins_pos := hN
  colour := finProdFinEquiv.symm
  scale := 1
  scale_ne_zero := one_ne_zero
  phase := ψ
  phase_root := hψ
  entry := fun a k a' k' => by simp [twinnedMatrix]

/-- The rectangular twinned matrix `α (a, j) β (a', j') H a a'`. -/
def twinnedBlockMatrix {m N N' : ℕ} (H : Fin m → Fin m → Qbar) (α : Fin m → Fin N → Qbar)
    (β : Fin m → Fin N' → Qbar) : Fin (m * N) → Fin (m * N') → Qbar :=
  fun x y => α (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 *
    β (finProdFinEquiv.symm y).1 (finProdFinEquiv.symm y).2 *
    H (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm y).1

/-- The rectangular twinned matrix as a block with twins, scalar one. -/
def twinnedBlockMatrixTwinned {m N N' : ℕ} (hN : 0 < N) (hN' : 0 < N')
    (H : Fin m → Fin m → Qbar) (α : Fin m → Fin N → Qbar) (β : Fin m → Fin N' → Qbar)
    (hα : ∀ a k, SymPlGH.Classification.IsRootOfUnity (α a k)) (hβ : ∀ a k, SymPlGH.Classification.IsRootOfUnity (β a k)) :
    TwinnedBlock H (twinnedBlockMatrix H α β) where
  rowTwins := N
  colTwins := N'
  rowTwins_pos := hN
  colTwins_pos := hN'
  rowColour := finProdFinEquiv.symm
  colColour := finProdFinEquiv.symm
  scale := 1
  scale_ne_zero := one_ne_zero
  rowPhase := α
  colPhase := β
  rowPhase_root := hα
  colPhase_root := hβ
  entry := fun a k a' k' => by simp [twinnedBlockMatrix]

namespace Twins

variable (T : Twins bits order)

/-- The phases of the copies: the copy `j` of the twin `k` at index `a` has the
phase `θ (0, a, k)`. -/
def copyPhase (n : Fin T.count → ℕ) (a : Fin order) (j : Fin (∑ k, n k)) : Qbar :=
  T.phase 0 a (copyEquiv n j).1

theorem copyPhase_root (n : Fin T.count → ℕ) (a : Fin order) (j : Fin (∑ k, n k)) :
    SymPlGH.Classification.IsRootOfUnity (T.copyPhase n a j) :=
  T.phase_root _ _ _

theorem copy_pos {n : Fin T.count → ℕ} (hn : AdmissibleMultiplicities T.phase T.magnitude n) :
    0 < ∑ k, n k :=
  sum_pos_of_pos T.count_pos hn.1

/-- The copies have the power sums of a Hadamard part, with the numbers
`∑_ρ n(ρ) (π d) ρ`. -/
theorem hasPowerSums_copyPhase {n : Fin T.count → ℕ}
    (hn : AdmissibleMultiplicities T.phase T.magnitude n) :
    T.HasPowerSums (T.copyPhase n) fun d => profileForm T.magnitude n (T.profileVector d) := by
  refine ⟨fun d hd => T.profileForm_ne_zero hn hd, fun d a => ?_⟩
  rw [show (∑ j, T.copyPhase n a j ^ d) = ∑ j, T.phase 0 a (copyEquiv n j).1 ^ d from rfl,
    sum_copyEquiv_pow n (T.phase 0) a d, T.sum_mul_pow_zero hn, mul_comm]

theorem exists_admissible : ∃ n, AdmissibleMultiplicities T.phase T.magnitude n :=
  exists_admissibleMultiplicities T.phase T.magnitude fun s a k =>
    (T.phase_root s a k).isOfFinOrder

end Twins

/-! ### Existence of Hadamard parts -/

/-- The Hadamard part of a normal form with admissible multiplicities `n`,
on `Fin r`. -/
def NormalForm.partOf {X : Type} {A : X → X → Qbar} (F : SymPlGH.Classification.NormalForm A) {n : Fin F.twins.count → ℕ}
    (hn : AdmissibleMultiplicities F.twins.phase F.twins.magnitude n) :
    HadamardPart F (twinnedMatrix F.hadamard (F.twins.copyPhase n)) where
  twinned := twinnedMatrixTwinned (F.twins.copy_pos hn) _ _ (F.twins.copyPhase_root n)
  scale_eq_one := rfl
  factor := fun d => profileForm F.twins.magnitude n (F.twins.profileVector d)
  powerSums := F.twins.hasPowerSums_copyPhase hn

/-- **Every normal form has a Hadamard part.** -/
theorem NormalForm.exists_hadamardPart {X : Type} {A : X → X → Qbar} (F : SymPlGH.Classification.NormalForm A) :
    ∃ (r : ℕ) (D : Fin r → Fin r → Qbar), Nonempty (HadamardPart F D) := by
  obtain ⟨n, hn⟩ := F.twins.exists_admissible
  exact ⟨_, _, ⟨F.partOf hn⟩⟩

/-- The Hadamard part of a bipartite normal form with admissible
multiplicities `n`, `n'` on the rows and the columns. -/
def BipartiteNormalForm.partOf {L R : Type} {B : L → R → Qbar} (F : SymPlGH.Classification.BipartiteNormalForm B)
    {n : Fin F.rows.count → ℕ} {n' : Fin F.cols.count → ℕ}
    (hn : AdmissibleMultiplicities F.rows.phase F.rows.magnitude n)
    (hn' : AdmissibleMultiplicities F.cols.phase F.cols.magnitude n') :
    BipartiteHadamardPart F
      (twinnedBlockMatrix F.hadamard (F.rows.copyPhase n) (F.cols.copyPhase n')) where
  twinned := twinnedBlockMatrixTwinned (F.rows.copy_pos hn) (F.cols.copy_pos hn') _ _ _
    (F.rows.copyPhase_root n) (F.cols.copyPhase_root n')
  scale_eq_one := rfl
  rowFactor := fun d => profileForm F.rows.magnitude n (F.rows.profileVector d)
  colFactor := fun d => profileForm F.cols.magnitude n' (F.cols.profileVector d)
  rowPowerSums := F.rows.hasPowerSums_copyPhase hn
  colPowerSums := F.cols.hasPowerSums_copyPhase hn'

/-- **Every bipartite normal form has a Hadamard part.** -/
theorem BipartiteNormalForm.exists_hadamardPart {L R : Type} {B : L → R → Qbar}
    (F : SymPlGH.Classification.BipartiteNormalForm B) :
    ∃ (l r : ℕ) (D : Fin l → Fin r → Qbar), Nonempty (BipartiteHadamardPart F D) := by
  obtain ⟨n, hn⟩ := F.rows.exists_admissible
  obtain ⟨n', hn'⟩ := F.cols.exists_admissible
  exact ⟨_, _, _, ⟨F.partOf hn hn'⟩⟩

end SymPlGH.Classification
