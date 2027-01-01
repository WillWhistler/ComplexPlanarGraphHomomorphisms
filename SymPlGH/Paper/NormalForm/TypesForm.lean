module

public import SymPlGH.Paper.NormalForm.Types
public import SymPlGH.Paper.NormalForm.Defs

@[expose] public section

noncomputable section

/-!
# The Hadamard parts of a normal form have one type

For a block in normal form, the Hadamard part with admissible multiplicities
`n` is a Hadamard part in the sense of `IsHadamardPart`, for the Hadamard
factor of the form, the multipliers `ε_a(d)` of its profile law and the
degrees at which every class vanishes. So is the cell at any bit vector `s`,
the matrix `θ_{(s,a,k)} θ_{(s,a',k')} H(a, a')` with the same multiplicities:
by the sign law its power sums are those of the cell at `0` times the sign
`(-1)^{b(d)·s}`. Hence all these matrices have finite type together
(`NormalForm.finiteType_hadamardCell_iff`), and whether the Hadamard part has
finite type does not depend on the admissible multiplicities
(`NormalForm.finiteType_hadamardPart_iff`). The same holds for bipartite
normal forms.

The power sum of the twins of index `a` at degree `d` is `∑_k n_k θ_{(s,a,k)}^d`.
Since `n_k` depends only on the magnitude `ρ_k`, it is the linear form
`v ↦ ∑_r n(r) v(r)` applied to the profile `π_{s,a}(d)`; by the two laws the
profile is `(-1)^{b(d)·s} ε_a(d) π(d)`.
-/

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Paper SymPlGH.Structure.Grid
open scoped BigOperators

variable {K : Type} [Field K]

section Profiles

variable {e m t : ℕ}

/-- The colours of a cell with multiplicities `n`: an index and one of the
`n_k` copies of the twin `k`. -/
abbrev CopyColour (m t : ℕ) (n : Fin t → ℕ) : Type := Fin m × (Σ k : Fin t, Fin (n k))

theorem copyColour_fst_surjective {n : Fin t → ℕ} (ht : 0 < t) (hn : ∀ k, 0 < n k) :
    Function.Surjective fun x : CopyColour m t n => x.1 :=
  fun a => ⟨(a, ⟨⟨0, ht⟩, ⟨0, hn _⟩⟩), rfl⟩

/-- The power sum of the copies of index `a` is `∑_k n_k φ_{a,k}^d`. -/
theorem sum_copies_pow (n : Fin t → ℕ) (φ : Fin m → Fin t → K) (a : Fin m) (d : ℕ) :
    (∑ x ∈ Finset.univ.filter (fun x : CopyColour m t n => x.1 = a), φ x.1 x.2.1 ^ d) =
      ∑ k, (n k : K) * φ a k ^ d := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp only [ite_true, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  · intro b _ hb
    exact Finset.sum_eq_zero fun _ _ => by simp [hb]
  · intro h
    exact absurd (Finset.mem_univ a) h

open Classical in
/-- The multiplicity attached to a value `r`: `n_k` for a twin `k` of magnitude
`r`, and `0` if `r` is not a magnitude. -/
noncomputable def multiplicityAt (magnitude : Fin t → K) (n : Fin t → ℕ) (r : K) : ℕ :=
  if h : ∃ k, magnitude k = r then n h.choose else 0

open Classical in
/-- The linear form `v ↦ ∑_r n(r) v(r)` on profiles, the sum over the
magnitudes `r`. -/
noncomputable def profileForm (magnitude : Fin t → K) (n : Fin t → ℕ) (v : K → K) : K :=
  ∑ r ∈ Finset.univ.image magnitude, (multiplicityAt magnitude n r : K) * v r

theorem profileForm_smul (magnitude : Fin t → K) (n : Fin t → ℕ) (c : K) (v : K → K) :
    profileForm magnitude n (c • v) = c * profileForm magnitude n v := by
  unfold profileForm
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem profileForm_zero (magnitude : Fin t → K) (n : Fin t → ℕ) :
    profileForm magnitude n 0 = 0 := by
  simp [profileForm]

/-- When the multiplicities depend only on the magnitude, the power sum
`∑_k n_k θ_{(s,a,k)}^d` is the linear form applied to the profile. -/
theorem sum_mul_pow_eq_profileForm (phase : (Fin e → Fin 2) → Fin m → Fin t → K)
    (magnitude : Fin t → K) (n : Fin t → ℕ)
    (hn : ∀ k l, magnitude k = magnitude l → n k = n l) (s : Fin e → Fin 2) (a : Fin m) (d : ℕ) :
    ∑ k, (n k : K) * phase s a k ^ d =
      profileForm magnitude n (phaseProfile phase magnitude s a d) := by
  classical
  unfold profileForm phaseProfile
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single (magnitude k)]
  · have hex : ∃ l, magnitude l = magnitude k := ⟨k, rfl⟩
    have hm : multiplicityAt magnitude n (magnitude k) = n k := by
      unfold multiplicityAt
      split
      · rename_i h
        exact hn _ _ h.choose_spec
      · contradiction
    simp [hm]
  · intro r _ hr
    simp [Ne.symm hr]
  · intro h
    exact absurd (Finset.mem_image_of_mem magnitude (Finset.mem_univ k)) h

/-- The vector `π(d)` of the profile law. -/
noncomputable def ProfileLaw.vector {phase : (Fin e → Fin 2) → Fin m → Fin t → K}
    {magnitude : Fin t → K} (h : ProfileLaw phase magnitude) (d : ℕ) : K → K :=
  (h d).choose

/-- The multiplier `ε_a(d)` of the profile law. -/
noncomputable def ProfileLaw.multiplier {phase : (Fin e → Fin 2) → Fin m → Fin t → K}
    {magnitude : Fin t → K} (h : ProfileLaw phase magnitude) (a : Fin m) (d : ℕ) : K :=
  ((h d).choose_spec a).choose

theorem ProfileLaw.profile_eq {phase : (Fin e → Fin 2) → Fin m → Fin t → K}
    {magnitude : Fin t → K} (h : ProfileLaw phase magnitude) (a : Fin m) (d : ℕ) :
    phaseProfile phase magnitude 0 a d = h.multiplier a d • h.vector d :=
  ((h d).choose_spec a).choose_spec.2

/-- The degrees at which every class with bit vector `0` vanishes. By the sign
law these are the degrees at which every class vanishes. -/
def vanishingDegrees (phase : (Fin e → Fin 2) → Fin m → Fin t → K) (magnitude : Fin t → K) :
    Set ℕ :=
  {d | ∀ a, phaseProfile phase magnitude 0 a d = 0}

theorem signCharacter_ne_zero (b : Fin e → Bool) (s : Fin e → Fin 2) :
    signCharacter (K := K) b s ≠ 0 := by
  unfold signCharacter
  refine Finset.prod_ne_zero_iff.2 fun ν _ => pow_ne_zero _ ?_
  unfold spin
  split_ifs
  · exact one_ne_zero
  · exact neg_ne_zero.2 one_ne_zero

/-- **The power sums of a cell.** For multiplicities that depend only on the
magnitude and keep every nonzero profile of bit vector `0` from cancelling,
the power sums `∑_k n_k θ_{(s,a,k)}^d` of the cell at bit vector `s` are
`c(d) ε_a(d)` with `c(d) ≠ 0` off the vanishing degrees, and vanish on them. -/
theorem cell_moments (phase : (Fin e → Fin 2) → Fin m → Fin t → K) (magnitude : Fin t → K)
    (hP : ProfileLaw phase magnitude) (hS : SignLaw phase magnitude) (n : Fin t → ℕ)
    (hn : ∀ k l, magnitude k = magnitude l → n k = n l)
    (hadm : ∀ a d, phaseProfile phase magnitude 0 a d ≠ 0 → ∑ k, (n k : K) * phase 0 a k ^ d ≠ 0)
    (s : Fin e → Fin 2) :
    ∃ c : ℕ → K, (∀ d, d ∉ vanishingDegrees phase magnitude → c d ≠ 0) ∧
      (∀ d ∈ vanishingDegrees phase magnitude, ∀ a, ∑ k, (n k : K) * phase s a k ^ d = 0) ∧
      ∀ a d, ∑ k, (n k : K) * phase s a k ^ d = c d * hP.multiplier a d := by
  have hsum : ∀ a d, ∑ k, (n k : K) * phase s a k ^ d =
      signCharacter (hS d).choose s * profileForm magnitude n
        (phaseProfile phase magnitude 0 a d) := by
    intro a d
    rw [sum_mul_pow_eq_profileForm phase magnitude n hn, (hS d).choose_spec s a, profileForm_smul]
  refine ⟨fun d => signCharacter (hS d).choose s * profileForm magnitude n (hP.vector d),
    fun d hd => ?_, fun d hd a => ?_, fun a d => ?_⟩
  · have hd' : ¬ ∀ a, phaseProfile phase magnitude 0 a d = 0 := hd
    obtain ⟨a, ha⟩ := not_forall.1 hd'
    refine mul_ne_zero (signCharacter_ne_zero _ _) fun h0 => hadm a d ha ?_
    rw [sum_mul_pow_eq_profileForm phase magnitude n hn, hP.profile_eq, profileForm_smul, h0,
      mul_zero]
  · rw [hsum, hd a, profileForm_zero, mul_zero]
  · rw [hsum, hP.profile_eq, profileForm_smul]
    ring

end Profiles

/-! ### Nonbipartite normal forms -/

namespace NormalForm

variable {X : Type} {A : X → X → K} (F : NormalForm A)

/-- **A Hadamard part of a normal form**: a Hadamard part for its Hadamard
factor, the multipliers of its profile law and its vanishing degrees. -/
def IsHadamardPartOf {C : Type} [Fintype C] (D : Matrix C C K) : Prop :=
  IsHadamardPart F.hadamard F.profileLaw.multiplier (vanishingDegrees F.phase F.magnitude) D

/-- **The cell at bit vector `s`** with multiplicities `n`:
`θ_{(s,a,k)} θ_{(s,a',k')} H(a, a')`, the colour `(s, a, k)` taken `n_k` times.
At `s = 0` it is the Hadamard part. -/
def hadamardCell (s : Fin F.bits → Fin 2) (n : Fin F.twins → ℕ) :
    Matrix (F.PartColour n) (F.PartColour n) K :=
  fun x y => F.phase s x.1 x.2.1 * F.phase s y.1 y.2.1 * F.hadamard x.1 y.1

theorem hadamardCell_zero (n : Fin F.twins → ℕ) : F.hadamardCell 0 n = F.hadamardPart n := rfl

/-- The cell at `s` as a twinned expansion of the Hadamard factor. -/
def cellExpansion (s : Fin F.bits → Fin 2) (n : Fin F.twins → ℕ)
    (hn : ∀ k, 0 < n k) : TwinnedExpansion F.hadamard (F.hadamardCell s n) where
  index := fun x => x.1
  index_surjective := copyColour_fst_surjective F.twins_pos hn
  scale := 1
  scale_ne_zero := one_ne_zero
  phase := fun x => F.phase s x.1 x.2.1
  phase_finOrder := fun x => F.phase_root _ _ _
  entry := fun x y => by rw [one_mul]; rfl

/-- The power sums of the cell at `s` are `∑_k n_k θ_{(s,a,k)}^d`. -/
theorem cellExpansion_powerSum (s : Fin F.bits → Fin 2) (n : Fin F.twins → ℕ) (hn : ∀ k, 0 < n k)
    (a : Fin F.order) (d : ℕ) :
    (F.cellExpansion s n hn).powerSum a d = ∑ k, (n k : K) * F.phase s a k ^ d := by
  unfold TwinnedExpansion.powerSum
  exact sum_copies_pow n (F.phase s) a d

/-- **Every cell with admissible multiplicities is a Hadamard part** of the
normal form; at `s = 0` this is the Hadamard part with multiplicities `n`. -/
theorem isHadamardPartOf_hadamardCell (s : Fin F.bits → Fin 2) {n : Fin F.twins → ℕ}
    (hn : F.Admissible n) : F.IsHadamardPartOf (F.hadamardCell s n) := by
  obtain ⟨c, hc, hZ, hμ⟩ := cell_moments F.phase F.magnitude F.profileLaw F.signLaw n hn.2.1
    hn.2.2 s
  refine ⟨F.cellExpansion s n hn.1, c, hc, fun d hd a => ?_, fun a d => ?_⟩
  · rw [F.cellExpansion_powerSum]
    exact hZ d hd a
  · rw [F.cellExpansion_powerSum]
    exact hμ a d

theorem isHadamardPartOf_hadamardPart {n : Fin F.twins → ℕ} (hn : F.Admissible n) :
    F.IsHadamardPartOf (F.hadamardPart n) :=
  F.isHadamardPartOf_hadamardCell 0 hn

/-- **All Hadamard parts of a normal form have the same type.** -/
theorem finiteType_iff_of_isHadamardPartOf {C C' : Type} [Fintype C] [Fintype C']
    {D : Matrix C C K} {D' : Matrix C' C' K} (hD : F.IsHadamardPartOf D)
    (hD' : F.IsHadamardPartOf D') : FiniteType D ↔ FiniteType D' :=
  finiteType_iff_of_isHadamardPart hD hD'

/-- **The type of the Hadamard part does not depend on the multiplicities**, nor
on the bit vector of the cell: for admissible `n`, `n'` and bit vectors `s`,
`s'`, the cells have finite type together. -/
theorem finiteType_hadamardCell_iff (s s' : Fin F.bits → Fin 2) {n n' : Fin F.twins → ℕ}
    (hn : F.Admissible n) (hn' : F.Admissible n') :
    FiniteType (F.hadamardCell s n) ↔ FiniteType (F.hadamardCell s' n') :=
  finiteType_iff_of_isHadamardPart (F.isHadamardPartOf_hadamardCell s hn)
    (F.isHadamardPartOf_hadamardCell s' hn')

/-- **The type of the Hadamard part does not depend on the admissible
multiplicities.** -/
theorem finiteType_hadamardPart_iff {n n' : Fin F.twins → ℕ} (hn : F.Admissible n)
    (hn' : F.Admissible n') : FiniteType (F.hadamardPart n) ↔ FiniteType (F.hadamardPart n') :=
  F.finiteType_hadamardCell_iff 0 0 hn hn'

/-- **A twinned expansion with the power sums of a Hadamard part has its
type.** If a twinned expansion `D` of the Hadamard factor has, at every degree,
power sums proportional with a nonzero constant to `∑_k n_k θ_{(0,a,k)}^d`, then
`D` has finite type exactly when the Hadamard part with multiplicities `n`
does. -/
theorem finiteType_hadamardPart_iff_of_proportional {C : Type} [Fintype C] {D : Matrix C C K}
    (E : TwinnedExpansion F.hadamard D) {n : Fin F.twins → ℕ} (hn : ∀ k, 0 < n k)
    (h : ∀ d, ∃ κ : K, κ ≠ 0 ∧ ∀ a, E.powerSum a d = κ * ∑ k, (n k : K) * F.phase 0 a k ^ d) :
    FiniteType (F.hadamardPart n) ↔ FiniteType D := by
  refine finiteType_iff_of_powerSum (F.cellExpansion 0 n hn) E fun d => ?_
  obtain ⟨κ, h0, hκ⟩ := h d
  refine ⟨κ, h0, fun a => ?_⟩
  rw [hκ a]
  exact congrArg (κ * ·) (F.cellExpansion_powerSum 0 n hn a d).symm

/-- **The type of a sheet is the type of every Hadamard part.** Let `A` have a
normal form, and let `D` be a twinned expansion of the Hadamard factor of every
normal form of `A`, with power sums proportional degree by degree to those of
a Hadamard part with admissible multiplicities. Then `D` has finite type
exactly when `A` has a normal form whose Hadamard part has finite type. -/
theorem _root_.SymPlGH.Paper.finiteType_iff_hasFiniteTypeNormalForm {X C : Type} [Fintype C]
    {A : X → X → K} {D : Matrix C C K} (hA : HasNormalForm A)
    (hrel : ∀ F : NormalForm A, ∃ n, F.Admissible n ∧ ∃ E : TwinnedExpansion F.hadamard D,
      ∀ d, ∃ κ : K, κ ≠ 0 ∧ ∀ a, E.powerSum a d = κ * ∑ k, (n k : K) * F.phase 0 a k ^ d) :
    FiniteType D ↔ HasFiniteTypeNormalForm A := by
  constructor
  · intro hD
    obtain ⟨F⟩ := hA
    obtain ⟨n, hn, E, hE⟩ := hrel F
    exact ⟨F, n, hn, (F.finiteType_hadamardPart_iff_of_proportional E hn.1 hE).2 hD⟩
  · rintro ⟨F, n', hn', hD⟩
    obtain ⟨n, hn, E, hE⟩ := hrel F
    exact (F.finiteType_hadamardPart_iff_of_proportional E hn.1 hE).1
      ((F.finiteType_hadamardPart_iff hn hn').2 hD)

end NormalForm

/-! ### Bipartite normal forms -/

namespace BipartiteNormalForm

variable {L R : Type} {B : L → R → K} (F : BipartiteNormalForm B)

/-- **A Hadamard part of a bipartite normal form**: a Hadamard part for its
Hadamard factor and, on each side, the multipliers of the profile law and the
vanishing degrees. -/
def IsHadamardPartOf {L' R' : Type} [Fintype L'] [Fintype R'] (D : Matrix L' R' K) : Prop :=
  IsBlockHadamardPart F.hadamard F.rowProfileLaw.multiplier F.colProfileLaw.multiplier
    (vanishingDegrees F.rowPhase F.rowMagnitude) (vanishingDegrees F.colPhase F.colMagnitude) D

/-- **The cell at bit vectors `s` (rows) and `s'` (columns)** with
multiplicities `n`, `n'`. At `s = s' = 0` it is the Hadamard part. -/
def hadamardCell (s s' : Fin F.bits → Fin 2) (n : Fin F.rowTwins → ℕ) (n' : Fin F.colTwins → ℕ) :
    Matrix (F.RowPartColour n) (F.ColPartColour n') K :=
  fun x y => F.rowPhase s x.1 x.2.1 * F.colPhase s' y.1 y.2.1 * F.hadamard x.1 y.1

theorem hadamardCell_zero (n : Fin F.rowTwins → ℕ) (n' : Fin F.colTwins → ℕ) :
    F.hadamardCell 0 0 n n' = F.hadamardPart n n' := rfl

/-- The cell as a twinned expansion of the Hadamard factor. -/
def cellExpansion (s s' : Fin F.bits → Fin 2) (n : Fin F.rowTwins → ℕ)
    (n' : Fin F.colTwins → ℕ) (hn : ∀ k, 0 < n k) (hn' : ∀ k, 0 < n' k) :
    TwinnedBlockExpansion F.hadamard (F.hadamardCell s s' n n') where
  rowIndex := fun x => x.1
  colIndex := fun y => y.1
  rowIndex_surjective := copyColour_fst_surjective F.rowTwins_pos hn
  colIndex_surjective := copyColour_fst_surjective F.colTwins_pos hn'
  scale := 1
  scale_ne_zero := one_ne_zero
  rowPhase := fun x => F.rowPhase s x.1 x.2.1
  colPhase := fun y => F.colPhase s' y.1 y.2.1
  rowPhase_finOrder := fun x => F.rowPhase_root _ _ _
  colPhase_finOrder := fun y => F.colPhase_root _ _ _
  entry := fun x y => by rw [one_mul]; rfl

theorem cellExpansion_rowPowerSum (s s' : Fin F.bits → Fin 2) (n : Fin F.rowTwins → ℕ)
    (n' : Fin F.colTwins → ℕ) (hn : ∀ k, 0 < n k) (hn' : ∀ k, 0 < n' k) (a : Fin F.order) (d : ℕ) :
    (F.cellExpansion s s' n n' hn hn').rowPowerSum a d = ∑ k, (n k : K) * F.rowPhase s a k ^ d := by
  unfold TwinnedBlockExpansion.rowPowerSum
  exact sum_copies_pow n (F.rowPhase s) a d

theorem cellExpansion_colPowerSum (s s' : Fin F.bits → Fin 2) (n : Fin F.rowTwins → ℕ)
    (n' : Fin F.colTwins → ℕ) (hn : ∀ k, 0 < n k) (hn' : ∀ k, 0 < n' k) (a : Fin F.order) (d : ℕ) :
    (F.cellExpansion s s' n n' hn hn').colPowerSum a d = ∑ k,
      (n' k : K) * F.colPhase s' a k ^ d := by
  unfold TwinnedBlockExpansion.colPowerSum
  exact sum_copies_pow n' (F.colPhase s') a d

/-- **Every cell with admissible multiplicities is a Hadamard part** of the
bipartite normal form. -/
theorem isHadamardPartOf_hadamardCell (s s' : Fin F.bits → Fin 2) {n : Fin F.rowTwins → ℕ}
    {n' : Fin F.colTwins → ℕ} (hn : F.RowAdmissible n) (hn' : F.ColAdmissible n') :
    F.IsHadamardPartOf (F.hadamardCell s s' n n') := by
  obtain ⟨c, hc, hZ, hμ⟩ := cell_moments F.rowPhase F.rowMagnitude F.rowProfileLaw F.rowSignLaw n
    hn.2.1 hn.2.2 s
  obtain ⟨c', hc', hZ', hμ'⟩ := cell_moments F.colPhase F.colMagnitude F.colProfileLaw
    F.colSignLaw n' hn'.2.1 hn'.2.2 s'
  refine ⟨F.cellExpansion s s' n n' hn.1 hn'.1, c, c', ⟨hc, fun d hd a => ?_, fun a d => ?_⟩,
    ⟨hc', fun d hd a => ?_, fun a d => ?_⟩⟩
  · rw [F.cellExpansion_rowPowerSum]
    exact hZ d hd a
  · rw [F.cellExpansion_rowPowerSum]
    exact hμ a d
  · rw [F.cellExpansion_colPowerSum]
    exact hZ' d hd a
  · rw [F.cellExpansion_colPowerSum]
    exact hμ' a d

theorem isHadamardPartOf_hadamardPart {n : Fin F.rowTwins → ℕ} {n' : Fin F.colTwins → ℕ}
    (hn : F.RowAdmissible n) (hn' : F.ColAdmissible n') :
    F.IsHadamardPartOf (F.hadamardPart n n') :=
  F.isHadamardPartOf_hadamardCell 0 0 hn hn'

/-- **All Hadamard parts of a bipartite normal form have the same type.** -/
theorem finiteTypeBlock_iff_of_isHadamardPartOf {L₁ R₁ L₂ R₂ : Type} [Fintype L₁] [Fintype R₁]
    [Fintype L₂] [Fintype R₂] {D : Matrix L₁ R₁ K} {D' : Matrix L₂ R₂ K}
    (hD : F.IsHadamardPartOf D) (hD' : F.IsHadamardPartOf D') :
    FiniteTypeBlock D ↔ FiniteTypeBlock D' :=
  finiteTypeBlock_iff_of_isHadamardPart hD hD'

/-- **The type of the Hadamard part of a bipartite form does not depend on the
multiplicities** nor on the bit vectors of the cell. -/
theorem finiteTypeBlock_hadamardCell_iff (s₁ s₁' s₂ s₂' : Fin F.bits → Fin 2)
    {n₁ n₂ : Fin F.rowTwins → ℕ} {n₁' n₂' : Fin F.colTwins → ℕ}
    (h₁ : F.RowAdmissible n₁) (h₁' : F.ColAdmissible n₁') (h₂ : F.RowAdmissible n₂)
    (h₂' : F.ColAdmissible n₂') :
    FiniteTypeBlock (F.hadamardCell s₁ s₁' n₁ n₁') ↔
      FiniteTypeBlock (F.hadamardCell s₂ s₂' n₂ n₂') :=
  finiteTypeBlock_iff_of_isHadamardPart (F.isHadamardPartOf_hadamardCell s₁ s₁' h₁ h₁')
    (F.isHadamardPartOf_hadamardCell s₂ s₂' h₂ h₂')

/-- **The type of the Hadamard part of a bipartite form does not depend on the
admissible multiplicities.** -/
theorem finiteTypeBlock_hadamardPart_iff {n₁ n₂ : Fin F.rowTwins → ℕ}
    {n₁' n₂' : Fin F.colTwins → ℕ} (h₁ : F.RowAdmissible n₁) (h₁' : F.ColAdmissible n₁')
    (h₂ : F.RowAdmissible n₂) (h₂' : F.ColAdmissible n₂') :
    FiniteTypeBlock (F.hadamardPart n₁ n₁') ↔ FiniteTypeBlock (F.hadamardPart n₂ n₂') :=
  F.finiteTypeBlock_hadamardCell_iff 0 0 0 0 h₁ h₁' h₂ h₂'

/-- **A twinned expansion with the power sums of a Hadamard part has its type**,
bipartite blocks. -/
theorem finiteTypeBlock_hadamardPart_iff_of_proportional {L' R' : Type} [Fintype L'] [Fintype R']
    {D : Matrix L' R' K} (E : TwinnedBlockExpansion F.hadamard D) {n : Fin F.rowTwins → ℕ}
    {n' : Fin F.colTwins → ℕ} (hn : ∀ k, 0 < n k) (hn' : ∀ k, 0 < n' k)
    (hrow : ∀ d, ∃ κ : K, κ ≠ 0 ∧
      ∀ a, E.rowPowerSum a d = κ * ∑ k, (n k : K) * F.rowPhase 0 a k ^ d)
    (hcol : ∀ d, ∃ κ : K, κ ≠ 0 ∧
      ∀ a, E.colPowerSum a d = κ * ∑ k, (n' k : K) * F.colPhase 0 a k ^ d) :
    FiniteTypeBlock (F.hadamardPart n n') ↔ FiniteTypeBlock D := by
  refine finiteTypeBlock_iff_of_powerSum (F.cellExpansion 0 0 n n' hn hn') E (fun d => ?_)
    (fun d => ?_)
  · obtain ⟨κ, h0, hκ⟩ := hrow d
    refine ⟨κ, h0, fun a => ?_⟩
    rw [hκ a]
    exact congrArg (κ * ·) (F.cellExpansion_rowPowerSum 0 0 n n' hn hn' a d).symm
  · obtain ⟨κ, h0, hκ⟩ := hcol d
    refine ⟨κ, h0, fun a => ?_⟩
    rw [hκ a]
    exact congrArg (κ * ·) (F.cellExpansion_colPowerSum 0 0 n n' hn hn' a d).symm

/-- **The type of a sheet is the type of every Hadamard part**, bipartite
blocks. -/
theorem _root_.SymPlGH.Paper.finiteTypeBlock_iff_hasFiniteTypeBipartiteNormalForm
    {L R L' R' : Type} [Fintype L'] [Fintype R'] {A : L → R → K} {D : Matrix L' R' K}
    (hA : HasBipartiteNormalForm A)
    (hrel : ∀ F : BipartiteNormalForm A, ∃ n n', F.RowAdmissible n ∧ F.ColAdmissible n' ∧
      ∃ E : TwinnedBlockExpansion F.hadamard D,
        (∀ d, ∃ κ : K, κ ≠ 0 ∧
          ∀ a, E.rowPowerSum a d = κ * ∑ k, (n k : K) * F.rowPhase 0 a k ^ d) ∧
        (∀ d, ∃ κ : K, κ ≠ 0 ∧
          ∀ a, E.colPowerSum a d = κ * ∑ k, (n' k : K) * F.colPhase 0 a k ^ d)) :
    FiniteTypeBlock D ↔ HasFiniteTypeBipartiteNormalForm A := by
  constructor
  · intro hD
    obtain ⟨F⟩ := hA
    obtain ⟨n, n', hn, hn', E, hr, hc⟩ := hrel F
    exact ⟨F, n, n', hn, hn',
      (F.finiteTypeBlock_hadamardPart_iff_of_proportional E hn.1 hn'.1 hr hc).2 hD⟩
  · rintro ⟨F, m, m', hm, hm', hD⟩
    obtain ⟨n, n', hn, hn', E, hr, hc⟩ := hrel F
    exact (F.finiteTypeBlock_hadamardPart_iff_of_proportional E hn.1 hn'.1 hr hc).1
      ((F.finiteTypeBlock_hadamardPart_iff hn hn' hm hm').2 hD)

end BipartiteNormalForm

end SymPlGH.Paper
