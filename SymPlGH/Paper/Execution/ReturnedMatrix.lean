module

public import SymPlGH.Paper.Execution.Exists
public import SymPlGH.Paper.NormalForm.Link
public import SymPlGH.Paper.CellAtZeroBipartite
public import SymPlGH.Statement.Classification

@[expose] public section

attribute [local simp] Function.swap

/-!
# The matrix returned by an execution

Theorem 40.1, first half. Let an execution of the procedure of Section 40 on a block return the
labelling `σ`. The labelling, with the square roots of the execution, passes the steps on the
purification `B`, which therefore has the normal form `resultForm` whose bit vectors, indices,
magnitudes, phases and Hadamard factor are those computed by the third stage. The matrix
returned, `θ_x θ'_y H(a, a')` on the copies of the colours with bit vector `0`, is a twinned
expansion of the Hadamard factor whose power sums at the index `a` are the weighted sums
`∑_{x ∈ (0,a)} n_{ρ(x)} θ_x^d` of the stage, and these are the power sums of the Hadamard part of
the form with the multiplicities of the execution. The multiplicities are admissible for the form:
a profile of the form is `γ^d` times a profile of the stage, which is periodic of period `h`.

The form is carried back from the purification to the block (it keeps its colours, phases and
Hadamard factor) and, for a block of algebraic numbers, pulled back to the algebraic numbers.
So the matrix returned, read over the algebraic numbers, is a twinned Hadamard matrix and a
Hadamard part of a normal form of the block (`Execution.returned_isHadamardPart`,
`SymmetricExecution.returned_isHadamardPart`).
-/

noncomputable section

namespace SymPlGH.Paper.Stages

open PlanarCounting.Statement SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Paper.Magnitudes
  SymPlGH.Paper.Procedure
  SymPlGH.Paper.Choices
open scoped BigOperators

variable {l r q : ℕ}

/-! ### Profiles, admissible multiplicities and Hadamard parts in general -/

section General

variable {K : Type} [Field K] {e m t : ℕ}

open Classical in
/-- A profile is nonzero exactly when, at the magnitude of some twin, the sum over the twins of
that magnitude is nonzero. -/
theorem phaseProfile_ne_zero_iff (φ : (Fin e → Fin 2) → Fin m → Fin t → K) (μ : Fin t → K)
    (s : Fin e → Fin 2) (a : Fin m) (d : ℕ) :
    phaseProfile φ μ s a d ≠ 0 ↔ ∃ k, (∑ k', if μ k' = μ k then φ s a k' ^ d else 0) ≠ 0 := by
  classical
  constructor
  · intro h
    obtain ⟨v, hv⟩ := Function.ne_iff.mp h
    by_contra hne
    push Not at hne
    apply hv
    change (∑ k, if μ k = v then φ s a k ^ d else 0) = 0
    by_cases hex : ∃ k, μ k = v
    · obtain ⟨k, rfl⟩ := hex
      exact hne k
    · push Not at hex
      exact Finset.sum_eq_zero fun k _ => by simp [hex k]
  · rintro ⟨k, hk⟩ h0
    exact hk (congrFun h0 (μ k))

open Classical in
/-- **Admissible multiplicities along a field embedding**: for phases read through an embedding
and magnitudes with the same pattern of equalities, the multiplicities are admissible together. -/
theorem admissibleMultiplicities_map_iff {K' : Type} [Field K'] (f : K →+* K')
    (φ : (Fin e → Fin 2) → Fin m → Fin t → K) (μ : Fin t → K) (μ' : Fin t → K')
    (hμ : ∀ k k', μ' k = μ' k' ↔ μ k = μ k') (n : Fin t → ℕ) :
    AdmissibleMultiplicities (fun s a k => f (φ s a k)) μ' n ↔ AdmissibleMultiplicities φ μ n := by
  have hp : ∀ a d, phaseProfile (fun s a k => f (φ s a k)) μ' 0 a d ≠ 0 ↔
      phaseProfile φ μ 0 a d ≠ 0 := by
    intro a d
    rw [phaseProfile_ne_zero_iff, phaseProfile_ne_zero_iff]
    refine exists_congr fun k => ?_
    have e : (∑ k', if μ' k' = μ' k then f (φ 0 a k') ^ d else 0) =
        f (∑ k', if μ k' = μ k then φ 0 a k' ^ d else 0) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [hμ]
      split_ifs <;> simp
    rw [e, map_ne_zero]
  have hs : ∀ a d, (∑ k, (n k : K') * f (φ 0 a k) ^ d) = f (∑ k, (n k : K) * φ 0 a k ^ d) := by
    intro a d
    simp [map_sum]
  unfold AdmissibleMultiplicities
  simp only [hp, hs, map_ne_zero]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun k k' h => h2 k k' ((hμ k k').2 h), h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun k k' h => h2 k k' ((hμ k k').1 h), h3⟩

/-- A sum over the twins of the class `(s, a)` is a sum over the colours of that class. -/
theorem sum_twins_eq {X : Type} [Fintype X] {M : Type} [AddCommMonoid M]
    (col : X ≃ (Fin e → Fin 2) × Fin m × Fin t) (g : X → M) (s : Fin e → Fin 2) (a : Fin m) :
    ∑ k, g (col.symm (s, a, k)) = ∑ x, if (col x).1 = s ∧ (col x).2.1 = a then g x else 0 := by
  classical
  rw [← Equiv.sum_comp col.symm]
  simp only [Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single s]
  · rw [Fintype.sum_prod_type, Fintype.sum_eq_single a]
    · exact Finset.sum_congr rfl fun k _ => by simp
    · intro a' ha'
      exact Finset.sum_eq_zero fun k _ => by simp [ha']
  · intro s' hs'
    exact Finset.sum_eq_zero fun p _ => by simp [hs']

/-- **A Hadamard part from its power sums**: a twinned expansion of the Hadamard factor of a
bipartite normal form whose power sums are those of the Hadamard part with admissible
multiplicities is a Hadamard part of the form. -/
theorem _root_.SymPlGH.Paper.BipartiteNormalForm.isHadamardPartOf_of_powerSum {L R L' R' : Type}
    [Fintype L'] [Fintype R'] {B : L → R → K} (F : BipartiteNormalForm B)
    {n : Fin F.rowTwins → ℕ} {n' : Fin F.colTwins → ℕ} (hn : F.RowAdmissible n)
    (hn' : F.ColAdmissible n') {D : Matrix L' R' K} (T : TwinnedBlockExpansion F.hadamard D)
    (hrow : ∀ a d, T.rowPowerSum a d = ∑ k, (n k : K) * F.rowPhase 0 a k ^ d)
    (hcol : ∀ a d, T.colPowerSum a d = ∑ k, (n' k : K) * F.colPhase 0 a k ^ d) :
    F.IsHadamardPartOf D := by
  obtain ⟨c, hc, hZ, hμ⟩ := cell_moments F.rowPhase F.rowMagnitude F.rowProfileLaw F.rowSignLaw
    n hn.2.1 hn.2.2 0
  obtain ⟨c', hc', hZ', hμ'⟩ := cell_moments F.colPhase F.colMagnitude F.colProfileLaw
    F.colSignLaw n' hn'.2.1 hn'.2.2 0
  exact ⟨T, c, c', ⟨hc, fun d hd a => by rw [hrow]; exact hZ d hd a,
      fun a d => by rw [hrow]; exact hμ a d⟩,
    ⟨hc', fun d hd a => by rw [hcol]; exact hZ' d hd a, fun a d => by rw [hcol]; exact hμ' a d⟩⟩

/-- **A Hadamard part from its power sums**, nonbipartite normal forms. -/
theorem _root_.SymPlGH.Paper.NormalForm.isHadamardPartOf_of_powerSum {X C : Type} [Fintype C]
    {A : X → X → K} (F : NormalForm A) {n : Fin F.twins → ℕ} (hn : F.Admissible n)
    {D : Matrix C C K} (T : TwinnedExpansion F.hadamard D)
    (hsum : ∀ a d, T.powerSum a d = ∑ k, (n k : K) * F.phase 0 a k ^ d) :
    F.IsHadamardPartOf D := by
  obtain ⟨c, hc, hZ, hμ⟩ := cell_moments F.phase F.magnitude F.profileLaw F.signLaw
    n hn.2.1 hn.2.2 0
  exact ⟨T, c, hc, fun d hd a => by rw [hsum]; exact hZ d hd a,
    fun a d => by rw [hsum]; exact hμ a d⟩

/-- A finite type whose map to `Fin m` has fibres of one size `N` is a product. -/
def equivOfFibres {X : Type} [Fintype X] {N : ℕ} (f : X → Fin m)
    (h : ∀ a, Fintype.card {x // f x = a} = N) : X ≃ Fin m × Fin N :=
  (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight fun a =>
    Fintype.equivFinOfCardEq (h a)).trans (Equiv.sigmaEquivProd _ _))

theorem equivOfFibres_fst {X : Type} [Fintype X] {N : ℕ} (f : X → Fin m)
    (h : ∀ a, Fintype.card {x // f x = a} = N) (x : X) : (equivOfFibres f h x).1 = f x := rfl

/-- A sum over the copies of the colours with bit vector `0`. -/
theorem sum_copies_of_word {X : Type} [Fintype X] (N : X → ℕ) (P : X → Prop)
    [DecidablePred P] [Fintype {u : Σ x, Fin (N x) // P u.1}] (g : X → ℂ) :
    ∑ u : {u : Σ x, Fin (N x) // P u.1}, g u.1.1 = ∑ x, if P x then (N x : ℂ) * g x else 0 := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun u : (Σ x, Fin (N x)) => P u.1)
    (by simp) (fun u => g u.1), Finset.sum_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hP : P x <;> simp [hP]

end General

/-! ### The form found by the third stage -/

section StageForm

variable {B : Fin l → Fin r → ℂ} {B' : Fin r → Fin l → ℂ} (c : ChosenColours B)
  (c' : ChosenColours B') (σ : ClassLabelling (TwinClass B) (TwinClass B')) (κ : Fin σ.e → ℂ)

/-- The multiplicities `n` at the twin numbers of the rows of the form of the steps. -/
def stageRowMult (n : ℝ → ℕ) (k : Fin (Fintype.card (toLabelling c c' σ κ).RowSlot)) : ℕ :=
  n (Labelling.rowMagnitudeOf (L := toLabelling c c' σ κ) k).re

/-- The multiplicities `n'` at the twin numbers of the columns of the form of the steps. -/
def stageColMult (n' : ℝ → ℕ) (k : Fin (Fintype.card (toLabelling c c' σ κ).ColSlot)) : ℕ :=
  n' (Labelling.colMagnitudeOf (L := toLabelling c c' σ κ) k).re

theorem bitsOf_toLabelling_eq_zero_iff (w : Fin σ.e → Bool) :
    (toLabelling c c' σ κ).bitsOf w = 0 ↔ w = fun _ => false := by
  have h0 : (toLabelling c c' σ κ).bitsOf (fun _ => false) = 0 := by funext j; rfl
  rw [← h0]
  exact (toLabelling c c' σ κ).bitsOf_injective.eq_iff

variable (hl : 0 < l) (hr : 0 < r) (live : ∀ x y, B x y ≠ 0) (hB' : B' = transposeTable B)
  (hC : (toLabelling c c' σ κ).ClassPass)
include hl hr live hB'

/-- The power sums of the Hadamard part of the form of the steps, with the multiplicities `n`,
are the weighted sums of the stage at the classes with bit vector `0`. -/
theorem sum_stageRowMult (n : ℝ → ℕ) (a : Fin σ.m) (d : ℕ) :
    ∑ k, (stageRowMult c c' σ κ n k : ℂ) *
        (toLabelling c c' σ κ).rowPhaseOf (hC.rowColour.symm (0, a, k)) ^ d =
      weightedSum c c' σ n κ (fun _ => false, a) d := by
  classical
  have e1 : ∀ k, (stageRowMult c c' σ κ n k : ℂ) *
      (toLabelling c c' σ κ).rowPhaseOf (hC.rowColour.symm (0, a, k)) ^ d =
      (fun x => (n (magnitude B x) : ℂ) * phase c c' σ κ x ^ d) (hC.rowColour.symm (0, a, k)) := by
    intro k
    have hm := hC.rowColour_mag (hC.rowColour.symm (0, a, k))
    rw [Equiv.apply_symm_apply] at hm
    simp only
    rw [← rowPhaseOf_eq c c' σ κ hl hr live hB']
    congr 2
    unfold stageRowMult
    rw [hm]
    rfl
  rw [Finset.sum_congr rfl fun k _ => e1 k]
  refine (sum_twins_eq (e := σ.e) (m := σ.m) (M := ℂ) hC.rowColour
    (fun x => (n (magnitude B x) : ℂ) * phase c c' σ κ x ^ d) 0 a).trans ?_
  unfold weightedSum
  refine Finset.sum_congr rfl fun x _ => ?_
  have hw : (hC.rowColour x).1 = 0 ↔ (σ.left (twinClass B x)).1 = fun _ => false := by
    rw [hC.rowColour_word]
    exact bitsOf_toLabelling_eq_zero_iff c c' σ κ _
  have hi : (hC.rowColour x).2.1 = a ↔ (σ.left (twinClass B x)).2 = a := by
    rw [hC.rowColour_index]
    rfl
  have hiff : ((hC.rowColour x).1 = 0 ∧ (hC.rowColour x).2.1 = a) ↔
      σ.left (twinClass B x) = (fun _ => false, a) := by
    rw [hw, hi, Prod.ext_iff]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl

/-- The power sums of the Hadamard part of the form of the steps on the columns. -/
theorem sum_stageColMult (n' : ℝ → ℕ) (a : Fin σ.m) (d : ℕ) :
    ∑ k, (stageColMult c c' σ κ n' k : ℂ) *
        (toLabelling c c' σ κ).colPhaseOf (hC.colColour.symm (0, a, k)) ^ d =
      weightedSum' c c' σ n' κ (fun _ => false, a) d := by
  classical
  have e1 : ∀ k, (stageColMult c c' σ κ n' k : ℂ) *
      (toLabelling c c' σ κ).colPhaseOf (hC.colColour.symm (0, a, k)) ^ d =
      (fun y => (n' (magnitude B' y) : ℂ) * phase' c c' σ κ y ^ d)
        (hC.colColour.symm (0, a, k)) := by
    intro k
    have hm := hC.colColour_mag (hC.colColour.symm (0, a, k))
    rw [Equiv.apply_symm_apply] at hm
    simp only
    rw [← colPhaseOf_eq c c' σ κ hl hr live hB']
    congr 2
    unfold stageColMult
    rw [hm]
    rfl
  rw [Finset.sum_congr rfl fun k _ => e1 k]
  refine (sum_twins_eq (e := σ.e) (m := σ.m) (M := ℂ) hC.colColour
    (fun y => (n' (magnitude B' y) : ℂ) * phase' c c' σ κ y ^ d) 0 a).trans ?_
  unfold weightedSum'
  refine Finset.sum_congr rfl fun y _ => ?_
  have hw : (hC.colColour y).1 = 0 ↔ (σ.right (twinClass B' y)).1 = fun _ => false := by
    rw [hC.colColour_word]
    exact bitsOf_toLabelling_eq_zero_iff c c' σ κ _
  have hi : (hC.colColour y).2.1 = a ↔ (σ.right (twinClass B' y)).2 = a := by
    rw [hC.colColour_index]
    rfl
  have hiff : ((hC.colColour y).1 = 0 ∧ (hC.colColour y).2.1 = a) ↔
      σ.right (twinClass B' y) = (fun _ => false, a) := by
    rw [hw, hi, Prod.ext_iff]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl

/-- **Admissible multiplicities of the stage are admissible for the form of the steps**, on the
rows: a profile of the form is `γ^d` times a profile of the stage, which has period `h`. -/
theorem stageRowMult_admissible {h : ℕ} {n : ℝ → ℕ} (o : RelOrder c h) (adm : Admissible c h n)
    (hg : ∀ p, IsOfFinOrder (gauge c c' σ κ p)) :
    AdmissibleMultiplicities
      (fun s a k => (toLabelling c c' σ κ).rowPhaseOf (hC.rowColour.symm (s, a, k)))
      (Labelling.rowMagnitudeOf (L := toLabelling c c' σ κ)) (stageRowMult c c' σ κ n) := by
  classical
  refine ⟨fun k => ?_, fun k k' hk => ?_, fun a d hne => ?_⟩
  · obtain ⟨x, hx⟩ := Labelling.rowMagnitudeOf_value (L := toLabelling c c' σ κ) k
    unfold stageRowMult
    rw [← hx]
    simpa only [toLabelling, Complex.ofReal_re] using adm.1 x
  · unfold stageRowMult
    rw [hk]
  · beta_reduce
    erw [sum_stageRowMult c c' σ κ hl hr live hB' hC]
    rw [weightedSum_eq_gauge]
    refine mul_ne_zero (pow_ne_zero _ (hg _).isUnit.ne_zero) ?_
    have hprof : profile c (σ.left.symm (fun _ => false, a)) d ≠ 0 := by
      intro h0
      apply hne
      have e := phaseProfile_eq_colourProfile hC.rowColour
        (fun s a k => (toLabelling c c' σ κ).rowPhaseOf (hC.rowColour.symm (s, a, k)))
        (Labelling.rowMagnitudeOf (L := toLabelling c c' σ κ)) (fun _ => false) a d
      refine e.trans ?_
      rw [Labelling.colourWord_rowColour hC, Labelling.colourIndex_rowColour hC,
        Labelling.colourMag_rowColour hC, Labelling.colourPhase_rowColour hC]
      refine (colourProfile_eq c c' σ κ hl hr live hB' (fun _ => false) a d).trans ?_
      rw [h0, onReals_zero, smul_zero]
    have hmod := profile_mod c o.2 (σ.left.symm (fun _ => false, a)) d
    have h3 := adm.2 _ (d % h) (Nat.mod_lt _ o.1) (by rwa [← hmod])
    rwa [← hmod] at h3

/-- **Admissible multiplicities of the stage are admissible for the form of the steps**, on the
columns. -/
theorem stageColMult_admissible {h : ℕ} {n' : ℝ → ℕ} (o' : RelOrder c' h)
    (adm' : Admissible c' h n') (hg' : ∀ q, IsOfFinOrder (gauge' c c' σ κ q)) :
    AdmissibleMultiplicities
      (fun s a k => (toLabelling c c' σ κ).colPhaseOf (hC.colColour.symm (s, a, k)))
      (Labelling.colMagnitudeOf (L := toLabelling c c' σ κ)) (stageColMult c c' σ κ n') := by
  classical
  refine ⟨fun k => ?_, fun k k' hk => ?_, fun a d hne => ?_⟩
  · obtain ⟨y, hy⟩ := Labelling.colMagnitudeOf_value (L := toLabelling c c' σ κ) k
    unfold stageColMult
    rw [← hy]
    simpa only [toLabelling, Complex.ofReal_re] using adm'.1 y
  · unfold stageColMult
    rw [hk]
  · beta_reduce
    erw [sum_stageColMult c c' σ κ hl hr live hB' hC]
    rw [weightedSum_eq_gauge']
    refine mul_ne_zero (pow_ne_zero _ (hg' _).isUnit.ne_zero) ?_
    have hprof : profile c' (σ.right.symm (fun _ => false, a)) d ≠ 0 := by
      intro h0
      apply hne
      have e := phaseProfile_eq_colourProfile hC.colColour
        (fun s a k => (toLabelling c c' σ κ).colPhaseOf (hC.colColour.symm (s, a, k)))
        (Labelling.colMagnitudeOf (L := toLabelling c c' σ κ)) (fun _ => false) a d
      refine e.trans ?_
      rw [Labelling.colourWord_colColour hC, Labelling.colourIndex_colColour hC,
        Labelling.colourMag_colColour hC, Labelling.colourPhase_colColour hC]
      refine (colourProfile_eq' c c' σ κ hl hr live hB' (fun _ => false) a d).trans ?_
      rw [h0, onReals_zero, smul_zero]
    have hmod := profile_mod c' o'.2 (σ.right.symm (fun _ => false, a)) d
    have h3 := adm'.2 _ (d % h) (Nat.mod_lt _ o'.1) (by rwa [← hmod])
    rwa [← hmod] at h3

end StageForm

/-! ### The matrix returned as a twinned expansion -/

section StageReturned

variable {B : Fin l → Fin r → ℂ} {B' : Fin r → Fin l → ℂ} (c : ChosenColours B)
  (c' : ChosenColours B') (σ : ClassLabelling (TwinClass B) (TwinClass B')) (n n' : ℝ → ℕ)
  (κ : Fin σ.e → ℂ)

/-- **The matrix returned is a twinned expansion of the Hadamard factor of the stage**: the
copies of the class `(0, a)` have the index `a`, the phases are `θ_x` and `θ'_y`, the scale
`1`. -/
def returnedExpansion (pos : ∀ x, 0 < n (magnitude B x)) (pos' : ∀ y, 0 < n' (magnitude B' y))
    (t2 : RelPhasesRoots c) (t2' : RelPhasesRoots c') (hg : ∀ p, IsOfFinOrder (gauge c c' σ κ p))
    (hg' : ∀ q, IsOfFinOrder (gauge' c c' σ κ q)) :
    TwinnedBlockExpansion (hadamard c c' σ) (returned c c' σ n n' κ) where
  rowIndex u := (σ.left (twinClass B u.1.1)).2
  colIndex v := (σ.right (twinClass B' v.1.1)).2
  rowIndex_surjective a := by
    have hx : σ.left (twinClass B (c.pick (σ.left.symm (fun _ => false, a)))) =
        (fun _ => false, a) := by rw [c.pick_mem, Equiv.apply_symm_apply]
    exact ⟨⟨⟨c.pick (σ.left.symm (fun _ => false, a)), ⟨0, pos _⟩⟩,
      congrArg Prod.fst hx⟩, congrArg Prod.snd hx⟩
  colIndex_surjective a := by
    have hy : σ.right (twinClass B' (c'.pick (σ.right.symm (fun _ => false, a)))) =
        (fun _ => false, a) := by rw [c'.pick_mem, Equiv.apply_symm_apply]
    exact ⟨⟨⟨c'.pick (σ.right.symm (fun _ => false, a)), ⟨0, pos' _⟩⟩,
      congrArg Prod.fst hy⟩, congrArg Prod.snd hy⟩
  scale := 1
  scale_ne_zero := one_ne_zero
  rowPhase u := phase c c' σ κ u.1.1
  colPhase v := phase' c c' σ κ v.1.1
  rowPhase_finOrder u := (t2 _).mul (hg _)
  colPhase_finOrder v := (t2' _).mul (hg' _)
  entry u v := by
    simp only [returned, one_mul]

variable (pos : ∀ x, 0 < n (magnitude B x)) (pos' : ∀ y, 0 < n' (magnitude B' y))
  (t2 : RelPhasesRoots c) (t2' : RelPhasesRoots c') (hg : ∀ p, IsOfFinOrder (gauge c c' σ κ p))
  (hg' : ∀ q, IsOfFinOrder (gauge' c c' σ κ q))

/-- The power sums of the matrix returned are the weighted sums of the stage. -/
theorem returnedExpansion_rowPowerSum (a : Fin σ.m) (d : ℕ) :
    (returnedExpansion c c' σ n n' κ pos pos' t2 t2' hg hg').rowPowerSum a d =
      weightedSum c c' σ n κ (fun _ => false, a) d := by
  classical
  unfold TwinnedBlockExpansion.rowPowerSum weightedSum
  rw [Finset.sum_filter]
  change (∑ u : {u : Σ x : Fin l, Fin (n (magnitude B x)) //
      (σ.left (twinClass B u.1)).1 = fun _ => false},
      (fun x => if (σ.left (twinClass B x)).2 = a then phase c c' σ κ x ^ d else 0) u.1.1) = _
  refine (sum_copies_of_word (fun x => n (magnitude B x))
    (fun x => (σ.left (twinClass B x)).1 = fun _ => false)
    (fun x => if (σ.left (twinClass B x)).2 = a then phase c c' σ κ x ^ d else 0)).trans ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h1 : (σ.left (twinClass B x)).1 = fun _ => false <;>
    by_cases h2 : (σ.left (twinClass B x)).2 = a <;>
    simp [h1, h2, Prod.ext_iff]

theorem returnedExpansion_colPowerSum (a : Fin σ.m) (d : ℕ) :
    (returnedExpansion c c' σ n n' κ pos pos' t2 t2' hg hg').colPowerSum a d =
      weightedSum' c c' σ n' κ (fun _ => false, a) d := by
  classical
  unfold TwinnedBlockExpansion.colPowerSum weightedSum'
  rw [Finset.sum_filter]
  change (∑ v : {v : Σ y : Fin r, Fin (n' (magnitude B' y)) //
      (σ.right (twinClass B' v.1)).1 = fun _ => false},
      (fun y => if (σ.right (twinClass B' y)).2 = a then phase' c c' σ κ y ^ d else 0) v.1.1) = _
  refine (sum_copies_of_word (fun y => n' (magnitude B' y))
    (fun y => (σ.right (twinClass B' y)).1 = fun _ => false)
    (fun y => if (σ.right (twinClass B' y)).2 = a then phase' c c' σ κ y ^ d else 0)).trans ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h1 : (σ.right (twinClass B' y)).1 = fun _ => false <;>
    by_cases h2 : (σ.right (twinClass B' y)).2 = a <;>
    simp [h1, h2, Prod.ext_iff]

end StageReturned

/-! ### Bipartite blocks: the form found by an execution -/

namespace Execution

variable {A : Fin l → Fin r → ℂ} (E : Execution A)

/-- **The normal form of the purification found by an execution** that returns the labelling
`σ`: its bit vectors, indices, magnitudes, phases and Hadamard factor are those of the stage. -/
def resultForm (hl : 0 < l) (hr : 0 < r) (hA : ∀ x y, A x y ≠ 0)
    {σ : ClassLabelling (TwinClass E.B) (TwinClass (transposeTable E.B))}
    (hσ : E.result = some σ) : BipartiteNormalForm E.B :=
  haveI : NeZero l := ⟨hl.ne'⟩
  (toLabelling E.left E.right σ (E.root σ)).toBipartiteNormalForm
    (E.steps_of_result hl hr hA hσ).1 (E.steps_of_result hl hr hA hσ).2.1
    (E.steps_of_result hl hr hA hσ).2.2

/-- The multiplicities of the execution at the twin numbers of the rows of the form. -/
abbrev rowMult (σ : ClassLabelling (TwinClass E.B) (TwinClass (transposeTable E.B))) :=
  stageRowMult E.left E.right σ (E.root σ) E.n

/-- The multiplicities of the execution at the twin numbers of the columns of the form. -/
abbrev colMult (σ : ClassLabelling (TwinClass E.B) (TwinClass (transposeTable E.B))) :=
  stageColMult E.left E.right σ (E.root σ) E.n'

variable (hl : 0 < l) (hr : 0 < r) (hA : ∀ x y, A x y ≠ 0)
  {σ : ClassLabelling (TwinClass E.B) (TwinClass (transposeTable E.B))} (hσ : E.result = some σ)
include hl hr hA hσ

theorem sum_rowMult (a : Fin σ.m) (d : ℕ) :
    ∑ k, (E.rowMult σ k : ℂ) * (E.resultForm hl hr hA hσ).rowPhase 0 a k ^ d =
      weightedSum E.left E.right σ E.n (E.root σ) (fun _ => false, a) d :=
  sum_stageRowMult E.left E.right σ (E.root σ) hl hr E.purification.1 rfl
    (E.steps_of_result hl hr hA hσ).1 E.n a d

theorem sum_colMult (a : Fin σ.m) (d : ℕ) :
    ∑ k, (E.colMult σ k : ℂ) * (E.resultForm hl hr hA hσ).colPhase 0 a k ^ d =
      weightedSum' E.left E.right σ E.n' (E.root σ) (fun _ => false, a) d :=
  sum_stageColMult E.left E.right σ (E.root σ) hl hr E.purification.1 rfl
    (E.steps_of_result hl hr hA hσ).1 E.n' a d

/-- **The multiplicities of the execution are admissible for the form**, on the rows. -/
theorem resultForm_rowAdmissible :
    (E.resultForm hl hr hA hσ).RowAdmissible (E.rowMult σ) := by
  obtain ⟨h2, -, hp⟩ := E.result_spec hσ
  obtain ⟨-, t2, t2', -, -⟩ := id h2
  exact stageRowMult_admissible E.left E.right σ (E.root σ) hl hr E.purification.1 rfl
    (E.steps_of_result hl hr hA hσ).1 (E.h_spec t2 t2').1 (E.admissible h2).1 hp.2.1.2.1

/-- **The multiplicities of the execution are admissible for the form**, on the columns. -/
theorem resultForm_colAdmissible :
    (E.resultForm hl hr hA hσ).ColAdmissible (E.colMult σ) := by
  obtain ⟨h2, -, hp⟩ := E.result_spec hσ
  obtain ⟨-, t2, t2', -, -⟩ := id h2
  exact stageColMult_admissible E.left E.right σ (E.root σ) hl hr E.purification.1 rfl
    (E.steps_of_result hl hr hA hσ).1 (E.h_spec t2 t2').2 (E.admissible h2).2 hp.2.1.2.2

omit hl hr hA in
/-- **The matrix returned by an execution as a twinned expansion** of the Hadamard factor of
the stage. -/
def returnedExpansion : TwinnedBlockExpansion (hadamard E.left E.right σ) (E.returnedMatrix σ) :=
  Stages.returnedExpansion E.left E.right σ E.n E.n' (E.root σ)
    (E.admissible (E.result_spec hσ).1).1.1 (E.admissible (E.result_spec hσ).1).2.1
    (E.result_spec hσ).1.2.1 (E.result_spec hσ).1.2.2.1 (E.result_spec hσ).2.2.2.1.2.1
    (E.result_spec hσ).2.2.2.1.2.2

omit hl hr hA in
theorem returnedExpansion_rowPowerSum (a : Fin σ.m) (d : ℕ) :
    (E.returnedExpansion hσ).rowPowerSum a d =
      weightedSum E.left E.right σ E.n (E.root σ) (fun _ => false, a) d :=
  Stages.returnedExpansion_rowPowerSum _ _ _ _ _ _ _ _ _ _ _ _ a d

omit hl hr hA in
theorem returnedExpansion_colPowerSum (a : Fin σ.m) (d : ℕ) :
    (E.returnedExpansion hσ).colPowerSum a d =
      weightedSum' E.left E.right σ E.n' (E.root σ) (fun _ => false, a) d :=
  Stages.returnedExpansion_colPowerSum _ _ _ _ _ _ _ _ _ _ _ _ a d

end Execution

/-! ### Bipartite blocks of algebraic numbers -/

section BlockQbar

variable {A : Fin l → Fin r → Qbar} (hl : 0 < l) (hr : 0 < r) (hA : ∀ x y, A x y ≠ 0)
  (E : Execution fun x y => qbarι (A x y))
  {σ : ClassLabelling (TwinClass E.B) (TwinClass (transposeTable E.B))} (hσ : E.result = some σ)

theorem qbar_roots : ∀ z : ℂ, IsOfFinOrder z → ∃ w, qbarι w = z :=
  exists_preimage_of_isOfFinOrder qbarι

/-- **The normal form of the block found by an execution**: the form of the purification, carried
back to the block and pulled back to the algebraic numbers. -/
def Execution.blockForm : BipartiteNormalForm A :=
  ((E.resultForm hl hr (image_ne_zero hA) hσ).transferForm E.purification.1 (image_ne_zero hA)
    E.purification.2.2.symm).pull qbar_roots qbarι.injective

include hl hr hA hσ

theorem Execution.blockForm_rowPhase (s a k) :
    qbarι ((E.blockForm hl hr hA hσ).rowPhase s a k) =
      (E.resultForm hl hr (image_ne_zero hA) hσ).rowPhase s a k :=
  map_pre (NormalForm.mem_range_of_isOfFinOrder qbar_roots
    ((E.resultForm hl hr (image_ne_zero hA) hσ).rowPhase_root s a k))

theorem Execution.blockForm_colPhase (s a k) :
    qbarι ((E.blockForm hl hr hA hσ).colPhase s a k) =
      (E.resultForm hl hr (image_ne_zero hA) hσ).colPhase s a k :=
  map_pre (NormalForm.mem_range_of_isOfFinOrder qbar_roots
    ((E.resultForm hl hr (image_ne_zero hA) hσ).colPhase_root s a k))

theorem Execution.blockForm_hadamard (a b) :
    qbarι ((E.blockForm hl hr hA hσ).hadamard a b) = hadamard E.left E.right σ a b :=
  map_pre (NormalForm.mem_range_of_isOfFinOrder qbar_roots
    ((E.resultForm hl hr (image_ne_zero hA) hσ).hadamard_isRootHadamard.1 a b))

theorem Execution.blockForm_rowAdmissible :
    (E.blockForm hl hr hA hσ).RowAdmissible (E.rowMult σ) := by
  set FB := E.resultForm hl hr (image_ne_zero hA) hσ
  set FA := FB.transferForm E.purification.1 (image_ne_zero hA) E.purification.2.2.symm
  have h1 := E.resultForm_rowAdmissible hl hr (image_ne_zero hA) hσ
  have hφ : (fun s a k => qbarι ((E.blockForm hl hr hA hσ).rowPhase s a k)) = FB.rowPhase := by
    funext s a k
    exact E.blockForm_rowPhase hl hr hA hσ s a k
  have hμ : ∀ k k', FB.rowMagnitude k = FB.rowMagnitude k' ↔
      (E.blockForm hl hr hA hσ).rowMagnitude k = (E.blockForm hl hr hA hσ).rowMagnitude k' := by
    intro k k'
    have hc := FA.rowMagnitude_reduced.1 FA.firstRowTwin
    have e : ∀ k, qbarι ((E.blockForm hl hr hA hσ).rowMagnitude k) =
        FA.rowMagnitude k / FA.rowMagnitude FA.firstRowTwin := fun k =>
      map_pre (FA.mem_range_rowMagnitude qbar_roots k)
    calc FB.rowMagnitude k = FB.rowMagnitude k' ↔ FA.rowMagnitude k = FA.rowMagnitude k' :=
          (FB.purRowTransfer_pattern E.purification.1 (image_ne_zero hA)
            E.purification.2.2.symm k k').symm
      _ ↔ FA.rowMagnitude k / FA.rowMagnitude FA.firstRowTwin =
          FA.rowMagnitude k' / FA.rowMagnitude FA.firstRowTwin := (div_left_inj' hc).symm
      _ ↔ qbarι ((E.blockForm hl hr hA hσ).rowMagnitude k) =
          qbarι ((E.blockForm hl hr hA hσ).rowMagnitude k') := by rw [e k, e k']
      _ ↔ _ := qbarι.injective.eq_iff
  have h2 := (admissibleMultiplicities_map_iff qbarι (E.blockForm hl hr hA hσ).rowPhase
    (E.blockForm hl hr hA hσ).rowMagnitude FB.rowMagnitude hμ (E.rowMult σ)).mp
  rw [hφ] at h2
  exact h2 h1

theorem Execution.blockForm_colAdmissible :
    (E.blockForm hl hr hA hσ).ColAdmissible (E.colMult σ) := by
  set FB := E.resultForm hl hr (image_ne_zero hA) hσ
  set FA := FB.transferForm E.purification.1 (image_ne_zero hA) E.purification.2.2.symm
  have h1 := E.resultForm_colAdmissible hl hr (image_ne_zero hA) hσ
  have hφ : (fun s a k => qbarι ((E.blockForm hl hr hA hσ).colPhase s a k)) = FB.colPhase := by
    funext s a k
    exact E.blockForm_colPhase hl hr hA hσ s a k
  have hμ : ∀ k k', FB.colMagnitude k = FB.colMagnitude k' ↔
      (E.blockForm hl hr hA hσ).colMagnitude k = (E.blockForm hl hr hA hσ).colMagnitude k' := by
    intro k k'
    have hc := FA.colMagnitude_reduced.1 FA.firstColTwin
    have e : ∀ k, qbarι ((E.blockForm hl hr hA hσ).colMagnitude k) =
        FA.colMagnitude k / FA.colMagnitude FA.firstColTwin := fun k =>
      map_pre (FA.mem_range_colMagnitude qbar_roots k)
    calc FB.colMagnitude k = FB.colMagnitude k' ↔ FA.colMagnitude k = FA.colMagnitude k' :=
          (FB.purColTransfer_pattern E.purification.1 (image_ne_zero hA)
            E.purification.2.2.symm k k').symm
      _ ↔ FA.colMagnitude k / FA.colMagnitude FA.firstColTwin =
          FA.colMagnitude k' / FA.colMagnitude FA.firstColTwin := (div_left_inj' hc).symm
      _ ↔ qbarι ((E.blockForm hl hr hA hσ).colMagnitude k) =
          qbarι ((E.blockForm hl hr hA hσ).colMagnitude k') := by rw [e k, e k']
      _ ↔ _ := qbarι.injective.eq_iff
  have h2 := (admissibleMultiplicities_map_iff qbarι (E.blockForm hl hr hA hσ).colPhase
    (E.blockForm hl hr hA hσ).colMagnitude FB.colMagnitude hμ (E.colMult σ)).mp
  rw [hφ] at h2
  exact h2 h1

omit hl hr hA in
theorem Execution.returned_isOfFinOrder (u v) : IsOfFinOrder (E.returnedMatrix σ u v) := by
  obtain ⟨-, -, hp⟩ := E.result_spec hσ
  rw [(E.returnedExpansion hσ).entry u v]
  exact ((IsOfFinOrder.one.mul ((E.returnedExpansion hσ).rowPhase_finOrder u)).mul
    ((E.returnedExpansion hσ).colPhase_finOrder v)).mul (hp.2.1.1.1 _ _)

omit hl hr hA in
theorem Execution.map_returnedQbar :
    ((E.returnedMatrix σ).map (pre qbarι)).map qbarι = E.returnedMatrix σ := by
  ext u v
  exact map_pre (NormalForm.mem_range_of_isOfFinOrder qbar_roots
    (E.returned_isOfFinOrder hσ u v))

/-- The matrix returned, read over the algebraic numbers, as a twinned expansion of the Hadamard
factor of the form of the block. -/
def Execution.returnedQbarExpansion :
    TwinnedBlockExpansion (E.blockForm hl hr hA hσ).hadamard
      ((E.returnedMatrix σ).map (pre qbarι)) where
  rowIndex := (E.returnedExpansion hσ).rowIndex
  colIndex := (E.returnedExpansion hσ).colIndex
  rowIndex_surjective := (E.returnedExpansion hσ).rowIndex_surjective
  colIndex_surjective := (E.returnedExpansion hσ).colIndex_surjective
  scale := 1
  scale_ne_zero := one_ne_zero
  rowPhase u := pre qbarι ((E.returnedExpansion hσ).rowPhase u)
  colPhase v := pre qbarι ((E.returnedExpansion hσ).colPhase v)
  rowPhase_finOrder u := by
    rw [← isOfFinOrder_map_iff qbarι qbarι.injective, map_pre (NormalForm.mem_range_of_isOfFinOrder
      qbar_roots ((E.returnedExpansion hσ).rowPhase_finOrder u))]
    exact (E.returnedExpansion hσ).rowPhase_finOrder u
  colPhase_finOrder v := by
    rw [← isOfFinOrder_map_iff qbarι qbarι.injective, map_pre (NormalForm.mem_range_of_isOfFinOrder
      qbar_roots ((E.returnedExpansion hσ).colPhase_finOrder v))]
    exact (E.returnedExpansion hσ).colPhase_finOrder v
  entry u v := by
    apply qbarι.injective
    have e1 := congrFun (congrFun (E.map_returnedQbar hσ) u) v
    simp only [Matrix.map_apply] at e1
    simp only [Matrix.map_apply, map_mul, map_one]
    rw [e1, map_pre (NormalForm.mem_range_of_isOfFinOrder qbar_roots
        ((E.returnedExpansion hσ).rowPhase_finOrder u)),
      map_pre (NormalForm.mem_range_of_isOfFinOrder qbar_roots
        ((E.returnedExpansion hσ).colPhase_finOrder v))]
    erw [E.blockForm_hadamard hl hr hA hσ]
    exact (E.returnedExpansion hσ).entry u v

theorem Execution.returnedQbar_rowPowerSum (a : Fin σ.m) (d : ℕ) :
    (E.returnedQbarExpansion hl hr hA hσ).rowPowerSum a d =
      ∑ k, (E.rowMult σ k : Qbar) * (E.blockForm hl hr hA hσ).rowPhase 0 a k ^ d := by
  apply qbarι.injective
  have l1 : qbarι ((E.returnedQbarExpansion hl hr hA hσ).rowPowerSum a d) =
      (E.returnedExpansion hσ).rowPowerSum a d := by
    unfold TwinnedBlockExpansion.rowPowerSum
    rw [map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_pow]
    exact congrArg (· ^ d) (map_pre (NormalForm.mem_range_of_isOfFinOrder qbar_roots
      ((E.returnedExpansion hσ).rowPhase_finOrder u)))
  rw [l1, E.returnedExpansion_rowPowerSum hσ, ← E.sum_rowMult hl hr (image_ne_zero hA) hσ, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_natCast, map_pow]
  erw [E.blockForm_rowPhase hl hr hA hσ]
  rfl

theorem Execution.returnedQbar_colPowerSum (a : Fin σ.m) (d : ℕ) :
    (E.returnedQbarExpansion hl hr hA hσ).colPowerSum a d =
      ∑ k, (E.colMult σ k : Qbar) * (E.blockForm hl hr hA hσ).colPhase 0 a k ^ d := by
  apply qbarι.injective
  have l1 : qbarι ((E.returnedQbarExpansion hl hr hA hσ).colPowerSum a d) =
      (E.returnedExpansion hσ).colPowerSum a d := by
    unfold TwinnedBlockExpansion.colPowerSum
    rw [map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_pow]
    exact congrArg (· ^ d) (map_pre (NormalForm.mem_range_of_isOfFinOrder qbar_roots
      ((E.returnedExpansion hσ).colPhase_finOrder v)))
  rw [l1, E.returnedExpansion_colPowerSum hσ, ← E.sum_colMult hl hr (image_ne_zero hA) hσ, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_natCast, map_pow]
  erw [E.blockForm_colPhase hl hr hA hσ]
  rfl

/-- **The matrix returned by an execution is a twinned Hadamard matrix and a Hadamard part of a
normal form of the block** (Theorem 40.1, bipartite blocks): read over the algebraic numbers, it
is the Hadamard factor of the stage with each index repeated as a class of twins with phases, and
a Hadamard part of the normal form `blockForm` of the block. -/
theorem Execution.returned_isHadamardPart :
    ∃ D : Matrix _ _ Qbar, D.map qbarι = E.returnedMatrix σ ∧
      SymPlGH.Classification.IsTwinnedHadamardBlock D ∧
      ∃ F : BipartiteNormalForm A, F.IsHadamardPartOf D := by
  classical
  set F := E.blockForm hl hr hA hσ
  set T := E.returnedQbarExpansion hl hr hA hσ
  have hn := E.blockForm_rowAdmissible hl hr hA hσ
  have hn' := E.blockForm_colAdmissible hl hr hA hσ
  have hrow := E.returnedQbar_rowPowerSum hl hr hA hσ
  have hcol := E.returnedQbar_colPowerSum hl hr hA hσ
  refine ⟨(E.returnedMatrix σ).map (pre qbarι), E.map_returnedQbar hσ, ?_,
    F, F.isHadamardPartOf_of_powerSum hn hn' T hrow hcol⟩
  have card_row : ∀ a, Fintype.card {u // T.rowIndex u = a} = ∑ k, E.rowMult σ k := by
    intro a
    have e := hrow a 0
    simp only [pow_zero, mul_one] at e
    unfold TwinnedBlockExpansion.rowPowerSum at e
    simp only [pow_zero, Finset.sum_const, nsmul_eq_mul, mul_one] at e
    rw [Fintype.card_subtype]
    exact_mod_cast e
  have card_col : ∀ a, Fintype.card {v // T.colIndex v = a} = ∑ k, E.colMult σ k := by
    intro a
    have e := hcol a 0
    simp only [pow_zero, mul_one] at e
    unfold TwinnedBlockExpansion.colPowerSum at e
    simp only [pow_zero, Finset.sum_const, nsmul_eq_mul, mul_one] at e
    rw [Fintype.card_subtype]
    exact_mod_cast e
  refine ⟨F.order, F.hadamard, F.order_pos,
    ⟨fun a b => isOfFinOrder_iff_pow_eq_one.1 (F.hadamard_isRootHadamard.1 a b),
      F.hadamard_isRootHadamard.2⟩, ⟨?_⟩⟩
  exact
    { rowTwins := ∑ k, E.rowMult σ k
      colTwins := ∑ k, E.colMult σ k
      rowTwins_pos := Finset.sum_pos (fun k _ => hn.1 k) ⟨⟨0, F.rowTwins_pos⟩, Finset.mem_univ _⟩
      colTwins_pos := Finset.sum_pos (fun k _ => hn'.1 k) ⟨⟨0, F.colTwins_pos⟩, Finset.mem_univ _⟩
      rowColour := equivOfFibres T.rowIndex card_row
      colColour := equivOfFibres T.colIndex card_col
      scale := 1
      scale_ne_zero := one_ne_zero
      rowPhase := fun a k => T.rowPhase ((equivOfFibres T.rowIndex card_row).symm (a, k))
      colPhase := fun a k => T.colPhase ((equivOfFibres T.colIndex card_col).symm (a, k))
      rowPhase_root := fun a k => isOfFinOrder_iff_pow_eq_one.1 (T.rowPhase_finOrder _)
      colPhase_root := fun a k => isOfFinOrder_iff_pow_eq_one.1 (T.colPhase_finOrder _)
      entry := fun a k a' k' => by
        have h1 := equivOfFibres_fst T.rowIndex card_row
          ((equivOfFibres T.rowIndex card_row).symm (a, k))
        have h2 := equivOfFibres_fst T.colIndex card_col
          ((equivOfFibres T.colIndex card_col).symm (a', k'))
        rw [Equiv.apply_symm_apply] at h1 h2
        rw [T.entry, ← h1, ← h2]
        rfl }

end BlockQbar

/-! ### Nonbipartite blocks: the form found by an execution -/

namespace SymmetricExecution

variable {A : Fin q → Fin q → ℂ} (E : SymmetricExecution A)

/-- **The normal form of the purification found by an execution** on a nonbipartite block. -/
def resultForm (hq : 0 < q) (hA : ∀ x y, A x y ≠ 0) (symm : ∀ x y, A x y = A y x)
    {σ : SymLabelling (TwinClass E.B)} (hσ : E.result = some σ) : NormalForm E.B :=
  haveI : NeZero q := ⟨hq.ne'⟩
  (toLabelling E.colours E.colours σ.both (E.root σ)).toNormalForm
    (E.toLabelling_symmetric σ (E.root σ)) (E.B_symm hA symm)
    (E.steps_of_result hq hA symm hσ).1 (E.steps_of_result hq hA symm hσ).2.1
    (E.steps_of_result hq hA symm hσ).2.2

/-- The multiplicities of the execution at the twin numbers of the form. -/
abbrev resultMult (σ : SymLabelling (TwinClass E.B)) :=
  stageRowMult E.colours E.colours σ.both (E.root σ) E.n

variable (hq : 0 < q) (hA : ∀ x y, A x y ≠ 0) (symm : ∀ x y, A x y = A y x)
  {σ : SymLabelling (TwinClass E.B)} (hσ : E.result = some σ)
include hq hA symm hσ

theorem sum_resultMult (a : Fin σ.m) (d : ℕ) :
    ∑ k, (E.resultMult σ k : ℂ) * (E.resultForm hq hA symm hσ).phase 0 a k ^ d =
      weightedSum E.colours E.colours σ.both E.n (E.root σ) (fun _ => false, a) d :=
  sum_stageRowMult E.colours E.colours σ.both (E.root σ) hq hq E.purification.1
    (E.transpose_B hA symm) (E.steps_of_result hq hA symm hσ).1 E.n a d

/-- **The multiplicities of the execution are admissible for the form.** -/
theorem resultForm_admissible : (E.resultForm hq hA symm hσ).Admissible (E.resultMult σ) := by
  obtain ⟨h2, -, hp, -⟩ := E.result_spec hσ
  obtain ⟨-, t2, -, -, -⟩ := id h2
  exact stageRowMult_admissible E.colours E.colours σ.both (E.root σ) hq hq E.purification.1
    (E.transpose_B hA symm) (E.steps_of_result hq hA symm hσ).1 (E.h_spec t2) (E.admissible h2)
    hp.2.1.2.1

omit hσ in
/-- The two phases of the stage agree on a nonbipartite block. -/
theorem phase'_eq (y : Fin q) :
    phase' E.colours E.colours σ.both (E.root σ) y = phase E.colours E.colours σ.both (E.root σ) y := by
  have live := E.purification.1
  rw [← colPhaseOf_eq E.colours E.colours σ.both (E.root σ) hq hq live (E.transpose_B hA symm),
    ← rowPhaseOf_eq E.colours E.colours σ.both (E.root σ) hq hq live (E.transpose_B hA symm)]
  exact (E.toLabelling_symmetric σ (E.root σ)).colPhaseOf_eq (E.B_symm hA symm) y

/-- **The matrix returned by an execution on a nonbipartite block as a twinned expansion** of the
Hadamard factor of the stage. -/
def returnedExpansion :
    TwinnedExpansion (hadamard E.colours E.colours σ.both) (E.returnedMatrix σ) :=
  let T := Stages.returnedExpansion E.colours E.colours σ.both E.n E.n (E.root σ)
    (E.admissible (E.result_spec hσ).1).1 (E.admissible (E.result_spec hσ).1).1
    (E.result_spec hσ).1.2.1 (E.result_spec hσ).1.2.1 (E.result_spec hσ).2.2.1.2.1.2.1
    (E.result_spec hσ).2.2.1.2.1.2.2
  { index := T.rowIndex
    index_surjective := T.rowIndex_surjective
    scale := 1
    scale_ne_zero := one_ne_zero
    phase := T.rowPhase
    phase_finOrder := T.rowPhase_finOrder
    entry := fun u v => (T.entry u v).trans (by
      change 1 * T.rowPhase u * phase' E.colours E.colours σ.both (E.root σ) v.1.1 * _ = _
      rw [E.phase'_eq hq hA symm]
      rfl) }

theorem returnedExpansion_powerSum (a : Fin σ.m) (d : ℕ) :
    (E.returnedExpansion hq hA symm hσ).powerSum a d =
      weightedSum E.colours E.colours σ.both E.n (E.root σ) (fun _ => false, a) d :=
  Stages.returnedExpansion_rowPowerSum E.colours E.colours σ.both E.n E.n (E.root σ)
    (E.admissible (E.result_spec hσ).1).1 (E.admissible (E.result_spec hσ).1).1
    (E.result_spec hσ).1.2.1 (E.result_spec hσ).1.2.1 (E.result_spec hσ).2.2.1.2.1.2.1
    (E.result_spec hσ).2.2.1.2.1.2.2 a d

end SymmetricExecution

/-! ### Nonbipartite blocks of algebraic numbers -/

section SymQbar

theorem image_symm {A : Fin q → Fin q → Qbar} (hs : ∀ x y, A x y = A y x) :
    ∀ x y, qbarι (A x y) = qbarι (A y x) := fun x y => by rw [hs]

variable {A : Fin q → Fin q → Qbar} (hq : 0 < q) (hA : ∀ x y, A x y ≠ 0)
  (symm : ∀ x y, A x y = A y x) (E : SymmetricExecution fun x y => qbarι (A x y))
  {σ : SymLabelling (TwinClass E.B)} (hσ : E.result = some σ)


/-- **The normal form of a nonbipartite block found by an execution**. -/
def SymmetricExecution.blockForm : NormalForm A :=
  ((E.resultForm hq (image_ne_zero hA) (image_symm symm) hσ).transferForm E.purification.1
    (image_ne_zero hA) E.purification.2.2.symm).pull qbar_roots qbarι.injective

include hq hA symm hσ

theorem SymmetricExecution.blockForm_phase (s a k) :
    qbarι ((E.blockForm hq hA symm hσ).phase s a k) =
      (E.resultForm hq (image_ne_zero hA) (image_symm symm) hσ).phase s a k :=
  map_pre (NormalForm.mem_range_of_isOfFinOrder qbar_roots
    ((E.resultForm hq (image_ne_zero hA) (image_symm symm) hσ).phase_root s a k))

theorem SymmetricExecution.blockForm_hadamard (a b) :
    qbarι ((E.blockForm hq hA symm hσ).hadamard a b) = hadamard E.colours E.colours σ.both a b :=
  map_pre (NormalForm.mem_range_of_isOfFinOrder qbar_roots
    ((E.resultForm hq (image_ne_zero hA) (image_symm symm) hσ).hadamard_isRootHadamard.1 a b))

theorem SymmetricExecution.blockForm_admissible :
    (E.blockForm hq hA symm hσ).Admissible (E.resultMult σ) := by
  set FB := E.resultForm hq (image_ne_zero hA) (image_symm symm) hσ
  set FA := FB.transferForm E.purification.1 (image_ne_zero hA) E.purification.2.2.symm
  have h1 := E.resultForm_admissible hq (image_ne_zero hA) (image_symm symm) hσ
  have hφ : (fun s a k => qbarι ((E.blockForm hq hA symm hσ).phase s a k)) = FB.phase := by
    funext s a k
    exact E.blockForm_phase hq hA symm hσ s a k
  have hμ : ∀ k k', FB.magnitude k = FB.magnitude k' ↔
      (E.blockForm hq hA symm hσ).magnitude k = (E.blockForm hq hA symm hσ).magnitude k' := by
    intro k k'
    have hc := FA.magnitude_reduced.1 FA.firstTwin
    have e : ∀ k, qbarι ((E.blockForm hq hA symm hσ).magnitude k) =
        FA.magnitude k / FA.magnitude FA.firstTwin := fun k =>
      map_pre (FA.mem_range_magnitude qbar_roots k)
    calc FB.magnitude k = FB.magnitude k' ↔ FA.magnitude k = FA.magnitude k' :=
          (FB.purTransfer_pattern E.purification.1 (image_ne_zero hA)
            E.purification.2.2.symm k k').symm
      _ ↔ FA.magnitude k / FA.magnitude FA.firstTwin =
          FA.magnitude k' / FA.magnitude FA.firstTwin := (div_left_inj' hc).symm
      _ ↔ qbarι ((E.blockForm hq hA symm hσ).magnitude k) =
          qbarι ((E.blockForm hq hA symm hσ).magnitude k') := by rw [e k, e k']
      _ ↔ _ := qbarι.injective.eq_iff
  have h2 := (admissibleMultiplicities_map_iff qbarι (E.blockForm hq hA symm hσ).phase
    (E.blockForm hq hA symm hσ).magnitude FB.magnitude hμ (E.resultMult σ)).mp
  rw [hφ] at h2
  exact h2 h1

omit hq hA symm in
theorem SymmetricExecution.returned_isOfFinOrder (u v) :
    IsOfFinOrder (E.returnedMatrix σ u v) := by
  obtain ⟨-, -, hp, -⟩ := E.result_spec hσ
  let T := Stages.returnedExpansion E.colours E.colours σ.both E.n E.n (E.root σ)
    (E.admissible (E.result_spec hσ).1).1 (E.admissible (E.result_spec hσ).1).1
    (E.result_spec hσ).1.2.1 (E.result_spec hσ).1.2.1 (E.result_spec hσ).2.2.1.2.1.2.1
    (E.result_spec hσ).2.2.1.2.1.2.2
  refine (congrArg IsOfFinOrder (T.entry u v)).mpr ?_
  exact ((IsOfFinOrder.one.mul (T.rowPhase_finOrder u)).mul (T.colPhase_finOrder v)).mul
    (hp.2.1.1.1 _ _)

omit hq hA symm in
theorem SymmetricExecution.map_returnedQbar :
    ((E.returnedMatrix σ).map (pre qbarι)).map qbarι = E.returnedMatrix σ := by
  ext u v
  exact map_pre (NormalForm.mem_range_of_isOfFinOrder qbar_roots
    (E.returned_isOfFinOrder hσ u v))

/-- The matrix returned on a nonbipartite block, read over the algebraic numbers, as a twinned
expansion of the Hadamard factor of the form of the block. -/
def SymmetricExecution.returnedQbarExpansion :
    TwinnedExpansion (E.blockForm hq hA symm hσ).hadamard
      ((E.returnedMatrix σ).map (pre qbarι)) where
  index := (E.returnedExpansion hq (image_ne_zero hA) (image_symm symm) hσ).index
  index_surjective := (E.returnedExpansion hq (image_ne_zero hA) (image_symm symm) hσ).index_surjective
  scale := 1
  scale_ne_zero := one_ne_zero
  phase u := pre qbarι ((E.returnedExpansion hq (image_ne_zero hA) (image_symm symm) hσ).phase u)
  phase_finOrder u := by
    rw [← isOfFinOrder_map_iff qbarι qbarι.injective, map_pre (NormalForm.mem_range_of_isOfFinOrder
      qbar_roots ((E.returnedExpansion hq (image_ne_zero hA) (image_symm symm) hσ).phase_finOrder u))]
    exact (E.returnedExpansion hq (image_ne_zero hA) (image_symm symm) hσ).phase_finOrder u
  entry u v := by
    apply qbarι.injective
    have e1 := congrFun (congrFun (E.map_returnedQbar hσ) u) v
    simp only [Matrix.map_apply] at e1
    simp only [Matrix.map_apply, map_mul, map_one]
    rw [e1, map_pre (NormalForm.mem_range_of_isOfFinOrder qbar_roots
        ((E.returnedExpansion hq (image_ne_zero hA) (image_symm symm) hσ).phase_finOrder u)),
      map_pre (NormalForm.mem_range_of_isOfFinOrder qbar_roots
        ((E.returnedExpansion hq (image_ne_zero hA) (image_symm symm) hσ).phase_finOrder v))]
    erw [E.blockForm_hadamard hq hA symm hσ]
    exact (E.returnedExpansion hq (image_ne_zero hA) (image_symm symm) hσ).entry u v

theorem SymmetricExecution.returnedQbar_powerSum (a : Fin σ.m) (d : ℕ) :
    (E.returnedQbarExpansion hq hA symm hσ).powerSum a d =
      ∑ k, (E.resultMult σ k : Qbar) * (E.blockForm hq hA symm hσ).phase 0 a k ^ d := by
  apply qbarι.injective
  have l1 : qbarι ((E.returnedQbarExpansion hq hA symm hσ).powerSum a d) =
      (E.returnedExpansion hq (image_ne_zero hA) (image_symm symm) hσ).powerSum a d := by
    unfold TwinnedExpansion.powerSum
    rw [map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_pow]
    exact congrArg (· ^ d) (map_pre (NormalForm.mem_range_of_isOfFinOrder qbar_roots
      ((E.returnedExpansion hq (image_ne_zero hA) (image_symm symm) hσ).phase_finOrder u)))
  rw [l1, E.returnedExpansion_powerSum hq (image_ne_zero hA) (image_symm symm) hσ,
    ← E.sum_resultMult hq (image_ne_zero hA) (image_symm symm) hσ, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_natCast, map_pow]
  erw [E.blockForm_phase hq hA symm hσ]
  rfl

/-- **The matrix returned by an execution is a twinned Hadamard matrix and a Hadamard part of a
normal form of the block** (Theorem 40.1, nonbipartite blocks): read over the algebraic numbers, it
is the symmetric Hadamard factor of the stage with each index repeated as a class of twins with
phases, and a Hadamard part of the normal form `blockForm` of the block. -/
theorem SymmetricExecution.returned_isHadamardPart :
    ∃ D : Matrix _ _ Qbar, D.map qbarι = E.returnedMatrix σ ∧
      SymPlGH.Classification.IsTwinnedHadamard D ∧
      ∃ F : NormalForm A, F.IsHadamardPartOf D := by
  classical
  set F := E.blockForm hq hA symm hσ
  set T := E.returnedQbarExpansion hq hA symm hσ
  have hn := E.blockForm_admissible hq hA symm hσ
  have hsum := E.returnedQbar_powerSum hq hA symm hσ
  refine ⟨(E.returnedMatrix σ).map (pre qbarι), E.map_returnedQbar hσ, ?_,
    F, F.isHadamardPartOf_of_powerSum hn T hsum⟩
  have card : ∀ a, Fintype.card {u // T.index u = a} = ∑ k, E.resultMult σ k := by
    intro a
    have e := hsum a 0
    simp only [pow_zero, mul_one] at e
    unfold TwinnedExpansion.powerSum at e
    simp only [pow_zero, Finset.sum_const, nsmul_eq_mul, mul_one] at e
    rw [Fintype.card_subtype]
    exact_mod_cast e
  refine ⟨F.order, F.hadamard, F.order_pos,
    ⟨fun a b => isOfFinOrder_iff_pow_eq_one.1 (F.hadamard_isRootHadamard.1 a b),
      F.hadamard_isRootHadamard.2⟩, F.hadamard_symm, ⟨?_⟩⟩
  exact
    { twins := ∑ k, E.resultMult σ k
      twins_pos := Finset.sum_pos (fun k _ => hn.1 k) ⟨⟨0, F.twins_pos⟩, Finset.mem_univ _⟩
      colour := equivOfFibres T.index card
      scale := 1
      scale_ne_zero := one_ne_zero
      phase := fun a k => T.phase ((equivOfFibres T.index card).symm (a, k))
      phase_root := fun a k => isOfFinOrder_iff_pow_eq_one.1 (T.phase_finOrder _)
      entry := fun a k a' k' => by
        have h1 := equivOfFibres_fst T.index card ((equivOfFibres T.index card).symm (a, k))
        have h2 := equivOfFibres_fst T.index card ((equivOfFibres T.index card).symm (a', k'))
        rw [Equiv.apply_symm_apply] at h1 h2
        rw [T.entry, ← h1, ← h2]
        rfl }

end SymQbar

end SymPlGH.Paper.Stages
