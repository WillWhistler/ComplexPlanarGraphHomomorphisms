module

public import SymPlGH.Hardness.Ordinary.Channel.StableDual
public import SymPlGH.Hardness.Ordinary.Channel.NestedPositive

@[expose] public section

attribute [local simp] Function.swap

/-!
# The stabilised pair meets in the equality and joins to everything

See Section 32. At a stable
stage `R` with support `F` and `D = D(F)`, put `X = F ⊓ D`:

* `X` is uniform (meet indicator and the unary test), `F ⊔ D` is uniform with
  `|F ⊔ D| · |X| = |F| · |D| = q` (T66(b));
* `D(X) = F ⊔ D`: it contains `D(F) ⊔ D(D) = D ⊔ F` and its classes have at
  most `q / |X|` colours; so `X` is saturated with `X ⊆ D(X)`;
* `T = R ∘ 1_D` vanishes off `X`, and its block on an `X`-class is a principal
  block of `R`, positive definite and entrywise positive; by Lemma 32.7
  (`nestedBlocks_scalar`, fed by the crossed and unary tests of the level)
  every block is a scalar identity, so `X` is the equality and `F ⊔ D` is
  universal (`meet_join_of_stable`).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Channel

open Matrix SymPlGH.TwoSorted SymPlGH.Core
open scoped BigOperators Matrix Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] (Lv : ChannelLevel ι)

/-- The class average of a relation of width `w` is `w⁻¹` times its indicator. -/
theorem classAverage_eq_smul_indicator {X : Setoid ι} {w : ℕ} (hw : ClassAverageWidth X w) :
    matrixClassAverage X = (w : ℝ)⁻¹ • indicator X := by
  ext a b
  simp only [matrixClassAverage, indicator, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    hw a]
  split_ifs <;> simp

/-- A relation indicator is symmetric. -/
theorem indicator_isSymm (X : Setoid ι) : (indicator X).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, indicator, Matrix.of_apply]
  by_cases h : X.r a b
  · rw [ite_eq_left h, ite_eq_left (X.symm h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (X.symm h'))]

/-- The class average of a relation of constant width is symmetric. -/
theorem classAverage_isSymm {X : Setoid ι} {w : ℕ} (hw : ClassAverageWidth X w) :
    (matrixClassAverage X).IsSymm := by
  rw [classAverage_eq_smul_indicator hw]
  exact (indicator_isSymm X).smul _

/-- For a relation of positive width `w`, the indicator is `w` times the class average. -/
theorem indicator_eq_smul_classAverage {X : Setoid ι} {w : ℕ} (w0 : 0 < w)
    (hw : ClassAverageWidth X w) : indicator X = (w : ℝ) • matrixClassAverage X := by
  rw [classAverage_eq_smul_indicator hw, smul_smul, mul_inv_cancel₀ (by exact_mod_cast w0.ne'),
    one_smul]

/-- The indicator of a relation of positive constant width is positive semidefinite. -/
theorem indicator_posSemidef {X : Setoid ι} {w : ℕ} (w0 : 0 < w) (hw : ClassAverageWidth X w) :
    (indicator X).PosSemidef := by
  rw [indicator_eq_smul_classAverage w0 hw]
  exact (classAverage_posSemidef_of_width X w hw).smul (Nat.cast_nonneg w)

/-- A class average entry is nonzero exactly when the two points are related. -/
theorem classAverage_ne_zero_iff (X : Setoid ι) (a b : ι) :
    matrixClassAverage X a b ≠ 0 ↔ X.r a b := by
  simp only [matrixClassAverage]
  constructor
  · intro h; by_contra h'; rw [ite_eq_right h'] at h; exact h rfl
  · intro h
    rw [ite_eq_left h]
    have pos : 0 < (matrixAverageClass X a).card :=
      Finset.card_pos.mpr ⟨a, (mem_matrixAverageClass X).mpr (X.refl a)⟩
    exact inv_ne_zero (Nat.cast_ne_zero.mpr pos.ne')

/-- Every entry of a class average is nonnegative. -/
theorem classAverage_nonneg (X : Setoid ι) (a b : ι) : 0 ≤ matrixClassAverage X a b := by
  simp only [matrixClassAverage]; split_ifs <;> positivity

/-- The twin indicator of the diamond of a class average is the indicator of its dual. -/
theorem twinInd_diamond_classAverage {X : Setoid ι} {w : ℕ} (hw : ClassAverageWidth X w)
    (H : Matrix ι ι ℂ) (hH : H.IsHadamard) :
    twinInd (realOppositeDiamond H (matrixClassAverage X)) (Fintype.card ι) =
      indicator (hadamardColumnDual H hH X) := by
  have psd := classAverage_posSemidef_of_width X w hw
  have nn := classAverage_nonneg X
  have Dpsd := realOppositeDiamond_posSemidef H _ psd nn
  have sumP : ∀ a, ∑ b, matrixClassAverage X a b = 1 := by
    intro a
    simp only [matrixClassAverage]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have pos : 0 < (matrixAverageClass X a).card :=
      Finset.card_pos.mpr ⟨a, (mem_matrixAverageClass X).mpr (X.refl a)⟩
    change ((matrixAverageClass X a).card : ℝ) * _ = 1
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr pos.ne')
  have diag : ∀ a, realOppositeDiamond H (matrixClassAverage X) a a = Fintype.card ι := by
    intro a
    rw [realOppositeDiamond_diagonal _ _ hH a]
    simp [sumP]
  have rows := oppositeDiamond_sameRow_iff_dualSupport H hH _ psd nn X (classAverage_ne_zero_iff X)
  ext a b
  simp only [twinInd, indicator, Matrix.of_apply]
  have iff : realOppositeDiamond H (matrixClassAverage X) a b = Fintype.card ι ↔
      (hadamardColumnDual H hH X).r a b := by
    constructor
    · intro e; exact (rows a b).mp (rows_eq_of_entry_eq_diag Dpsd diag e)
    · intro e; rw [(rows a b).mpr e]; exact diag b
  by_cases hab : (hadamardColumnDual H hH X).r a b
  · rw [ite_eq_left (iff.mpr hab), ite_eq_left hab]
  · rw [ite_eq_right (mt iff.mp hab), ite_eq_right hab]

/-- **T67(c)**: the stabilised pair meets in the equality and joins to everything. -/
theorem meet_join_of_stable {R : Matrix ι ι ℝ} (h : Stage Lv R) (P : StableDual Lv R) :
    P.F ⊓ hadamardColumnDual Lv.H Lv.hadamard P.F = ⊥ ∧
      P.F ⊔ hadamardColumnDual Lv.H Lv.hadamard P.F = ⊤ := by
  have hH := Lv.hadamard
  have := h.nonempty
  set F := P.F
  set D := hadamardColumnDual Lv.H hH F
  have indX0 : indicator (F ⊓ D) = indicator F ⊙ indicator D := by
    ext a b
    simp only [indicator, Matrix.hadamard_apply, Matrix.of_apply]
    rw [show (F ⊓ D).r a b ↔ F.r a b ∧ D.r a b from Setoid.inf_iff_and]
    by_cases h1 : F.r a b <;> by_cases h2 : D.r a b <;> simp [h1, h2]
  set X := F ⊓ D with hXdef
  have f0 : 0 < P.f := lt_of_lt_of_le (by norm_num) P.two_le
  have e0 : 0 < P.e := by
    rcases Nat.eq_zero_or_pos P.e with h0 | h0
    · have := P.size; rw [h0, mul_zero] at this
      exact absurd this.symm (Fintype.card_ne_zero)
    · exact h0
  -- the meet
  have indX : indicator X = indicator F ⊙ indicator D := indX0
  have avX : Lv.Av (indicator X) := indX ▸ Lv.schur_mem P.avF P.avD
  obtain ⟨x, x0, wX⟩ := width_of_indicator Lv avX
  obtain ⟨j, wJ, hj⟩ := Lv.lattice P.avF P.avD P.wF P.wD wX
  have hq : j * x = Fintype.card ι := hj.trans P.size
  -- the dual of the meet is the join
  have le1 : F ⊔ D ≤ hadamardColumnDual Lv.H hH X := by
    refine sup_le ?_ ?_
    · have := hadamardColumnDual_antitone Lv.H hH (inf_le_right : X ≤ D)
      rwa [P.dualDual] at this
    · exact hadamardColumnDual_antitone Lv.H hH (inf_le_left : X ≤ F)
  have psdX := classAverage_posSemidef_of_width X x wX
  have rowsX := oppositeDiamond_sameRow_iff_dualSupport Lv.H hH _ psdX (classAverage_nonneg X) X
    (classAverage_ne_zero_iff X)
  have bound : ∀ i, (matrixAverageClass (hadamardColumnDual Lv.H hH X) i).card ≤ j := by
    intro i
    have := supportWidth_mul_diamondTwinWidth_le Lv.H hH _ (classAverage_nonneg X) i i
    rw [natCard_eq_class (X := X) (fun b => classAverage_ne_zero_iff X i b), wX,
      natCard_eq_class (X := hadamardColumnDual Lv.H hH X) (fun b => rowsX i b), ← hq,
      mul_comm j x] at this
    exact Nat.le_of_mul_le_mul_left this x0
  have dualX : hadamardColumnDual Lv.H hH X = F ⊔ D := by
    refine le_antisymm (fun a b hab => ?_) le1
    have sub : matrixAverageClass (F ⊔ D) a ⊆ matrixAverageClass (hadamardColumnDual Lv.H hH X) a :=
      fun b hb => (mem_matrixAverageClass _).mpr (le1 ((mem_matrixAverageClass _).mp hb))
    have eq := Finset.eq_of_subset_of_card_le sub (by rw [wJ a]; exact bound a)
    have : b ∈ matrixAverageClass (hadamardColumnDual Lv.H hH X) a :=
      (mem_matrixAverageClass _).mpr hab
    rw [← eq] at this
    exact (mem_matrixAverageClass _).mp this
  have wE : ClassAverageWidth (hadamardColumnDual Lv.H hH X) j := by rw [dualX]; exact wJ
  have incl : X ≤ hadamardColumnDual Lv.H hH X := by
    rw [dualX]; exact inf_le_left.trans le_sup_left
  -- availability of the two class averages
  have avPX : Lv.Av (matrixClassAverage X) := by
    rw [classAverage_eq_smul_indicator wX]
    have := Lv.smul_mem (c := ((x : ℚ))⁻¹) avX (inv_pos.mpr (by exact_mod_cast x0))
    simpa using this
  have avPE : Lv.Av (matrixClassAverage (hadamardColumnDual Lv.H hH X)) := by
    have j0 : 0 < j := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · rw [h0, zero_mul] at hq; exact absurd hq.symm Fintype.card_ne_zero
      · exact h0
    have psd := realOppositeDiamond_posSemidef Lv.H _ psdX (classAverage_nonneg X)
    have twin := Lv.twin_mem (c := Fintype.card ι) (Lv.diamond_mem avPX (classAverage_isSymm wX))
      (realOppositeDiamond_nonnegative _ _ psdX) psd (fun a => by
        rw [realOppositeDiamond_diagonal _ _ hH a]
        have : ∀ a', ∑ b, matrixClassAverage X a' b = 1 := by
          intro a'
          rw [classAverage_eq_smul_indicator wX]
          simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_indicator, wX a']
          exact inv_mul_cancel₀ (by exact_mod_cast x0.ne')
        simp [this]) (Nat.cast_pos.mpr Fintype.card_pos)
    rw [twinInd_diamond_classAverage wX Lv.H hH] at twin
    rw [classAverage_eq_smul_indicator wE]
    have := Lv.smul_mem (c := ((j : ℚ))⁻¹) twin (inv_pos.mpr (by exact_mod_cast j0))
    simpa using this
  -- the binary `T = R ∘ 1_D`
  set T := R ⊙ indicator D
  have Dsym : ∀ a b, D.r a b ↔ D.r b a := fun a b => ⟨D.symm, D.symm⟩
  have Tsym : T.IsSymm := by
    ext a b
    simp only [T, Matrix.transpose_apply, Matrix.hadamard_apply, indicator, Matrix.of_apply,
      h.symm.apply a b]
    by_cases hab : D.r a b
    · rw [ite_eq_left hab, ite_eq_left (D.symm hab)]
    · rw [ite_eq_right hab, ite_eq_right (fun h' => hab (D.symm h'))]
  have Tnn : ∀ a b, 0 ≤ T a b := fun a b => by
    simp only [T, Matrix.hadamard_apply, indicator, Matrix.of_apply]
    split_ifs <;> simp [h.nonneg a b]
  have Tpsd : T.PosSemidef := h.psd.hadamard (indicator_posSemidef e0 P.wD)
  have Toff : ∀ y y', ¬ X.r y y' → T y y' = 0 := by
    intro y y' hy
    simp only [T, Matrix.hadamard_apply, indicator, Matrix.of_apply]
    by_cases hd : D.r y y'
    · rw [ite_eq_left hd, mul_one]
      by_contra hR
      exact hy ⟨(P.supp y y').mp hR, hd⟩
    · rw [ite_eq_right hd, mul_zero]
  have Tblock : ∀ y₀ y y', X.r y₀ y → X.r y₀ y' → T y y' = R y y' := by
    intro y₀ y y' hy hy'
    have : D.r y y' := (X.trans (X.symm hy) hy').2
    simp only [T, Matrix.hadamard_apply, indicator, Matrix.of_apply, ite_eq_left this, mul_one]
  have Tdef : ∀ y₀ (v : ι → ℝ), (∀ y, ¬ X.r y₀ y → v y = 0) → v ≠ 0 → 0 < v ⬝ᵥ (T *ᵥ v) := by
    intro y₀ v hv hne
    have e : v ⬝ᵥ (T *ᵥ v) = v ⬝ᵥ (R *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : X.r y₀ y
      · congr 1
        refine Finset.sum_congr rfl fun y' _ => ?_
        by_cases hy' : X.r y₀ y'
        · rw [Tblock y₀ y y' hy hy']
        · rw [hv y' hy', mul_zero, mul_zero]
      · rw [hv y hy, zero_mul, zero_mul]
    rw [e]; exact h.posDef v hne
  -- `T²`
  have T2sym : (T * T).IsSymm := isSymm_mul_self Tsym
  have T2psd : (T * T).PosSemidef := by
    have := Matrix.posSemidef_conjTranspose_mul_self T
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, Tsym.eq] at this
  have T2nn : ∀ a b, 0 ≤ (T * T) a b := fun a b => by
    simp only [Matrix.mul_apply]; exact Finset.sum_nonneg fun c _ => mul_nonneg (Tnn a c) (Tnn c b)
  have T2off := off_mul Toff Toff
  have T2def : ∀ y₀ (v : ι → ℝ), (∀ y, ¬ X.r y₀ y → v y = 0) → v ≠ 0 →
      0 < v ⬝ᵥ ((T * T) *ᵥ v) := by
    intro y₀ v hv hne
    have Tv : T *ᵥ v ≠ 0 := by
      intro h0; have := Tdef y₀ v hv hne; rw [h0, dotProduct_zero] at this; exact lt_irrefl _ this
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Tsym.eq]
    rcases lt_or_eq_of_le (show 0 ≤ (T *ᵥ v) ⬝ᵥ (T *ᵥ v) from
      Finset.sum_nonneg fun i _ => mul_self_nonneg _) with hlt | heq
    · exact hlt
    · exact absurd (dotProduct_self_eq_zero.mp heq.symm) Tv
  -- the tests of the level
  have avT : Lv.Av T := Lv.schur_mem h.av P.avD
  have avT2 : Lv.Av (T * T) := Lv.mul_mem avT avT
  obtain ⟨hα, hγ⟩ := Lv.crossed X x j T avPX avPE wX wE (by rw [mul_comm]; exact hq) incl avT Tsym
    Tpsd Tnn Toff
  obtain ⟨-, hγ₂⟩ := Lv.crossed X x j (T * T) avPX avPE wX wE (by rw [mul_comm]; exact hq) incl
    avT2 T2sym T2psd T2nn T2off
  have hβ := Lv.oddUnary avT Tsym Tpsd Tnn
    (nestedUnary_pos hH Lv.symm incl Tsym Toff Tdef)
  have hβ₂ := Lv.oddUnary avT2 T2sym T2psd T2nn
    (nestedUnary_pos hH Lv.symm incl T2sym T2off T2def)
  have scalar := nestedBlocks_scalar hH Lv.symm incl wX Tsym Tpsd Toff Tdef hα hβ hγ hβ₂ hγ₂
  -- every `X`-class is a point
  have bot : X = ⊥ := by
    refine le_antisymm (fun y y' hyy => ?_) bot_le
    by_contra hne
    have hne' : y ≠ y' := hne
    obtain ⟨s, -, hs⟩ := scalar y
    have h1 := hs y y' (X.refl y) hyy
    rw [ite_eq_right hne', Tblock y y y' (X.refl y) hyy] at h1
    exact (P.supp y y').mpr hyy.1 h1
  refine ⟨bot, ?_⟩
  have x1 : x = 1 := by
    obtain ⟨a⟩ := ‹Nonempty ι›
    rw [← wX a]
    refine Finset.card_eq_one.mpr ⟨a, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨(mem_matrixAverageClass X).mpr (X.refl a), fun b hb => ?_⟩⟩
    have := (mem_matrixAverageClass X).mp hb
    rw [bot] at this
    exact this.symm
  rw [x1, mul_one] at hq
  refine le_antisymm le_top (fun a b _ => ?_)
  have full : matrixAverageClass (F ⊔ D) a = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [wJ a, hq])
  have : b ∈ matrixAverageClass (F ⊔ D) a := by rw [full]; exact Finset.mem_univ b
  exact (mem_matrixAverageClass _).mp this

end SymPlGH.Hardness.Ordinary.Channel
