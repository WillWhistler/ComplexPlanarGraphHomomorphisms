module

public import SymPlGH.Hardness.Ordinary.Chart.Endpoint
public import SymPlGH.Problem.HadamardUniformDualSaturation
public import SymPlGH.Problem.OppositeDiamondSupportDualTwins
public import SymPlGH.Problem.OppositeDiamondTwinBound
public import SymPlGH.Problem.OppositeDiamondSupportBound
public import SymPlGH.Problem.OppositeDiamondClassProjector

@[expose] public section

attribute [local simp] Function.swap

/-!
# Duality, the diamond relations and saturation at the selected pump

Lemmas 34.3 and 32.6, with Section 32.

The annihilator `D(X)` of Lemma 32.1 is
`hadamardColumnDual H hadamard X` (for the symmetric core the column and row
conventions agree), and the diamond `Δ` of Section 32 is
`realOppositeDiamond` (`realDiam_eq_realOppositeDiamond`).

* Lemmas 32.1 and 32.2: `dual_width_mul_le` (`|X| |D(X)| ≤ q` for uniform `X`),
  `IsSaturated`, `dual_dual_of_saturated` (`D(D(X)) = X`) and
  `isSaturated_dual`.
* Lemma 32.1: `diam_sameRow_iff_dual` (the twins of `Δ(A)` are `D(F_A)`).
* Lemma 34.3: `selectedSaturation`: at the selected pump `N`, with twin relation
  `E` of width `t` and support relation `F` of width `f = t·2^e`, the
  diamond `Δ(N)` is an actual full-row pump of the same ratio,
  `t·|D(E)| = q`, `f·|D(F)| = q`, `E` and `F` are saturated, the twins of
  `Δ(N)` are `D(F)`, its support is `D(E)`, and `Δ(P_E) = q·1_{D(E)}`.
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH SymPlGH.TwoSorted
  SymPlGH.Core
open scoped BigOperators Matrix

section Generic

variable {C : Type} [Fintype C] [DecidableEq C]

/-- The twin relation of a matrix: equal rows. -/
def twinSetoid (N : Matrix C C ℝ) : Setoid C := Setoid.ker fun a => N a

/-- **Saturation** (Lemma 32.2): a uniform relation of width `a` whose dual
has classes of `q / a` colours. -/
def IsSaturated (H : Matrix C C ℂ) (hadamard : H.IsHadamard) (X : Setoid C) (a : ℕ) : Prop :=
  ClassAverageWidth X a ∧
    ∀ i, (matrixAverageClass (hadamardColumnDual H hadamard X) i).card * a = Fintype.card C

omit [DecidableEq C] in
/-- The size of a class is the number of elements related to its representative. -/
theorem card_matrixAverageClass (X : Setoid C) (i : C) :
    (matrixAverageClass X i).card = Nat.card {j // X.r i j} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

omit [DecidableEq C] in
/-- Two equivalences, one inside the other, with classes of the larger no
bigger than those of the smaller, are equal. -/
theorem setoid_eq_of_le_of_card {X Y : Setoid C} (hle : X ≤ Y)
    (hcard : ∀ i, (matrixAverageClass Y i).card ≤ (matrixAverageClass X i).card) : X = Y := by
  apply le_antisymm hle
  intro i j hij
  have hsub : matrixAverageClass X i ⊆ matrixAverageClass Y i := fun k hk =>
    (mem_matrixAverageClass Y).mpr (hle ((mem_matrixAverageClass X).mp hk))
  have heq := Finset.eq_of_subset_of_card_le hsub (hcard i)
  have : j ∈ matrixAverageClass Y i := (mem_matrixAverageClass Y).mpr hij
  rw [← heq] at this
  exact (mem_matrixAverageClass X).mp this

variable (H : Matrix C C ℂ) (hadamard : H.IsHadamard)

omit [DecidableEq C] in
/-- A class average entry is nonzero exactly when the two points are related. -/
theorem matrixClassAverage_ne_zero_iff (X : Setoid C) (a b : C) :
    matrixClassAverage X a b ≠ 0 ↔ X.r a b := by
  classical
  unfold matrixClassAverage
  by_cases h : X.r a b
  · simp only [h, ite_true, ne_eq, inv_eq_zero, Nat.cast_eq_zero]
    exact iff_of_true (Finset.card_ne_zero.mpr ⟨a, (mem_matrixAverageClass X).mpr (X.refl a)⟩) trivial
  · simp [h]

omit [DecidableEq C] in
/-- Every class average entry is nonnegative. -/
theorem matrixClassAverage_nonneg (X : Setoid C) (a b : C) : 0 ≤ matrixClassAverage X a b := by
  classical
  unfold matrixClassAverage
  split_ifs <;> positivity

/-- **(Lemma 32.1)**: `|X| · |D(X)| ≤ q` for a uniform `X`. -/
theorem dual_width_mul_le (X : Setoid C) (a : ℕ) (hX : ClassAverageWidth X a) (i : C) :
    (matrixAverageClass (hadamardColumnDual H hadamard X) i).card * a ≤ Fintype.card C := by
  let S := matrixClassAverage X
  have h := supportWidth_mul_diamondTwinWidth_le H hadamard S (matrixClassAverage_nonneg X) i i
  have e1 : Nat.card {b // S i b ≠ 0} = a := by
    rw [← hX i, card_matrixAverageClass]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun b => matrixClassAverage_ne_zero_iff X i b)
  have e2 : Nat.card {j // realOppositeDiamond H S i = realOppositeDiamond H S j} =
      (matrixAverageClass (hadamardColumnDual H hadamard X) i).card := by
    rw [card_matrixAverageClass]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun j =>
      oppositeDiamond_sameRow_iff_dualSupport H hadamard S
        (classAverage_posSemidef_of_width X a hX) (matrixClassAverage_nonneg X) X
        (matrixClassAverage_ne_zero_iff X) i j)
  rw [e1, e2, mul_comm] at h
  exact h

/-- **(Lemma 32.2)**: at a saturated relation, `D(D(X)) = X`. -/
theorem dual_dual_of_saturated (symmetric : ∀ a b, H a b = H b a) {X : Setoid C} {a : ℕ}
    (a_pos : 0 < a) (sat : IsSaturated H hadamard X a) :
    hadamardColumnDual H hadamard (hadamardColumnDual H hadamard X) = X := by
  rcases isEmpty_or_nonempty C with hC | hne
  · ext i; exact hC.elim i
  obtain ⟨i0⟩ := hne
  set b := (matrixAverageClass (hadamardColumnDual H hadamard X) i0).card
  have hwidth : ClassAverageWidth (hadamardColumnDual H hadamard X) b := by
    intro i
    exact Nat.eq_of_mul_eq_mul_right a_pos ((sat.2 i).trans (sat.2 i0).symm)
  have hb : 0 < b := Finset.card_pos.mpr ⟨i0, (mem_matrixAverageClass _).mpr ((hadamardColumnDual H hadamard X).iseqv.refl i0)⟩
  exact (dual_eq_of_available_uniform_widths H hadamard (hadamardColumnDual H hadamard X) X b a hb
    hwidth sat.1 (le_hadamardColumnDual_dual H hadamard symmetric X) (sat.2 i0)).1

/-- The dual of a saturated relation is saturated, of the complementary
width. -/
theorem isSaturated_dual (symmetric : ∀ a b, H a b = H b a) {X : Setoid C} {a b : ℕ}
    (a_pos : 0 < a) (sat : IsSaturated H hadamard X a) (hab : a * b = Fintype.card C) :
    IsSaturated H hadamard (hadamardColumnDual H hadamard X) b := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · apply Nat.eq_of_mul_eq_mul_right a_pos
    rw [sat.2 i, mul_comm b, hab]
  · rw [dual_dual_of_saturated H hadamard symmetric a_pos sat, sat.1 i, hab]

/-- **(Lemmas 32.1 and 32.6)**, twins: the twins of the diamond of a nonnegative
positive semidefinite `A` whose nonzero pattern is an equivalence `F` are
the pairs related by `D(F)`. -/
theorem diam_sameRow_iff_dual (A : Matrix C C ℝ) (psd : A.PosSemidef) (nn : ∀ a b, 0 ≤ A a b)
    (F : Setoid C) (hF : ∀ a b, A a b ≠ 0 ↔ F.r a b) (i j : C) :
    realOppositeDiamond H A i = realOppositeDiamond H A j ↔
      (hadamardColumnDual H hadamard F).r i j :=
  oppositeDiamond_sameRow_iff_dualSupport H hadamard A psd nn F hF i j

open scoped Classical in
/-- **Lemma 34.3**, the conclusions at the selected pump. -/
structure SelectedSaturation (N : Matrix C C ℝ) where
  endN : NonnegEndpoint N
  endD : NonnegEndpoint (realOppositeDiamond H N)
  e_eq : endD.e = endN.e
  sizes : endD.t * (endN.t * 2 ^ endN.e) = Fintype.card C
  twin_sat : IsSaturated H hadamard (twinSetoid N) endN.t
  supp_sat : IsSaturated H hadamard endN.supp (endN.t * 2 ^ endN.e)
  diam_twin : ∀ i j, realOppositeDiamond H N i = realOppositeDiamond H N j ↔
    (hadamardColumnDual H hadamard endN.supp).r i j
  diam_supp : ∀ i j, realOppositeDiamond H N i j ≠ 0 ↔
    (hadamardColumnDual H hadamard (twinSetoid N)).r i j
  dual_twin : hadamardColumnDual H hadamard (hadamardColumnDual H hadamard (twinSetoid N)) =
    twinSetoid N
  dual_supp : hadamardColumnDual H hadamard (hadamardColumnDual H hadamard endN.supp) = endN.supp
  diam_twinAverage : ∀ i j, realOppositeDiamond H (matrixClassAverage (twinSetoid N)) i j =
    if (hadamardColumnDual H hadamard (twinSetoid N)).r i j then (Fintype.card C : ℝ) else 0

/-- **Lemma 34.3**, matrix form: if a nonnegative positive semidefinite `N`
and its diamond are nonnegative endpoints and the diamond's ratio is at most
that of `N`, all the conclusions of Lemma 34.3 hold. -/
theorem selectedSaturation_of_endpoints [Nonempty C] (symmetric : ∀ a b, H a b = H b a)
    (N : Matrix C C ℝ) (psd : N.PosSemidef) (nn : ∀ a b, 0 ≤ N a b) (endN : NonnegEndpoint N)
    (endD : NonnegEndpoint (realOppositeDiamond H N))
    (hratio : pumpRatio (realOppositeDiamond H N) ≤ pumpRatio N) :
    Nonempty (SelectedSaturation H hadamard N) := by
  classical
  obtain ⟨i0⟩ := ‹Nonempty C›
  set Δ := realOppositeDiamond H N with hΔ
  obtain ⟨B, _, Q, part, onto, pd, pull⟩ := endN.quotient
  have unit : IsUnit Q := pd.isUnit
  -- the exponents
  have hpow : 2 ^ endD.e ≤ 2 ^ endN.e := by
    have h := hratio
    rw [endD.ratio, endN.ratio] at h
    exact_mod_cast h
  have upper := supportWidth_mul_diamondTwinWidth_le H hadamard N nn i0 i0
  have lower := ambientCard_le_diamondSupportWidth_mul_twinWidth H hadamard N psd Q unit part
    onto pull i0 i0
  rw [endN.supp_width, endD.twin_width] at upper
  rw [endD.supp_width, endN.twin_width] at lower
  have tpos := endN.t_pos
  have tpos' := endD.t_pos
  have hpow_eq : 2 ^ endD.e = 2 ^ endN.e := by
    apply le_antisymm hpow
    have : endN.t * 2 ^ endN.e * endD.t ≤ endD.t * 2 ^ endD.e * endN.t := upper.trans lower
    have h2 : (endN.t * endD.t) * 2 ^ endN.e ≤ (endN.t * endD.t) * 2 ^ endD.e := by
      calc (endN.t * endD.t) * 2 ^ endN.e = endN.t * 2 ^ endN.e * endD.t := by ring
        _ ≤ endD.t * 2 ^ endD.e * endN.t := this
        _ = (endN.t * endD.t) * 2 ^ endD.e := by ring
    exact Nat.le_of_mul_le_mul_left h2 (Nat.mul_pos tpos tpos')
  have e_eq : endD.e = endN.e := Nat.pow_right_injective le_rfl hpow_eq
  have sizes : endD.t * (endN.t * 2 ^ endN.e) = Fintype.card C := by
    apply le_antisymm
    · rw [mul_comm]; exact upper
    · calc Fintype.card C ≤ endD.t * 2 ^ endD.e * endN.t := lower
        _ = endD.t * (endN.t * 2 ^ endN.e) := by rw [e_eq]; ring
  -- the twin relation of `N` is the kernel of the quotient map
  have hpart : ∀ a b, part a = part b ↔ (twinSetoid N).r a b := by
    intro a b
    change _ ↔ N a = N b
    rw [pull]
    exact (twinPullback_sameRow_iff Q unit part onto a b).symm
  have hker : Setoid.ker part = twinSetoid N := by
    ext a b; exact hpart a b
  have fibre : ∀ b, Nat.card {a // part a = b} = endN.t :=
    twinPullback_fibreWidth N Q unit part onto pull endN.t endN.twin_width
  have satRow : ∀ i, Nat.card {j // Δ i j ≠ 0} * endN.t = Fintype.card C := by
    intro i
    rw [endD.supp_width, e_eq, ← sizes]; ring
  have diam_twin : ∀ i j, Δ i = Δ j ↔ (hadamardColumnDual H hadamard endN.supp).r i j :=
    diam_sameRow_iff_dual H hadamard N psd nn endN.supp endN.supp_iff
  have diam_supp : ∀ i j, Δ i j ≠ 0 ↔ (hadamardColumnDual H hadamard (twinSetoid N)).r i j := by
    intro i j
    rw [oppositeDiamond_support_iff_phasesConstant_of_saturatedWidth H hadamard N psd Q unit part
      onto pull endN.t fibre i (satRow i) j]
    exact ⟨fun h a b hab => h a b ((hpart a b).mpr hab), fun h a b hab => h a b ((hpart a b).mp hab)⟩
  have twin_sat : IsSaturated H hadamard (twinSetoid N) endN.t := by
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [card_matrixAverageClass, ← endN.twin_width i]; rfl
    · rw [card_matrixAverageClass, ← satRow i]
      congr 1
      exact Nat.card_congr (Equiv.subtypeEquivRight fun j => (diam_supp i j).symm)
  have supp_sat : IsSaturated H hadamard endN.supp (endN.t * 2 ^ endN.e) := by
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [card_matrixAverageClass, ← endN.supp_width i]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun j => (endN.supp_iff i j).symm)
    · rw [card_matrixAverageClass, ← sizes, ← endD.twin_width i]
      congr 1
      exact Nat.card_congr (Equiv.subtypeEquivRight fun j => (diam_twin i j).symm)
  refine ⟨
    { endN := endN, endD := endD, e_eq := e_eq, sizes := sizes, twin_sat := twin_sat,
        supp_sat := supp_sat, diam_twin := diam_twin, diam_supp := diam_supp,
      dual_twin := dual_dual_of_saturated H hadamard symmetric endN.t_pos twin_sat,
      dual_supp := dual_dual_of_saturated H hadamard symmetric
        (Nat.mul_pos endN.t_pos (Nat.two_pow_pos _)) supp_sat,
      diam_twinAverage := fun i j => ?_ }⟩
  have := realOppositeDiamond_classAverage_eq_of_saturatedWidth H hadamard N psd Q unit part onto
    pull endN.t fibre i (satRow i) j
  rw [hker] at this
  exact this

end Generic

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- The core matrix of the lift is symmetric. -/
theorem core_symm_apply (a b : Fin L.order) : L.core a b = L.core b a := by
  have := congrFun (congrFun L.core_symmetric b) a
  simpa [Matrix.transpose_apply] using this

/-- **(Lemma 32.6)**: the diamond of a class actual pump is a class actual
full-row pump; the step of `diamondCompletion`, with the diamond named. -/
theorem classActualPump_realDiam (nh : ¬ IsTuringHard P) {X : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hX : ClassActualPump P L X) :
    ClassActualPump P L (realDiam L.core X) ∧ FullRow (realDiam L.core X) := by
  obtain ⟨hpump, T, hT, c, hc, hTX⟩ := hX
  have nnX := hpump.1
  obtain ⟨psdX, -⟩ := hpump.2
  have hex : ∃ a0, X a0 a0 ≠ 0 := by
    by_contra hall
    push Not at hall
    have hX0 : X * X = (0 : ℝ) • X := by
      ext a b
      simp [Matrix.mul_apply, psd_eq_zero_of_diag psdX (hall a)]
    exact (isPump_iff nnX psdX).mp hpump ⟨0, hX0⟩
  obtain ⟨a0, ha0⟩ := hex
  have hcd : ∀ a, X a a = 0 ∨ X a a = X a0 a0 := by
    intro a
    by_cases ha : X a a = 0
    · exact Or.inl ha
    · exact Or.inr (classPump_diag_eq nh ⟨hpump, T, hT, c, hc, hTX⟩ nnX ha ha0)
  have hc0 : 0 < X a0 a0 := lt_of_le_of_ne (nnX a0 a0) (Ne.symm ha0)
  set Y := realDiam L.core X
  have nnY : ∀ i j, 0 ≤ Y i j := fun i j => diam_nonneg psdX i j
  have psdY : Y.PosSemidef := diam_posSemidef nnX
  have hσ : 0 < ∑ c, ∑ d, X c d := by
    have h1 : X a0 a0 ≤ ∑ d, X a0 d :=
      Finset.single_le_sum (fun d _ => nnX a0 d) (Finset.mem_univ a0)
    have h2 : ∑ d, X a0 d ≤ ∑ c, ∑ d, X c d :=
      Finset.single_le_sum (f := fun c => ∑ d, X c d)
        (fun c _ => Finset.sum_nonneg fun d _ => nnX c d) (Finset.mem_univ a0)
    linarith
  refine ⟨⟨(isPump_iff nnY psdY).mpr ?_, physDiamond P L T, physDiamond_mem_lib hT.1,
    c * ((L.rowSize : ℂ) ^ 2 * L.scale ^ (2 * L.period)), ?_, ?_⟩, ?_⟩
  · rintro ⟨lam, hlam⟩
    exact (isPump_iff nnX psdX).mp hpump
      (flat_of_diam_flat core_unimodular core_rowOrth core_colOrth psdX nnX hc0 hcd ha0 hlam)
  · refine mul_ne_zero hc (mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ L.scale_ne_zero))
    exact_mod_cast L.rowSize_pos.ne'
  · ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofRealHom_eq_coe]
    rw [res_physDiamond_image hT i j]
    have hTe : ∀ c' d, P.field.complexEmbedding (res P L T c' d) = c * (X c' d : ℂ) := by
      intro c' d
      have := congrFun (congrFun hTX c') d
      simpa only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofRealHom_eq_coe]
        using this
    simp_rw [hTe]
    rw [← complex_diam_eq_real L.core (fun c' d => psd_symm psdX c' d) i j]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun d _ => ?_
    ring
  · intro i
    refine ⟨i, ?_⟩
    rw [show Y i i = ∑ c, ∑ d, X c d from diam_diag core_unimodular X i]
    exact hσ.ne'

/-- **(Lemmas 32.6 and 34.3)** (saturation at the selected pump): at a nonhard lift with
normalized diagonal, the selected pump `N` and its diamond are nonnegative
endpoints of one ratio, the twin and support relations of `N` are
saturated, the twins of `Δ(N)` are `D(F)`, its support is `D(E)`, and
`Δ(P_E) = q·1_{D(E)}`. -/
theorem selectedSaturation (I1 : ActualNonnegativeClassTheorem) (hdiag : ∀ a, L.core a a = 1)
    (nh : ¬ IsTuringHard P) {N : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hN : IsExtremalPump P L N) :
    Nonempty (SelectedSaturation L.core core_isHadamard N) := by
  obtain ⟨hpump, hfull, hmax⟩ := hN
  have nn := hpump.1.1
  have psd := hpump.1.2.1
  obtain ⟨hD, hDfull⟩ := classActualPump_realDiam nh hpump
  obtain ⟨endN⟩ := nonnegEndpoint_of_classActual I1 hdiag nh hpump.2 nn psd hfull
  obtain ⟨endD⟩ := nonnegEndpoint_of_classActual I1 hdiag nh hD.2 hD.1.1 hD.1.2.1 hDfull
  have hratio : pumpRatio (realDiam L.core N) ≤ pumpRatio N := by
    rcases hmax _ hD hDfull with h | ⟨h, -⟩
    · exact h.le
    · exact h.le
  rw [realDiam_eq_realOppositeDiamond] at endD hratio
  have : Nonempty (Fin L.order) := ⟨⟨0, L.order_pos⟩⟩
  exact selectedSaturation_of_endpoints L.core core_isHadamard core_symm_apply N psd nn endN endD
    hratio

end SymPlGH.Hardness.Ordinary
