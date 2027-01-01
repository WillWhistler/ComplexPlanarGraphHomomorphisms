module

public import SymPlGH.Hardness.Ordinary.Chart.ChartLattice
public import SymPlGH.Hardness.Ordinary.Chart.ChartTop
public import SymPlGH.Hardness.Ordinary.Chart.Relations
public import SymPlGH.Hardness.Ordinary.OddUnary

@[expose] public section

attribute [local simp] Function.swap

/-!
# The nested projection at the selected pump

Lemma 32.8 with Section 32 (Lemma 32.7): at a saturation datum of the selected pump `N`, with `F` the
support relation of `N`, `G = D F` and `Y = F ∧ G`, every `Y`-block of
`N ∘ 1_G` is a multiple of a projection (`chart_nested`).

Proof. `T = N ∘ 1_G / c` (`c` the diagonal of `N`) is exact adjoinable,
symmetric, positive semidefinite (Schur), nonnegative with unit diagonal and
vanishes off `Y`. The meet `Y` is saturated (`dual_inf_of_saturated`), so its
class average and that of `D Y` (a multiple of the diamond of the former,
`dual_eq_of_available_uniform_widths`) are exact adjoinable, and `Y ⊆ D Y`.
The crossed tests (`CrossedTestsStatement`, at the access of the top level
`levelAccess_exactAdjoinable`) give the rank-one equations at `T` and `T²`.
The even unary of the odd path is positive at a nonnegative `T` with positive
diagonal (`nestedUnary_pos_of_nonneg`: the frame vector of `z` at its own class
is constant there), and constant by the row unary test
(`rowUnary_exactAdjoinable`, through the full indicator, the support of the
diamond of the identity) and `oddUnary_exactAdjoinable`. Then
`nestedBlocks_projection` applies.
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.Core SymPlGH.TwoSorted
open SymPlGH.Hardness.Ordinary.Channel
open scoped BigOperators Matrix
open scoped Classical ComplexOrder

/-- **The crossed nonnegative tests** (Lemma 32.7) at a level with
access to a nonhard host whose available binaries are closed under natural
multiples, products, transposes and pendant squares (`nestedSquare`): for a uniform `X ⊆ D(X)` with `|X| |D X| = q` and
available class averages, every available symmetric positive semidefinite
nonnegative `T` vanishing off `X` satisfies the rank-one equations of the disc
values and of the profile Gram. -/
def CrossedTestsStatement : Prop :=
  ∀ {h : ℕ} (host : Presentation h), ¬ IsTuringHard host →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (hH : H.IsHadamard),
      (∀ i j, H i j = H j i) → ∀ (Av : Matrix ι ι ℝ → Prop), LevelAccess host H Av →
      (∀ (A : Matrix ι ι ℝ) (c : ℕ), Av A → Av ((c : ℝ) • A)) →
      (∀ A B : Matrix ι ι ℝ, Av A → Av B → Av (A * B)) → (∀ A : Matrix ι ι ℝ, Av A → Av Aᵀ) →
      (∀ A : Matrix ι ι ℝ, Av A → Av (nestedSquare H A)) →
      ∀ (X : Setoid ι) (a e : ℕ) (T : Matrix ι ι ℝ), Av (matrixClassAverage X) →
        Av (matrixClassAverage (hadamardColumnDual H hH X)) → ClassAverageWidth X a →
        ClassAverageWidth (hadamardColumnDual H hH X) e → a * e = Fintype.card ι →
        X ≤ hadamardColumnDual H hH X → Av T → T.IsSymm → T.PosSemidef →
        (∀ i j, 0 ≤ T i j) → (∀ y y', ¬ X.r y y' → T y y' = 0) →
        (∀ y₀, LocalRankOne (nestedNorm H X T y₀)) ∧ LocalRankOne (nestedProfile H X T)

section Generic

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The even unary of the odd path is positive** at a nonnegative `T` with
positive diagonal: the frame vector of `z` on its own class is the constant
`H(z, z)`, and `T` has positive row sums. -/
theorem nestedUnary_pos_of_nonneg {H : Matrix ι ι ℂ} (hH : H.IsHadamard)
    (hsym : ∀ i j, H i j = H j i) {X : Setoid ι} (incl : X ≤ hadamardColumnDual H hH X)
    {T : Matrix ι ι ℝ} (hT : T.IsSymm) (off : ∀ y y', ¬ X.r y y' → T y y' = 0)
    (nn : ∀ a b, 0 ≤ T a b) (diag : ∀ a, 0 < T a a) (z : ι) : 0 < nestedUnary H T z := by
  set w := toC T *ᵥ frameVec H X z z
  have hf (y : ι) : frameVec H X z z y = if X.r z y then H z z else 0 := by
    simp only [frameVec, ratio]
    split_ifs
    · rw [star_mul', star_star]
      calc star (H y z) * H z z * H y z = (star (H y z) * H y z) * H z z := by ring
        _ = H z z := by rw [star_mul_unit hH, one_mul]
    · rfl
  have hwz : w z = H z z * ((∑ y, T z y : ℝ) : ℂ) := by
    simp only [w, Matrix.mulVec, dotProduct, toC, Matrix.map_apply, hf, Complex.ofRealHom_eq_coe]
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with h
    · ring
    · rw [off z y h]; simp
  have hsum : 0 < ∑ y, T z y :=
    lt_of_lt_of_le (diag z) (Finset.single_le_sum (fun y _ => nn z y) (Finset.mem_univ z))
  have hHz : H z z ≠ 0 := fun h => by
    have := unit_mul_star hH z z
    rw [h, zero_mul] at this
    exact zero_ne_one this
  have wne : w ≠ 0 := fun h => by
    have := congrFun h z
    rw [hwz, Pi.zero_apply] at this
    rcases mul_eq_zero.mp this with h1 | h1
    · exact hHz h1
    · exact hsum.ne' (by exact_mod_cast h1)
  have entry := nestedEntry_eq hH hsym incl hT off z z z
  have gpos : 0 < (gramOf (fun z' => toC T *ᵥ frameVec H X z z') z z).re := by
    have : gramOf (fun z' => toC T *ᵥ frameVec H X z z') z z ≠ 0 :=
      fun h => wne (dotProduct_star_self_eq_zero.mp h)
    have nn' : 0 ≤ gramOf (fun z' => toC T *ᵥ frameVec H X z z') z z :=
      dotProduct_star_self_nonneg _
    exact (Complex.lt_def.mp (lt_of_le_of_ne nn' (Ne.symm this))).1
  rw [← entry, nestedEntry_self_re] at gpos
  refine lt_of_lt_of_le gpos (Finset.sum_le_sum fun y _ => ?_)
  split_ifs
  · exact le_rfl
  · exact Complex.normSq_nonneg _

end Generic

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- Exact adjoinability from real adjoinability and algebraic entries. -/
theorem exactAdjoinable_of_algebraic {M : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hM : RealAdjoinable L M) (alg : ∀ a b, IsAlgebraic ℚ (M a b)) : ExactAdjoinable L M :=
  exactAdjoinable_iff.mpr ⟨hM, fun a b => exists_qbar_reading
    ((isAlgebraic_algHom_iff (Complex.ofRealAm.restrictScalars ℚ) Complex.ofReal_injective).mpr
      (alg a b))⟩

/-- A relation indicator that is real adjoinable is exactly adjoinable. -/
theorem exactAdjoinable_setoidIndicator {S : Setoid (Fin L.order)}
    (h : RealAdjoinable L (setoidIndicator L S)) : ExactAdjoinable L (setoidIndicator L S) :=
  exactAdjoinable_of_algebraic h fun a b => by
    unfold setoidIndicator
    split_ifs
    · exact isAlgebraic_one
    · exact isAlgebraic_zero

/-- The diamond of the identity has every entry equal to the order. -/
theorem realDiam_one_apply (a b : Fin L.order) :
    realDiam L.core (1 : Matrix (Fin L.order) (Fin L.order) ℝ) a b = Fintype.card (Fin L.order) := by
  have hu (i j : Fin L.order) : Complex.normSq (L.core i j) = 1 := by
    have h1 : star (L.core i j) * L.core i j = 1 :=
      Unitary.star_mul_self_of_mem (core_isHadamard.apply_mem i j)
    have h2 : ((Complex.normSq (L.core i j) : ℝ) : ℂ) = 1 := by
      rw [Complex.normSq_eq_conj_mul_self]; exact h1
    exact_mod_cast h2
  simp only [realDiam, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  have each (c : Fin L.order) : (diamW L.core a b c * (starRingEnd ℂ) (diamW L.core a b c)).re = 1 := by
    rw [Complex.mul_conj, Complex.ofReal_re, diamW, Complex.normSq_mul, Complex.normSq_conj,
      hu, hu, one_mul]
  simp only [each, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- **The row unary test at the top level**: an exact adjoinable nonnegative
binary with positive row sums has constant row sums. -/
theorem rowUnary_exactAdjoinable (nh : ¬ IsTuringHard P) {A : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hA : ExactAdjoinable L A) (_nn : ∀ a b, 0 ≤ A a b) (pos : ∀ a, 0 < ∑ b, A a b) :
    ∀ a a', ∑ b, A a b = ∑ b, A a' b := by
  have hJ := (classIdentity_exact (L := L)).diam (fun a b => by
    rw [Matrix.one_apply, Matrix.one_apply]; simp only [eq_comm])
  have hJ' := hJ.supp
  have hJval (a b : Fin L.order) :
      (if realDiam L.core (1 : Matrix (Fin L.order) (Fin L.order) ℝ) a b ≠ 0 then (1 : ℝ) else 0)
        = 1 := by
    rw [ite_eq_left]
    rw [realDiam_one_apply, Fintype.card_fin]
    exact_mod_cast L.order_pos.ne'
  have hW := hA.mul hJ'
  intro a a'
  obtain ⟨R, hR, read⟩ := hW
  have readW (e : Fin L.order) :
      SymPlGH.Bridge.qbarComplexEmbedding (R e e) = ((∑ b, A e b : ℝ) : ℂ) := by
    rw [read]
    congr 1
    show ∑ b, A e b * _ = _
    simp only [hJval, mul_one]
  obtain ⟨Pal, ext, carries⟩ :=
    ClassAdjoinable.exists_palette L hR (initialPalette P) (initialPalette_carries_edge P)
  have hedge : Pal.Carries (edgeQbar P) := ext _ (initialPalette_carries_edge P)
  have := Pal.diag_eq hedge carries (fun e => ∑ b, A e b) readW
    (fun e => (pos e).le) nh (pos a).ne' (pos a').ne'
  exact this

/-- Exact adjoinable matrices are closed under natural multiples. -/
theorem exactAdjoinable_natSmul {A : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hA : ExactAdjoinable L A) (c : ℕ) : ExactAdjoinable L ((c : ℝ) • A) := by
  obtain ⟨R, hR, read⟩ := hA.smul (c : Qbar) (c : ℝ) (by simp)
  exact ⟨R, hR, fun a b => by rw [read]; simp [Matrix.smul_apply]⟩

/-- Uniform width read on the class average. -/
theorem matrixClassAverage_apply_of_width {Y : Setoid (Fin L.order)} {c : ℕ}
    (wY : ClassAverageWidth Y c) (a b : Fin L.order) :
    matrixClassAverage Y a b = if Y.r a b then (c : ℝ)⁻¹ else 0 := by
  unfold matrixClassAverage
  rw [wY a]

/-- **The crossed nonnegative tests at an ordinary lift** (Lemma 32.7), at
`H = L.core` with the exact adjoinable class matrices as available binaries:
for a uniform `X ⊆ D(X)` with `|X| |D X| = q` and available class averages,
every available symmetric positive semidefinite nonnegative `T` vanishing off
`X` satisfies the rank-one equations of the disc values and of the profile
Gram. -/
def CrossedTestsAt (L' : OrdLift P) : Prop :=
  ∀ (X : Setoid (Fin L'.order)) (a e : ℕ) (T : Matrix (Fin L'.order) (Fin L'.order) ℝ),
    ExactAdjoinable L' (matrixClassAverage X) →
    ExactAdjoinable L' (matrixClassAverage (hadamardColumnDual L'.core core_isHadamard X)) →
    ClassAverageWidth X a → ClassAverageWidth (hadamardColumnDual L'.core core_isHadamard X) e →
    a * e = Fintype.card (Fin L'.order) → X ≤ hadamardColumnDual L'.core core_isHadamard X →
    ExactAdjoinable L' T → T.IsSymm → T.PosSemidef → (∀ i j, 0 ≤ T i j) →
    (∀ y y', ¬ X.r y y' → T y y' = 0) →
    (∀ y₀, LocalRankOne (nestedNorm L'.core X T y₀)) ∧ LocalRankOne (nestedProfile L'.core X T)

/-- **The crossed nonnegative tests** (Lemma 32.7) at every ordinary lift of a
nonhard presentation. -/
def CrossedTestsExact : Prop :=
  ∀ {q' : ℕ} (P' : Presentation q'), ¬ IsTuringHard P' → ∀ L' : OrdLift P', CrossedTestsAt L'

/-- The crossed tests at every level give the crossed tests at an ordinary lift. -/
theorem CrossedTestsStatement.at (crossed : CrossedTestsStatement) (nh : ¬ IsTuringHard P)
    (L' : OrdLift P) : CrossedTestsAt L' :=
  fun X a e T => crossed P nh L'.core core_isHadamard
    (fun i j => (congrFun (congrFun L'.core_symmetric i) j).symm) (ExactAdjoinable L')
    (levelAccess_exactAdjoinable L') (fun _ c hA => exactAdjoinable_natSmul hA c)
    (fun _ _ hA hB => hA.mul hB) (fun _ hA => hA.transpose) (fun _ hA => exactAdjoinable_nestedSquare hA)
    X a e T

/-- The crossed tests at every level give the crossed tests at every ordinary lift. -/
theorem CrossedTestsStatement.exact (crossed : CrossedTestsStatement) : CrossedTestsExact :=
  fun _ nh L' => crossed.at nh L'

/-- **The nested projection** at a saturation datum of the selected pump. -/
theorem chart_nested (crossed : CrossedTestsAt L) (nh : ¬ IsTuringHard P)
    {X : Matrix (Fin L.order) (Fin L.order) ℝ} (hN : IsExtremalPump P L X)
    (S : SelectedSaturation L.core core_isHadamard X)
    (lat3 : LatticeWidths S.endN.supp (hadamardColumnDual L.core core_isHadamard S.endN.supp))
    (lat4 : LatticeWidths (hadamardColumnDual L.core core_isHadamard S.endN.supp)
      (hadamardColumnDual L.core core_isHadamard
        (hadamardColumnDual L.core core_isHadamard S.endN.supp))) :
    ∀ y₀, ∃ s : ℝ, ∀ y y',
      (S.endN.supp ⊓ hadamardColumnDual L.core core_isHadamard S.endN.supp).r y₀ y →
      (S.endN.supp ⊓ hadamardColumnDual L.core core_isHadamard S.endN.supp).r y₀ y' →
        ((X ⊙ indicator (hadamardColumnDual L.core core_isHadamard S.endN.supp)) *
          (X ⊙ indicator (hadamardColumnDual L.core core_isHadamard S.endN.supp))) y y' =
          s * (X ⊙ indicator (hadamardColumnDual L.core core_isHadamard S.endN.supp)) y y' := by
  have : Nonempty (Fin L.order) := ⟨⟨0, L.order_pos⟩⟩
  obtain ⟨hpump, -, -⟩ := hN
  have nn : ∀ a b, 0 ≤ X a b := hpump.1.1
  have psd : X.PosSemidef := hpump.1.2.1
  have hsym : ∀ a b, X a b = X b a := fun a b => by
    have := congrFun (congrFun psd.isHermitian a) b
    simpa [Matrix.conjTranspose_apply] using this.symm
  have hXa : ClassActual P L X := hpump.2
  have hHsym : ∀ i j, L.core i j = L.core j i := fun i j =>
    (congrFun (congrFun L.core_symmetric i) j).symm
  set D := hadamardColumnDual L.core core_isHadamard with hD
  set F := S.endN.supp with hF
  set G := D F with hG
  set Y := F ⊓ G with hY
  have hDG : D G = F := S.dual_supp
  set c := S.endN.c
  have hc : 0 < c := S.endN.c_pos
  have hdiag : ∀ a, X a a = c := S.endN.diag
  -- real adjoinability of the pump and of the indicators
  have hX : RealAdjoinable L X := realAdjoinable_of_classActual hXa nn
  have eF := exactAdjoinable_setoidIndicator
    (realAdjoinable_indicator_of_supp hX F S.endN.supp_iff)
  have hΔ : RealAdjoinable L (realOppositeDiamond L.core X) := by
    rw [← realDiam_eq_realOppositeDiamond]
    exact hX.diam hsym
  have eG := exactAdjoinable_setoidIndicator
    (realAdjoinable_indicator_of_twin hΔ S.endD G S.diam_twin)
  -- the normalized pump
  let T0 : Matrix (Fin L.order) (Fin L.order) ℝ := fun a b => c⁻¹ * X a b
  have eT0 : ExactAdjoinable L T0 :=
    exactAdjoinable_of_algebraic (RealAdjoinable.pos_mul hX (inv_pos.mpr hc)) fun a b => by
      have h := ratio_algebraic hXa a b a a (by rw [hdiag]; exact hc.ne')
      rwa [hdiag, div_eq_inv_mul] at h
  let T : Matrix (Fin L.order) (Fin L.order) ℝ := fun a b => T0 a b * setoidIndicator L G a b
  have eT : ExactAdjoinable L T := eT0.had eG
  have hTval (a b : Fin L.order) : T a b = if G.r a b then c⁻¹ * X a b else 0 := by
    simp only [T, T0, setoidIndicator]
    split_ifs <;> ring
  have hM (a b : Fin L.order) : (X ⊙ indicator G) a b = c * T a b := by
    rw [hTval, Matrix.hadamard_apply]
    unfold indicator
    by_cases h : G.r a b
    · rw [ite_eq_left h, ite_eq_left h, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul, mul_one]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, mul_zero]
  have offT : ∀ y y', ¬ Y.r y y' → T y y' = 0 := by
    intro y y' h
    rw [hTval]
    split_ifs with hg
    · have hf : ¬ F.r y y' := fun hf => h ⟨hf, hg⟩
      rw [show X y y' = 0 from by
        by_contra hx; exact hf ((S.endN.supp_iff y y').mp hx), mul_zero]
    · rfl
  have nnT : ∀ a b, 0 ≤ T a b := fun a b => by
    rw [hTval]; split_ifs
    · exact mul_nonneg (inv_nonneg.mpr hc.le) (nn a b)
    · exact le_rfl
  have diagT : ∀ a, T a a = 1 := fun a => by
    rw [hTval, ite_eq_left (G.refl' a), hdiag, inv_mul_cancel₀ hc.ne']
  have symmT : T.IsSymm := by
    ext a b
    rw [Matrix.transpose_apply, hTval, hTval, hsym b a]
    by_cases h : G.r a b
    · rw [ite_eq_left h, ite_eq_left (G.symm' h)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (G.symm' h')]
  -- saturation of the meet
  obtain ⟨bG, wG⟩ : ∃ b, ClassAverageWidth G b :=
    ⟨_, classAverageWidth_of_mul (Nat.mul_pos S.endN.t_pos (Nat.two_pow_pos _)) S.supp_sat.2⟩
  have satG : IsSaturated L.core core_isHadamard G bG := by
    refine ⟨wG, fun i => ?_⟩
    rw [show hadamardColumnDual L.core core_isHadamard G = F from S.dual_supp, S.supp_sat.1 i,
      mul_comm, ← wG ⟨0, L.order_pos⟩]
    exact S.supp_sat.2 _
  obtain ⟨-, ⟨cY, satY⟩, -⟩ :=
    dual_inf_of_saturated L.core core_isHadamard S.supp_sat satG lat3 lat4
  have wY : ClassAverageWidth Y cY := satY.1
  have hcY : 0 < cY := by rw [← wY ⟨0, L.order_pos⟩]; exact card_class_pos Y _
  have wDY := classAverageWidth_of_mul hcY satY.2
  set eY := (matrixAverageClass (D Y) ⟨0, L.order_pos⟩).card
  have hce : cY * eY = Fintype.card (Fin L.order) := by rw [mul_comm]; exact satY.2 _
  have incl : Y ≤ D Y := by
    have h1 : Y ≤ D G := by rw [hDG]; exact inf_le_left
    exact h1.trans (hadamardColumnDual_antitone L.core core_isHadamard inf_le_right)
  -- the class averages
  have hn : (Fintype.card (Fin L.order) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have avY : ExactAdjoinable L (matrixClassAverage Y) := by
    have h := (eF.had eG).smul ((cY : Qbar)⁻¹) ((cY : ℝ)⁻¹) (by simp)
    convert h using 2
    apply iff_of_eq
    congr 1
    funext a b
    rw [matrixClassAverage_apply_of_width wY]
    simp only [setoidIndicator]
    by_cases h1 : F.r a b <;> by_cases h2 : G.r a b
    · rw [ite_eq_left (show Y.r a b from ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2]; ring
    · rw [ite_eq_right (show ¬ Y.r a b from fun h => h2 h.2), ite_eq_right h2]; ring
    · rw [ite_eq_right (show ¬ Y.r a b from fun h => h1 h.1), ite_eq_right h1]; ring
    · rw [ite_eq_right (show ¬ Y.r a b from fun h => h1 h.1), ite_eq_right h1]; ring
  have avDY : ExactAdjoinable L (matrixClassAverage (D Y)) := by
    have hdiam := (dual_eq_of_available_uniform_widths L.core core_isHadamard Y (D Y) cY eY hcY
      wY wDY le_rfl hce).2
    have hsymY : ∀ a b, matrixClassAverage Y a b = matrixClassAverage Y b a := fun a b => by
      rw [matrixClassAverage_apply_of_width wY, matrixClassAverage_apply_of_width wY]
      by_cases h : Y.r a b
      · rw [ite_eq_left h, ite_eq_left (Y.symm' h)]
      · rw [ite_eq_right h, ite_eq_right fun h' => h (Y.symm' h')]
    have h := avY.diam hsymY
    rw [realDiam_eq_realOppositeDiamond] at h
    have h' := h.smul (((Fintype.card (Fin L.order) * eY : ℕ) : Qbar)⁻¹)
      (((Fintype.card (Fin L.order) * eY : ℕ) : ℝ)⁻¹) (by simp)
    have heY : (eY : ℝ) ≠ 0 := by
      have : 0 < eY := by rw [← wDY ⟨0, L.order_pos⟩]; exact card_class_pos _ _
      exact_mod_cast this.ne'
    convert h' using 2
    apply iff_of_eq
    congr 1
    funext a b
    rw [matrixClassAverage_apply_of_width wDY, hdiam]
    split_ifs
    · push_cast; field_simp
    · ring
  -- the crossed tests and the odd unary
  have cr := fun (T' : Matrix (Fin L.order) (Fin L.order) ℝ) => crossed Y cY eY T' avY avDY
    wY wDY hce incl
  have odd := @oddUnary_exactAdjoinable q P L (fun {A} hA nnA posA => rowUnary_exactAdjoinable nh hA nnA posA)
  have psdT : T.PosSemidef := by
    have hInd : setoidIndicator L G = (bG : ℝ) • matrixClassAverage G := by
      funext a b
      rw [Matrix.smul_apply, matrixClassAverage_apply_of_width wG, setoidIndicator]
      have : (bG : ℝ) ≠ 0 := by
        have : 0 < bG := by rw [← wG ⟨0, L.order_pos⟩]; exact card_class_pos _ _
        exact_mod_cast this.ne'
      split_ifs
      · rw [smul_eq_mul, mul_inv_cancel₀ this]
      · rw [smul_zero]
    have hTeq : T = (c⁻¹ • X) ⊙ ((bG : ℝ) • matrixClassAverage G) := by
      rw [← hInd]
      ext a b
      rfl
    rw [hTeq]
    exact (psd.smul (inv_nonneg.mpr hc.le)).hadamard
      ((classAverage_posSemidef_of_width G bG wG).smul (Nat.cast_nonneg _))
  -- the square
  have symmTT : (T * T).IsSymm := isSymm_mul_self symmT
  have psdTT : (T * T).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self T
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, symmT.eq] at h
  have nnTT : ∀ a b, 0 ≤ (T * T) a b := fun a b => by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (nnT a k) (nnT k b)
  have offTT := off_mul offT offT
  have diagTT : ∀ a, 0 < (T * T) a a := fun a => by
    have h := Finset.single_le_sum (f := fun k => T a k * T k a)
      (fun k _ => mul_nonneg (nnT a k) (nnT k a)) (Finset.mem_univ a)
    simp only [diagT, mul_one] at h
    rw [Matrix.mul_apply]
    exact lt_of_lt_of_le one_pos h
  have posT := nestedUnary_pos_of_nonneg core_isHadamard hHsym incl symmT offT nnT
    (fun a => by rw [diagT]; exact one_pos)
  have posTT := nestedUnary_pos_of_nonneg core_isHadamard hHsym incl symmTT offTT nnTT diagTT
  obtain ⟨hα, hγ⟩ := cr T eT symmT psdT nnT offT
  obtain ⟨hα₂, hγ₂⟩ := cr (T * T) (eT.mul eT) symmTT psdTT nnTT offTT
  have proj := nestedBlocks_projection core_isHadamard hHsym incl wY symmT psdT offT hα
    (odd eT symmT psdT nnT posT) hγ (odd (eT.mul eT) symmTT psdTT nnTT posTT) hγ₂
  intro y₀
  obtain ⟨s, -, hs⟩ := proj y₀
  refine ⟨c * s, fun y y' hy hy' => ?_⟩
  have hMM : ((X ⊙ indicator G) * (X ⊙ indicator G)) y y' = c ^ 2 * (T * T) y y' := by
    simp only [Matrix.mul_apply, hM]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hMM, hs y y' hy hy', hM]
  ring

end SymPlGH.Hardness.Ordinary.Chart
