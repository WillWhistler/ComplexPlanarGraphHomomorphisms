module

public import SymPlGH.Hardness.Ordinary.Chart.ChartAssembly
public import SymPlGH.Hardness.Ordinary.Chart.Secondary
public import SymPlGH.Hardness.Ordinary.Chart.Meet
public import SymPlGH.Hardness.Ordinary.Chart.ClassSingular

/-!
# The factor form at the selected pump

Section 34. `exists_factorForm`: at a
nonhard lift with normalized diagonal and order at least two, the selected
pump has a factor form (`FactorForm`), from

* the planar nonnegative theorem for actual class binaries
  (`ActualNonnegativeClassTheorem`, giving the endpoints and Lemma 34.3);
* `ChartInputs`: at every saturation datum of the pump, the lattice widths
  of the pairs `(E, D(F))`, `(D(E), D(D(F)))`, `(F, D(F))`, `(D(F), D(D(F)))`
  (Lemma 31.3), the scalar-projection property of the blocks of
  `N ∘ 1_{D(F)}` on the classes of `F ⊓ D(F)` (Section 32, the nested
  test), and the Kronecker form of Lemma 35.4 on the support components for an
  infinite set of parameters in `(0, 1)` (Lemma 31.7 on the restricted
  component palette).

The proof: Lemma 34.4 (`secondaryMaximum`), Lemma 32.8 (`meet_eq_twin_of_endpoints`,
`sup_eq_dual_of_meet`), the sizes and `h ≥ 2` (`classActualPump_rank_lt`), the
label (`exists_chartLabel`), and `factorForm_of_setting`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.Core SymPlGH.TwoSorted SymPlGH.FiniteType
open scoped BigOperators Matrix
open Classical

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- The isotropic family of the support components of an endpoint. -/
def endIso {n : Type} [Fintype n] [DecidableEq n] {X : Matrix n n ℝ} (E : NonnegEndpoint X)
    (z : ℝ) : Matrix n n ℝ := fun u v =>
  if E.supp u v then (E.t : ℝ)⁻¹ * ∏ l, (if E.φ u l = E.φ v l then 1 else z) else 0

/-- **The Kronecker form of Lemma 35.4** on the support components of the pump. -/
def EndpointKronecker {n : Type} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) {X : Matrix n n ℝ}
    (E : NonnegEndpoint X) (Sz : Set ℝ) : Prop :=
  ∀ z ∈ Sz, ∀ u₀ : n, ∃ (c : ℝ) (t : Fin E.e → ℝ), ∀ u v, E.supp u₀ u → E.supp u₀ v →
    realOppositeDiamond H (endIso E z) u v = c * isingEntry t (E.φ u) (E.φ v)

/-- **The inputs of the chart** at the selected pump. -/
def ChartInputs (P : Presentation q) (L : OrdLift P) (X : Matrix (Fin L.order) (Fin L.order) ℝ) :
    Prop :=
  ∀ S : SelectedSaturation L.core core_isHadamard X,
    LatticeWidths (twinSetoid X) (hadamardColumnDual L.core core_isHadamard S.endN.supp) ∧
    LatticeWidths (hadamardColumnDual L.core core_isHadamard (twinSetoid X))
      (hadamardColumnDual L.core core_isHadamard
        (hadamardColumnDual L.core core_isHadamard S.endN.supp)) ∧
    LatticeWidths S.endN.supp (hadamardColumnDual L.core core_isHadamard S.endN.supp) ∧
    LatticeWidths (hadamardColumnDual L.core core_isHadamard S.endN.supp)
      (hadamardColumnDual L.core core_isHadamard
        (hadamardColumnDual L.core core_isHadamard S.endN.supp)) ∧
    (∀ y₀, ∃ s : ℝ, ∀ y y',
      (S.endN.supp ⊓ hadamardColumnDual L.core core_isHadamard S.endN.supp).r y₀ y →
      (S.endN.supp ⊓ hadamardColumnDual L.core core_isHadamard S.endN.supp).r y₀ y' →
        ((X ⊙ indicator (hadamardColumnDual L.core core_isHadamard S.endN.supp)) *
          (X ⊙ indicator (hadamardColumnDual L.core core_isHadamard S.endN.supp))) y y' =
          s * (X ⊙ indicator (hadamardColumnDual L.core core_isHadamard S.endN.supp)) y y') ∧
    ∃ Sz : Set ℝ, Sz.Infinite ∧ (∀ z ∈ Sz, 0 < z ∧ z < 1) ∧ EndpointKronecker L.core S.endN Sz

/-- The Ising entry between `x` and `x + e_l` is `ρ_l`. -/
theorem isingEntry_add_unit {e : ℕ} (ρ : Fin e → ℝ) (x : Cube e) (l : Fin e) :
    isingEntry ρ x (x + unitVec l) = ρ l := by
  unfold isingEntry unitVec
  rw [Finset.prod_eq_single l]
  · simp
  · intro d _ hd; simp [hd]
  · simp

/-- Every core entry of the lift is algebraic. -/
theorem core_algebraic (a b : Fin L.order) : IsAlgebraic ℚ (L.core a b) := by
  have h := L.toPeriodicLift.core_pow_period a b
  refine ⟨Polynomial.X ^ L.period - 1, ?_, ?_⟩
  · exact Polynomial.X_pow_sub_C_ne_zero L.period_pos 1
  · simp [h]

attribute [local instance] field_charZero

/-- The ratios of entries of a class actual binary are algebraic. -/
theorem ratio_algebraic {X : Matrix (Fin L.order) (Fin L.order) ℝ} (hX : ClassActual P L X)
    (a b c d : Fin L.order) (hcd : X c d ≠ 0) : IsAlgebraic ℚ (X a b / X c d) := by
  obtain ⟨T, -, c', hc', hTX⟩ := hX
  have := SymPlGH.FiniteType.ExactFieldPresentation.numberField P.field
  have hread : ∀ i j, (X i j : ℂ) = P.field.complexEmbedding (res P L T i j) / c' := by
    intro i j
    have := congrFun (congrFun hTX i) j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofRealHom_eq_coe] at this
    rw [this]; field_simp
  have hres : res P L T c d ≠ 0 := by
    intro h0
    apply hcd
    have := hread c d
    rw [h0, map_zero, zero_div] at this
    exact_mod_cast this
  have hcplx : ((X a b / X c d : ℝ) : ℂ) =
      P.field.complexEmbedding (res P L T a b / res P L T c d) := by
    push_cast
    rw [hread, hread, map_div₀]
    have : P.field.complexEmbedding (res P L T c d) ≠ 0 := (map_ne_zero _).mpr hres
    field_simp
  have halg : IsAlgebraic ℚ (P.field.complexEmbedding (res P L T a b / res P L T c d)) :=
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) _).algHom (P.field.complexEmbedding.toRatAlgHom)
  rw [← hcplx] at halg
  exact (isAlgebraic_algHom_iff (Complex.ofRealAm.restrictScalars ℚ)
    Complex.ofReal_injective).mp halg

/-- **(for Theorem 35.1): the factor form of the selected pump.** -/
theorem exists_factorForm (I1 : ActualNonnegativeClassTheorem) (hdiag : ∀ a, L.core a a = 1)
    (nh : ¬ IsTuringHard P) {X : Matrix (Fin L.order) (Fin L.order) ℝ} (hN : IsExtremalPump P L X)
    (hin : ChartInputs P L X) : Nonempty (FactorForm P L X) := by
  obtain ⟨S⟩ := selectedSaturation I1 hdiag nh hN
  obtain ⟨latE, latD, latF, latFD, nested, Sz, hSz, hSz1, hK⟩ := hin S
  have hne : Nonempty (Fin L.order) := ⟨⟨0, L.order_pos⟩⟩
  obtain ⟨hle1, hle2⟩ := secondaryMaximum I1 hdiag nh hN S latE latD
  have hmeet := meet_eq_twin_of_endpoints L.core core_isHadamard S hle1 nested
  have hjoin := sup_eq_dual_of_meet L.core core_isHadamard core_symm_apply S hmeet latF latFD
  set E := twinSetoid X
  set F := S.endN.supp
  set DF := hadamardColumnDual L.core core_isHadamard F
  set DE := hadamardColumnDual L.core core_isHadamard E
  set t := S.endN.t
  set e := S.endN.e
  have ht : 0 < t := S.endN.t_pos
  have wE : ClassAverageWidth E t := S.twin_sat.1
  have wF : ClassAverageWidth F (t * 2 ^ e) := S.supp_sat.1
  have hsizes : (t * 2 ^ e) * S.endD.t = Fintype.card (Fin L.order) := by
    rw [mul_comm]; exact S.sizes
  have hpow : 0 < t * 2 ^ e := by positivity
  have wDF : ClassAverageWidth DF S.endD.t := fun i =>
    Nat.eq_of_mul_eq_mul_right hpow ((S.supp_sat.2 i).trans (by rw [← hsizes]; ring))
  let i₀ : Fin L.order := ⟨0, L.order_pos⟩
  set s := (repsIn E DF i₀).card
  have hsD : s * t = S.endD.t := card_repsIn_mul hle1 wE wDF i₀
  have wG : ClassAverageWidth DF (t * s) := fun i => by rw [wDF i, ← hsD, mul_comm]
  have hn : L.order = t * t * s * 2 ^ e := by
    have := hsizes; rw [Fintype.card_fin] at this; rw [← this, ← hsD]; ring
  have wO : ClassAverageWidth DE (t * s * 2 ^ e) := fun i => by
    have h1 := S.twin_sat.2 i
    rw [Fintype.card_fin] at h1
    apply Nat.eq_of_mul_eq_mul_right ht
    rw [h1, hn]; ring
  have hs0 : 0 < s := by
    have := S.endD.t_pos; rw [← hsD] at this; exact Nat.pos_of_mul_pos_right this
  have nnX := hN.1.1.1
  have psdX := hN.1.1.2.1
  have hh2 : 2 ≤ t := by
    by_contra hlt
    have ht1 : t = 1 := by omega
    have := S.endN.rank_mul
    change X.rank * t = Fintype.card (Fin L.order) at this
    rw [ht1, mul_one, Fintype.card_fin] at this
    exact absurd this (classActualPump_rank_lt hdiag nh hN.1).ne
  have he : 1 ≤ e := S.endN.one_le_e nnX psdX hN.1.1
  have twinφ : ∀ u v, F u v → (E u v ↔ S.endN.φ u = S.endN.φ v) := by
    intro u v huv
    change X u = X v ↔ _
    rw [S.endN.twin_iff]
    exact ⟨fun h => h.2, fun h => ⟨huv, h⟩⟩
  have hE' : E = F ⊓ DF := hmeet.symm
  have hDFO : DF ≤ DE := by rw [← hjoin]; exact le_sup_right
  obtain ⟨label, base, hrel, hbase⟩ := exists_chartLabel E F DF DE hE' hle2 hDFO wE wF wG wO hn ht
    hs0 S.endN.φ twinφ
  have diamF := (dual_eq_of_available_uniform_widths L.core core_isHadamard F DF (t * 2 ^ e)
    S.endD.t hpow wF wDF le_rfl hsizes).2
  let C : ChartSetting L.order :=
    { H := L.core, hd := core_isHadamard, hs := core_symm_apply
      h := t, s := s, e := e, h_pos := ht, s_pos := hs0, hn := hn
      E := E, F := F, G := DF, O := DE, label := label, base := base
      relO := fun c d => (hrel c d).1, relF := fun c d => (hrel c d).2.1
      relG := fun c d => (hrel c d).2.2.1, relE := fun c d => (hrel c d).2.2.2
      φ := S.endN.φ, twin := twinφ, onto := S.endN.φ_onto, base_chart := hbase
      wE := wE, wF := wF, wG := wG
      dualE := le_hadamardColumnDual_dual L.core core_isHadamard core_symm_apply E
      dualG := le_rfl
      dualF := le_hadamardColumnDual_dual L.core core_isHadamard core_symm_apply F
      diamE := fun i j => by
        have := S.diam_twinAverage i j
        rw [Fintype.card_fin] at this
        exact this
      diamF := fun i j => by rw [diamF]; simp }
  refine factorForm_of_setting C rfl he hh2 Sz hSz hSz1 (fun z hz u₀ => hK z hz u₀) S.endN.c
    S.endN.c_pos S.endN.ρ S.endN.ρ_pos S.endN.ρ_lt_one ?_ S.endN.ρ_const S.endN.form
    (fun u v => Iff.rfl) S.endN.supp_iff ?_ core_algebraic
  · intro u l
    obtain ⟨v, hv, hφv⟩ := S.endN.φ_onto u (S.endN.φ u + unitVec l)
    have hXuv : X u v = S.endN.c * S.endN.ρ u l := by
      rw [S.endN.form u v hv, hφv, isingEntry_add_unit]
    have hXuu : X u u = S.endN.c := S.endN.diag u
    have hc : S.endN.c ≠ 0 := S.endN.c_pos.ne'
    have hρ : S.endN.ρ u l = X u v / X u u := by
      rw [hXuv, hXuu]; field_simp
    rw [hρ]
    exact ratio_algebraic hN.1.classActual u v u u (by rw [hXuu]; exact hc)
  · intro w w'
    rw [realDiam_eq_realOppositeDiamond]
    exact S.diam_twin w w'

/-- **`FactorFormTheorem`** from the planar nonnegative theorem for actual
class binaries and the inputs of the chart at every selected pump. -/
theorem factorFormTheorem_of (I1 : ActualNonnegativeClassTheorem)
    (hin : ∀ {q : ℕ} (P : Presentation q) (L : OrdLift P), (∀ a, L.core a a = 1) →
      ¬ IsTuringHard P → ∀ X, IsExtremalPump P L X → ChartInputs P L X) :
    FactorFormTheorem := by
  intro q P L hdiag _ nh X hX
  exact exists_factorForm I1 hdiag nh hX (hin P L hdiag nh X hX)

end SymPlGH.Hardness.Ordinary.Chart
