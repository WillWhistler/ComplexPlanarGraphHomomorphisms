module

public import SymPlGH.Hardness.Ordinary.Chart.Lattice
public import SymPlGH.Hardness.Ordinary.ClassLattice
public import SymPlGH.Hardness.Ordinary.ClassDiamond
public import SymPlGH.Hardness.Ordinary.Chart.CommonActive

/-!
# The lattice widths at the selected pump

Section 34 with
Lemmas 31.2 and 31.3: at a saturation datum of the
selected pump `N`, with `E` the twin relation of `N`, `F` its support
relation and `D` the Hadamard column dual, the pairs `(E, D F)`,
`(D E, D D F)`, `(F, D F)` and `(D F, D D F)` have uniform meets and joins
with `|X ∨ Y| · |X ∧ Y| = |X| · |Y|` (`chart_lattice_widths`).

Proof. The four relations `E`, `F`, `D E`, `D F` have real adjoinable
indicators: `N` is a nonnegative class actual binary, hence real
adjoinable; its opposite diamond `Δ` is real adjoinable; `E` is the set
where `N / c = 1` (`c` the diagonal), `F` the support of `N`, `D F` the
twin relation of `Δ`, that is where `Δ / c' = 1`, and `D E` the support of
`Δ` (the fields of `SelectedSaturation`); `D D F = F`. The widths come
from saturation, and `latticeWidths_of_adjoinable` gives the four
identities.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.Core SymPlGH.TwoSorted
open scoped BigOperators Matrix
open scoped Classical

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- For parameters in `(0, 1)`, every Ising entry lies in `(0, 1]`. -/
theorem isingEntry_pos_le_one {e : ℕ} {ρ : Fin e → ℝ} (h0 : ∀ k, 0 < ρ k) (h1 : ∀ k, ρ k < 1)
    (x y : Cube e) : 0 < isingEntry ρ x y ∧ isingEntry ρ x y ≤ 1 := by
  unfold isingEntry
  refine ⟨Finset.prod_pos fun k _ => ?_, Finset.prod_le_one₀ (fun k _ => ?_) fun k _ => ?_⟩
  · split_ifs
    · exact one_pos
    · exact h0 k
  · split_ifs
    · exact zero_le_one
    · exact (h0 k).le
  · split_ifs
    · exact le_rfl
    · exact (h1 k).le

namespace RealAdjoinable

/-- A positive multiple of a real adjoinable binary is real adjoinable. -/
theorem pos_mul {M : Matrix (Fin L.order) (Fin L.order) ℝ} (hM : RealAdjoinable L M) {t : ℝ}
    (ht : 0 < t) : RealAdjoinable L (fun a b => t * M a b) := by
  obtain ⟨R, s, hs, hR, read⟩ := hM
  refine ⟨R, s / t, div_pos hs ht, hR, fun a b => ?_⟩
  rw [read]
  congr 1
  field_simp

end RealAdjoinable

/-- The indicator of a relation given by the support of an adjoinable matrix. -/
theorem realAdjoinable_indicator_of_supp {M : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hM : RealAdjoinable L M) (S : Setoid (Fin L.order)) (hS : ∀ a b, M a b ≠ 0 ↔ S.r a b) :
    RealAdjoinable L (setoidIndicator L S) := by
  have h := hM.supp
  have heq : (fun a b => if M a b ≠ 0 then (1 : ℝ) else 0) = setoidIndicator L S := by
    funext a b
    simp only [setoidIndicator, hS a b]
  rwa [heq] at h

/-- The indicator of the twin relation of a matrix with a nonnegative endpoint. -/
theorem realAdjoinable_indicator_of_twin {M : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hM : RealAdjoinable L M) (E : NonnegEndpoint M) (S : Setoid (Fin L.order))
    (hS : ∀ a b, M a = M b ↔ S.r a b) : RealAdjoinable L (setoidIndicator L S) := by
  have hM' := RealAdjoinable.pos_mul hM (inv_pos.mpr E.c_pos)
  have hval (a b : Fin L.order) : E.supp.r a b → E.c⁻¹ * M a b = isingEntry (E.ρ a) (E.φ a) (E.φ b) := by
    intro hab
    rw [E.form a b hab, ← mul_assoc, inv_mul_cancel₀ E.c_pos.ne', one_mul]
  have hzero (a b : Fin L.order) : ¬ E.supp.r a b → M a b = 0 := by
    intro hab
    by_contra h
    exact hab ((E.supp_iff a b).mp h)
  have h0 (a b : Fin L.order) : 0 ≤ E.c⁻¹ * M a b := by
    by_cases hab : E.supp.r a b
    · rw [hval a b hab]
      exact (isingEntry_pos_le_one (E.ρ_pos a) (E.ρ_lt_one a) _ _).1.le
    · rw [hzero a b hab, mul_zero]
  have h1 (a b : Fin L.order) : E.c⁻¹ * M a b ≤ 1 := by
    by_cases hab : E.supp.r a b
    · rw [hval a b hab]
      exact (isingEntry_pos_le_one (E.ρ_pos a) (E.ρ_lt_one a) _ _).2
    · rw [hzero a b hab, mul_zero]
      exact zero_le_one
  have h := hM'.twin h0 h1
  have heq : (fun a b => if E.c⁻¹ * M a b = 1 then (1 : ℝ) else 0) = setoidIndicator L S := by
    funext a b
    have hiff : E.c⁻¹ * M a b = 1 ↔ S.r a b := by
      rw [← hS, E.twin_iff]
      by_cases hab : E.supp.r a b
      · rw [hval a b hab, isingEntry_eq_one_iff (E.ρ_pos a) (E.ρ_lt_one a)]
        exact ⟨fun h => ⟨hab, h⟩, fun h => h.2⟩
      · rw [hzero a b hab, mul_zero]
        exact ⟨fun h => absurd h zero_ne_one, fun h => absurd h.1 hab⟩
    simp only [setoidIndicator, hiff]
  rwa [heq] at h

/-- Uniform width from a constant product with a positive width. -/
theorem classAverageWidth_of_mul {Y : Setoid (Fin L.order)} {a N : ℕ} (ha : 0 < a)
    (h : ∀ i, (matrixAverageClass Y i).card * a = N) :
    ClassAverageWidth Y (matrixAverageClass Y ⟨0, L.order_pos⟩).card := fun i =>
  Nat.eq_of_mul_eq_mul_right ha ((h i).trans (h _).symm)

/-- **The lattice widths of the chart** at a saturation datum of the selected pump. -/
theorem chart_lattice_widths (nh : ¬ IsTuringHard P) {X : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hN : IsExtremalPump P L X) (S : SelectedSaturation L.core core_isHadamard X) :
    LatticeWidths (twinSetoid X) (hadamardColumnDual L.core core_isHadamard S.endN.supp) ∧
    LatticeWidths (hadamardColumnDual L.core core_isHadamard (twinSetoid X))
      (hadamardColumnDual L.core core_isHadamard
        (hadamardColumnDual L.core core_isHadamard S.endN.supp)) ∧
    LatticeWidths S.endN.supp (hadamardColumnDual L.core core_isHadamard S.endN.supp) ∧
    LatticeWidths (hadamardColumnDual L.core core_isHadamard S.endN.supp)
      (hadamardColumnDual L.core core_isHadamard
        (hadamardColumnDual L.core core_isHadamard S.endN.supp)) := by
  obtain ⟨hpump, -, -⟩ := hN
  have nn : ∀ a b, 0 ≤ X a b := hpump.1.1
  have psd : X.PosSemidef := hpump.1.2.1
  have hsym : ∀ a b, X a b = X b a := fun a b => by
    have := congrFun (congrFun psd.isHermitian a) b
    simpa [Matrix.conjTranspose_apply] using this.symm
  have hX : RealAdjoinable L X := realAdjoinable_of_classActual hpump.2 nn
  have hΔ : RealAdjoinable L (realOppositeDiamond L.core X) := by
    rw [← realDiam_eq_realOppositeDiamond]
    exact hX.diam hsym
  rw [S.dual_supp]
  set D := hadamardColumnDual L.core core_isHadamard
  -- the indicators
  have iE := realAdjoinable_indicator_of_twin hX S.endN (twinSetoid X) fun a b => Iff.rfl
  have iF := realAdjoinable_indicator_of_supp hX S.endN.supp S.endN.supp_iff
  have iDF := realAdjoinable_indicator_of_twin hΔ S.endD (D S.endN.supp) S.diam_twin
  have iDE := realAdjoinable_indicator_of_supp hΔ (D (twinSetoid X)) S.diam_supp
  -- the widths
  have wE := S.twin_sat.1
  have wF := S.supp_sat.1
  have wDE := classAverageWidth_of_mul S.endN.t_pos S.twin_sat.2
  have wDF := classAverageWidth_of_mul (Nat.mul_pos S.endN.t_pos (Nat.two_pow_pos _)) S.supp_sat.2
  have lat : ∀ (Y Z : Setoid (Fin L.order)) (a b : ℕ), ClassAverageWidth Y a →
      ClassAverageWidth Z b → RealAdjoinable L (setoidIndicator L Y) →
      RealAdjoinable L (setoidIndicator L Z) → LatticeWidths Y Z := by
    intro Y Z a b wa wb hY hZ
    obtain ⟨c, d, wc, wd, hcd⟩ := latticeWidths_of_adjoinable_core nh Y Z wa wb hY hZ
    exact ⟨a, b, c, d, wa, wb, wc, wd, hcd⟩
  exact ⟨lat _ _ _ _ wE wDF iE iDF, lat _ _ _ _ wDE wF iDE iF, lat _ _ _ _ wF wDF iF iDF,
    lat _ _ _ _ wDF wF iDF iF⟩

end SymPlGH.Hardness.Ordinary.Chart
