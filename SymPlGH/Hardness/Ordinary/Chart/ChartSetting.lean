module

public import SymPlGH.Hardness.Ordinary.Chart.ChartLabel
public import SymPlGH.Hardness.Ordinary.Chart.GridHadamard
public import SymPlGH.Hardness.Ordinary.Chart.DiamondGrid
public import SymPlGH.Hardness.Ordinary.Chart.IsoDiamond

/-!
# The setting of the saturated chart in its label

Theorem 34.5 and Lemma 35.4.
`ChartSetting n` collects what Lemmas 34.3, 34.4 and 32.8 and the grid give at the selected
pump: the symmetric Hadamard core, the twins `E`, the support `F`, the
relations `G = D(F)` and `O = D(E)` with their widths, the label of the grid
with a base `F`-class on which its cube coordinate is the chart `φ` of the
twin classes, the saturated duals, and the two diamonds of class averages
(`Δ(P_E) = q 1_O`, `Δ(P_F) = q 1_G`).

The core read in the label satisfies `GridHadamard` (`grid`), the isotropic
family `R(z)` is supported on the `F`-classes in the grid
(`isoKernel_label`), and the real diamond of an `F`-supported matrix is the
grid diamond of `diamond_grid` (`realDiamond_label`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Core SymPlGH.TwoSorted
open scoped BigOperators Matrix
open Classical

/-- **The saturated chart in its label.** -/
structure ChartSetting (n : ℕ) where
  H : Matrix (Fin n) (Fin n) ℂ
  hd : H.IsHadamard
  hs : ∀ a b, H a b = H b a
  h : ℕ
  s : ℕ
  e : ℕ
  h_pos : 0 < h
  s_pos : 0 < s
  hn : n = h * h * s * 2 ^ e
  E : Setoid (Fin n)
  F : Setoid (Fin n)
  G : Setoid (Fin n)
  O : Setoid (Fin n)
  label : Fin n ≃ Fin h × Fin s × Cube e × Fin h
  base : Fin h → Fin s
  relO : ∀ c d, O c d ↔ (label c).1 = (label d).1
  relF : ∀ c d, F c d ↔ (label c).1 = (label d).1 ∧ (label c).2.1 = (label d).2.1
  relG : ∀ c d, G c d ↔ (label c).1 = (label d).1 ∧ (label c).2.2.1 = (label d).2.2.1
  relE : ∀ c d, E c d ↔ (label c).1 = (label d).1 ∧ (label c).2.1 = (label d).2.1 ∧
    (label c).2.2.1 = (label d).2.2.1
  φ : Fin n → Cube e
  twin : ∀ u v, F u v → (E u v ↔ φ u = φ v)
  onto : ∀ u x, ∃ w, F u w ∧ φ w = x
  base_chart : ∀ w, (label w).2.1 = base (label w).1 → (label w).2.2.1 = φ w
  wE : ClassAverageWidth E h
  wF : ClassAverageWidth F (h * 2 ^ e)
  wG : ClassAverageWidth G (h * s)
  dualE : E ≤ hadamardColumnDual H hd O
  dualG : G ≤ hadamardColumnDual H hd F
  dualF : F ≤ hadamardColumnDual H hd G
  diamE : ∀ i j, realOppositeDiamond H (matrixClassAverage E) i j = if O i j then (n : ℝ) else 0
  diamF : ∀ i j, realOppositeDiamond H (matrixClassAverage F) i j = if G i j then (n : ℝ) else 0

namespace ChartSetting

variable {n : ℕ} (C : ChartSetting n)

/-- The core read in the label. -/
def Hg : (Fin C.h × Fin C.s × Cube C.e × Fin C.h) → (Fin C.h × Fin C.s × Cube C.e × Fin C.h) → ℂ :=
  fun u v => C.H (C.label.symm u) (C.label.symm v)

/-- The grid matrix of the chart setting is a grid Hadamard matrix. -/
theorem grid : FactorAlgebra.GridHadamard C.Hg :=
  gridHadamard_of_duals C.H C.hd C.hs C.label C.E C.F C.G C.O C.relE C.relF C.relG C.relO
    C.dualE C.dualG C.dualF

/-- The cube chart of the support classes. -/
def cube : CubeChart (Fin n) C.e where
  F := C.F
  φ := C.φ
  h := C.h
  h_pos := C.h_pos
  fibre := fun u x => by
    obtain ⟨w₀, hw₀, hx⟩ := C.onto u x
    rw [← C.wE w₀]
    unfold matrixAverageClass
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hw, hφ⟩
      exact (C.twin w₀ w (C.F.trans (C.F.symm hw₀) hw)).mpr (hx.trans hφ.symm)
    · intro hE
      have hF : C.F w₀ w := by
        have := (C.relE w₀ w).mp hE
        exact (C.relF w₀ w).mpr ⟨this.1, this.2.1⟩
      exact ⟨C.F.trans hw₀ hF, ((C.twin w₀ w hF).mp hE).symm.trans hx⟩

/-- The cube coordinate of the cube data is that of the setting. -/
theorem cube_φ : C.cube.φ = C.φ := rfl
/-- The number of outer classes of the cube data is that of the setting. -/
theorem cube_h : C.cube.h = C.h := rfl

/-- The product of `z` over the coordinates where `a` and `b` differ is `z ^ |a + b|`. -/
theorem prod_ite_pow {e : ℕ} (a b : Cube e) (z : ℝ) :
    ∏ l, (if a l = b l then (1 : ℝ) else z) = z ^ hamming (a + b) := by
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, card_ne_eq_hamming]

/-- The hidden label `0`. -/
def a₀ : Fin C.h := ⟨0, C.h_pos⟩

/-- The chart of the support component `(i, p)` in the cube coordinate of
the label. -/
def psi (i : Fin C.h) (p : Fin C.s) (x : Cube C.e) : Cube C.e := C.φ (C.label.symm (i, p, x, C.a₀))

/-- The cube coordinate of a labelled colour is its position under `psi`. -/
theorem φ_label (i p x a) : C.φ (C.label.symm (i, p, x, a)) = C.psi i p x := by
  have hE : C.E (C.label.symm (i, p, x, C.a₀)) (C.label.symm (i, p, x, a)) :=
    (C.relE _ _).mpr (by simp)
  have hF : C.F (C.label.symm (i, p, x, C.a₀)) (C.label.symm (i, p, x, a)) :=
    (C.relF _ _).mpr (by simp)
  exact ((C.twin _ _ hF).mp hE).symm

/-- At the base component, `psi` is the identity. -/
theorem psi_base (i x) : C.psi i (C.base i) x = x := by
  have := C.base_chart (C.label.symm (i, C.base i, x, C.a₀)) (by simp)
  simp only [Equiv.apply_symm_apply] at this
  exact this.symm

/-- Each map `psi i p` is injective. -/
theorem psi_injective (i p) : Function.Injective (C.psi i p) := by
  intro x y hxy
  have hF : C.F (C.label.symm (i, p, x, C.a₀)) (C.label.symm (i, p, y, C.a₀)) :=
    (C.relF _ _).mpr (by simp)
  have hE := (C.twin _ _ hF).mpr hxy
  have := ((C.relE _ _).mp hE).2.2
  simpa using this

/-- The isotropic family `R(z)` of the support components. -/
def R (z : ℝ) : Matrix (Fin n) (Fin n) ℝ := C.cube.isoKernel z

/-- `R(z)` read in the label is supported on the `F`-classes. -/
theorem r_label (z : ℝ) (c d : Fin C.h × Fin C.s × Cube C.e × Fin C.h) :
    ((C.R z (C.label.symm c) (C.label.symm d) : ℝ) : ℂ) =
      FactorAlgebra.onF (fun k r y y' => ((C.h : ℂ))⁻¹ *
        (z : ℂ) ^ hamming (C.psi k r y + C.psi k r y')) c d := by
  obtain ⟨k, r, y, b⟩ := c
  obtain ⟨k', r', y', b'⟩ := d
  simp only [R, CubeChart.isoKernel, FactorAlgebra.onF, cube_φ, cube_h]
  by_cases hF : C.F (C.label.symm (k, r, y, b)) (C.label.symm (k', r', y', b'))
  · have hkr := (C.relF _ _).mp hF
    simp only [Equiv.apply_symm_apply] at hkr
    obtain ⟨rfl, rfl⟩ := hkr
    have hF' : C.cube.F (C.label.symm (k, r, y, b)) (C.label.symm (k, r, y', b')) := hF
    simp only [hF', ↓reduceIte, and_self, C.φ_label, prod_ite_pow]
    push_cast
    rfl
  · have : ¬ (k = k' ∧ r = r') := fun h => hF ((C.relF _ _).mpr (by simpa using h))
    have hF' : ¬ C.cube.F (C.label.symm (k, r, y, b)) (C.label.symm (k', r', y', b')) := hF
    simp only [hF', this, ↓reduceIte, Complex.ofReal_zero]

/-- The real diamond read in the label. -/
theorem realDiamond_label (S : Matrix (Fin n) (Fin n) ℝ)
    (u v : Fin C.h × Fin C.s × Cube C.e × Fin C.h) :
    realOppositeDiamond C.H S (C.label.symm u) (C.label.symm v) =
      (∑ c, ∑ d, ((S (C.label.symm c) (C.label.symm d) : ℝ) : ℂ) *
        (C.Hg c u * star (C.Hg d u) * star (C.Hg c v * star (C.Hg d v)))).re := by
  unfold realOppositeDiamond
  rw [oppositeDiamond_apply]
  congr 1
  rw [← Equiv.sum_comp C.label.symm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Equiv.sum_comp C.label.symm]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [Hg]
  ring

/-- The diamond is symmetric. -/
theorem realOppositeDiamond_symm' (S : Matrix (Fin n) (Fin n) ℝ) (j l : Fin n) :
    realOppositeDiamond C.H S l j = realOppositeDiamond C.H S j l := by
  unfold realOppositeDiamond
  rw [oppositeDiamond_apply, oppositeDiamond_apply]
  have : ∑ a, ∑ b, ((S a b : ℝ) : ℂ) * (C.H a l * star (C.H b l)) * star (C.H a j * star (C.H b j)) =
      star (∑ a, ∑ b, ((S a b : ℝ) : ℂ) * (C.H a j * star (C.H b j)) *
        star (C.H a l * star (C.H b l))) := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [star_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
    ring
  rw [this, Complex.star_def, Complex.conj_re]

end ChartSetting

end SymPlGH.Hardness.Ordinary.Chart
