module

public import SymPlGH.Hardness.Ordinary.Channel.Meet
public import SymPlGH.Hardness.Ordinary.Channel.SplitAlgebra

/-!
# The split of a level along a proper stabilised pair

See Lemma 33.6. Let `F` be uniform of width `f`, `D = D(F)`
uniform of width `e`, `D(D) = F`, `F ⊓ D = ⊥`, `F ⊔ D = ⊤` and `f e = q`.
In the coordinates `y ↦ ([y]_F, [y]_D)` (a bijection `ι ≃ ι/F × ι/D`),

  `H(y, y') = g(y) g(y') U([y]_F, [y']_F) V([y]_D, [y']_D)`

with `g(y) = ±1` and symmetric complex Hadamard matrices `U`, `V` of orders
`e` and `f` with unit diagonal (`SplitData`, `splitData_of_pair`). The row
ratio relations are the definitions of `D = D(F)` and `F = D(D)`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Channel

open Matrix SymPlGH.TwoSorted SymPlGH.Core
open scoped BigOperators Matrix Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The number of classes times the width is the order. -/
theorem card_quotient_mul {X : Setoid ι} {w : ℕ} (hw : ClassAverageWidth X w) :
    Fintype.card (Quotient X) * w = Fintype.card ι := by
  rw [← Finset.card_univ (α := ι), Finset.card_eq_sum_card_fiberwise (f := Quotient.mk X)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  have fibre : ∀ c : Quotient X, (Finset.univ.filter fun a => Quotient.mk X a = c).card = w := by
    intro c
    rw [← hw c.out]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_matrixAverageClass]
    constructor
    · intro h
      have : Quotient.mk X a = Quotient.mk X c.out := by rw [h, Quotient.out_eq]
      exact X.symm (Quotient.exact this)
    · intro h
      rw [← Quotient.out_eq c]
      exact Quotient.sound (X.symm h)
  rw [Finset.sum_congr rfl fun c _ => fibre c, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Unimodular numbers have their conjugate as inverse. -/
theorem star_eq_inv_of_unit {z : ℂ} (h : z * star z = 1) : star z = z⁻¹ :=
  (eq_inv_of_mul_eq_one_right h)

/-- **The split data** of a level Lemma 33.6. -/
structure SplitData (Lv : ChannelLevel ι) where
  α : Type
  β : Type
  [fα : Fintype α]
  [dα : DecidableEq α]
  [fβ : Fintype β]
  [dβ : DecidableEq β]
  φ : ι ≃ α × β
  g : ι → ℂ
  U : Matrix α α ℂ
  V : Matrix β β ℂ
  formula : ∀ y y', Lv.H y y' = g y * g y' * U (φ y).1 (φ y').1 * V (φ y).2 (φ y').2
  g_sq : ∀ y, g y * g y = 1
  U_diag : ∀ p, U p p = 1
  V_diag : ∀ x, V x x = 1
  cardα : Fintype.card α < Fintype.card ι
  cardβ : Fintype.card β < Fintype.card ι
  avFst : Lv.Av (indicator (Setoid.ker fun y => (φ y).1))
  avSnd : Lv.Av (indicator (Setoid.ker fun y => (φ y).2))

attribute [instance] SplitData.fα SplitData.dα SplitData.fβ SplitData.dβ

/-- **(Lemma 33.6)**: a proper saturated pair splits the level. -/
theorem splitData_of_pair_core (Lv : ChannelLevel ι) {F : Setoid ι} {f e : ℕ}
    (wF : ClassAverageWidth F f) (wD : ClassAverageWidth (hadamardColumnDual Lv.H Lv.hadamard F) e)
    (avF : Lv.Av (indicator F)) (avD : Lv.Av (indicator (hadamardColumnDual Lv.H Lv.hadamard F)))
    (size : f * e = Fintype.card ι)
    (dd : hadamardColumnDual Lv.H Lv.hadamard (hadamardColumnDual Lv.H Lv.hadamard F) = F)
    (meet : F ⊓ hadamardColumnDual Lv.H Lv.hadamard F = ⊥) (two_f : 2 ≤ f) (two_e : 2 ≤ e)
    (base : ι) : Nonempty (SplitData Lv) := by
  have hH := Lv.hadamard
  set D := hadamardColumnDual Lv.H hH F with hDdef
  have cα : Fintype.card (Quotient F) = e := by
    have h1 := card_quotient_mul wF
    rw [← size, mul_comm f e] at h1
    exact Nat.eq_of_mul_eq_mul_right (by omega) h1
  have cβ : Fintype.card (Quotient D) = f := by
    have h1 := card_quotient_mul wD
    rw [← size] at h1
    exact Nat.eq_of_mul_eq_mul_right (by omega) h1
  let m : ι → Quotient F × Quotient D := fun y => (Quotient.mk F y, Quotient.mk D y)
  have inj : Function.Injective m := by
    intro y y' h
    have h1 : F y y' := Quotient.exact (congrArg Prod.fst h)
    have h2 : D y y' := Quotient.exact (congrArg Prod.snd h)
    have h3 : (F ⊓ D) y y' := Setoid.inf_iff_and.mpr ⟨h1, h2⟩
    rw [meet, Setoid.bot_def] at h3
    exact h3
  have bij : Function.Bijective m := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨inj, ?_⟩
    rw [Fintype.card_prod, cα, cβ, mul_comm, size]
  let φ : ι ≃ Quotient F × Quotient D := Equiv.ofBijective m bij
  have φfst : ∀ y, (φ y).1 = Quotient.mk F y := fun y => rfl
  have φsnd : ∀ y, (φ y).2 = Quotient.mk D y := fun y => rfl
  let A : Quotient F × Quotient D → Quotient F × Quotient D → ℂ :=
    fun u v => Lv.H (φ.symm u) (φ.symm v)
  have unit : ∀ i j, Lv.H i j * star (Lv.H i j) = 1 := fun i j =>
    Unitary.mul_star_self_of_mem (hH.apply_mem i j)
  have ne : ∀ u v, A u v ≠ 0 := fun u v h => by
    have := unit (φ.symm u) (φ.symm v); simp only [A] at h; rw [h, zero_mul] at this
    exact zero_ne_one this
  have sym : ∀ u v, A u v = A v u := fun u v => Lv.symm _ _
  have one : ∀ u, A u u = 1 := fun u => Lv.diag _
  -- ratios from a dual relation
  have ratio : ∀ {Y Z : Setoid ι} {y y' a b : ι}, (hadamardColumnDual Lv.H hH Y).r y y' →
      Y a b → Lv.H a y' / Lv.H a y = Lv.H b y' / Lv.H b y := by
    intro Y Z y y' a b hyy hab
    have h := hyy a b hab
    simp only [diamondColumnPhase] at h
    rw [div_eq_mul_inv, div_eq_mul_inv, ← star_eq_inv_of_unit (unit a y),
      ← star_eq_inv_of_unit (unit b y)]
    exact h
  have coordF : ∀ u : Quotient F × Quotient D, Quotient.mk F (φ.symm u) = u.1 := fun u => by
    rw [← φfst, Equiv.apply_symm_apply]
  have coordD : ∀ u : Quotient F × Quotient D, Quotient.mk D (φ.symm u) = u.2 := fun u => by
    rw [← φsnd, Equiv.apply_symm_apply]
  have R1 : ∀ (x : Quotient D) (p p' : Quotient F) (a b : Quotient F × Quotient D), a.1 = b.1 →
      A a (p', x) / A a (p, x) = A b (p', x) / A b (p, x) := by
    intro x p p' a b hab
    have hyy : D (φ.symm (p, x)) (φ.symm (p', x)) := by
      apply Quotient.exact; rw [coordD, coordD]
    have hrows : F (φ.symm a) (φ.symm b) := by
      apply Quotient.exact; rw [coordF, coordF, hab]
    exact ratio (Z := F) hyy hrows
  have R2 : ∀ (p : Quotient F) (x x' : Quotient D) (a b : Quotient F × Quotient D), a.2 = b.2 →
      A a (p, x') / A a (p, x) = A b (p, x') / A b (p, x) := by
    intro p x x' a b hab
    have hyy : (hadamardColumnDual Lv.H hH D) (φ.symm (p, x)) (φ.symm (p, x')) := by
      rw [dd]; apply Quotient.exact; rw [coordF, coordF]
    have hrows : D (φ.symm a) (φ.symm b) := by
      apply Quotient.exact; rw [coordD, coordD, hab]
    exact ratio (Z := F) hyy hrows
  let p₀ := (φ base).1
  let x₀ := (φ base).2
  refine ⟨SplitData.mk (Quotient F) (Quotient D) φ (fun y => splitGauge A p₀ x₀ (φ y))
    (fun p p' => A (p, x₀) (p', x₀)) (fun x x' => A (p₀, x) (p₀, x')) (fun y y' => ?_)
    (fun y => splitGauge_sq A ne sym one R1 R2 p₀ x₀ (φ y)) (fun p => one _) (fun x => one _)
    (by rw [cα, ← size]; nlinarith) (by rw [cβ, ← size]; nlinarith) ?_ ?_⟩
  · have := split_formula A ne sym one R1 R2 p₀ x₀ (φ y).1 (φ y').1 (φ y).2 (φ y').2
    simpa [A] using this
  · have e1 : indicator (Setoid.ker fun y => (φ y).1) = indicator F := by
      ext a b
      simp only [indicator, Matrix.of_apply]
      have : (Setoid.ker fun y => (φ y).1) a b ↔ F a b := by
        change (φ a).1 = (φ b).1 ↔ _
        rw [φfst, φfst, Quotient.eq]
      rw [this]
    rw [e1]; exact avF
  · have e1 : indicator (Setoid.ker fun y => (φ y).2) = indicator D := by
      ext a b
      simp only [indicator, Matrix.of_apply]
      have : (Setoid.ker fun y => (φ y).2) a b ↔ D a b := by
        change (φ a).2 = (φ b).2 ↔ _
        rw [φsnd, φsnd, Quotient.eq]
      rw [this]
    rw [e1]; exact avD

end SymPlGH.Hardness.Ordinary.Channel
