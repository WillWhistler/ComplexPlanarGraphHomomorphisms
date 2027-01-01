module

public import SymPlGH.Hardness.Ordinary.Channel.FactorNested
public import SymPlGH.Hardness.Ordinary.Channel.Meet

/-!
# Relations of a factor and their lifts

Lemma 33.6, for the relations used by Theorem 33.4 and Lemmas 32.7 and 33.5 at a
factor. The lift `X ⊗ (= on W)` of a relation of the factor
(`Factor.liftSetoid`) has the lifted indicator and class average, the same
widths, and commutes with meets and joins; the dual at the level of the lift
is the dual at the factor, read on the first coordinate
(`dual_liftSetoid`), so its width is multiplied by `|W|`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Channel

open Matrix SymPlGH.TwoSorted SymPlGH.Core
open scoped BigOperators Matrix Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Factor

variable {Top : ChannelLevel ι} {α : Type} [Fintype α] [DecidableEq α] (F : Factor Top α)

/-- The indicator of a lifted relation is the lift of its indicator. -/
theorem indicator_liftSetoid (X : Setoid α) : indicator (F.liftSetoid X) = F.lift (indicator X) := by
  ext y y'
  simp only [indicator, Matrix.of_apply, lift_apply, liftSetoid_r]
  by_cases hw : (F.form.φ y).2 = (F.form.φ y').2
  · rw [ite_eq_left hw]; by_cases hx : X (F.form.φ y).1 (F.form.φ y').1 <;> simp [hx, hw]
  · rw [ite_eq_right hw]; simp [hw]

/-- A class of the lifted relation has the size of the corresponding class of the relation. -/
theorem card_class_liftSetoid (X : Setoid α) (y : ι) :
    (matrixAverageClass (F.liftSetoid X) y).card = (matrixAverageClass X (F.form.φ y).1).card := by
  refine Finset.card_bij' (fun y' _ => (F.form.φ y').1)
    (fun b _ => F.form.φ.symm (b, (F.form.φ y).2)) ?_ ?_ ?_ ?_
  · intro y' hy'
    exact (mem_matrixAverageClass X).mpr ((mem_matrixAverageClass _).mp hy').1
  · intro b hb
    refine (mem_matrixAverageClass _).mpr ⟨?_, ?_⟩
    · simpa using (mem_matrixAverageClass X).mp hb
    · simp
  · intro y' hy'
    have h2 := ((mem_matrixAverageClass _).mp hy').2
    rw [h2]; simp
  · intro b _; simp

/-- Lifting a relation of class width `a` gives a relation of class width `a`. -/
theorem width_liftSetoid {X : Setoid α} {a : ℕ} (h : ClassAverageWidth X a) :
    ClassAverageWidth (F.liftSetoid X) a := fun y => by
  rw [F.card_class_liftSetoid]; exact h _

/-- The class average of a lifted relation is the lift of its class average. -/
theorem classAverage_liftSetoid (X : Setoid α) :
    matrixClassAverage (F.liftSetoid X) = F.lift (matrixClassAverage X) := by
  ext y y'
  simp only [matrixClassAverage, lift_apply, liftSetoid_r, F.card_class_liftSetoid]
  by_cases hw : (F.form.φ y).2 = (F.form.φ y').2
  · rw [ite_eq_left hw]; by_cases hx : X (F.form.φ y).1 (F.form.φ y').1 <;> simp [hx, hw]
  · rw [ite_eq_right hw]; simp [hw]

/-- Lifting relations is monotone. -/
theorem liftSetoid_mono {X Y : Setoid α} (h : X ≤ Y) : F.liftSetoid X ≤ F.liftSetoid Y :=
  fun _ _ hxy => ⟨h hxy.1, hxy.2⟩

/-- Lifting relations commutes with meets. -/
theorem liftSetoid_inf (X Y : Setoid α) :
    F.liftSetoid (X ⊓ Y) = F.liftSetoid X ⊓ F.liftSetoid Y := by
  ext y y'
  rw [Setoid.inf_iff_and, liftSetoid_r, liftSetoid_r, liftSetoid_r]
  exact ⟨fun ⟨h, hw⟩ => ⟨⟨(Setoid.inf_iff_and.mp h).1, hw⟩, ⟨(Setoid.inf_iff_and.mp h).2, hw⟩⟩,
    fun ⟨⟨h1, hw⟩, ⟨h2, _⟩⟩ => ⟨Setoid.inf_iff_and.mpr ⟨h1, h2⟩, hw⟩⟩

/-- Lifting relations commutes with joins. -/
theorem liftSetoid_sup (X Y : Setoid α) :
    F.liftSetoid (X ⊔ Y) = F.liftSetoid X ⊔ F.liftSetoid Y := by
  refine le_antisymm (fun y y' h => ?_) (sup_le (F.liftSetoid_mono le_sup_left)
    (F.liftSetoid_mono le_sup_right))
  set w := (F.form.φ y).2
  let Z : Setoid α := Setoid.comap (fun a => F.form.φ.symm (a, w)) (F.liftSetoid X ⊔ F.liftSetoid Y)
  have hX : X ≤ Z := fun a b hab => by
    show (F.liftSetoid X ⊔ F.liftSetoid Y) _ _
    exact (le_sup_left : F.liftSetoid X ≤ _) (by simp [liftSetoid_r, hab])
  have hY : Y ≤ Z := fun a b hab => by
    show (F.liftSetoid X ⊔ F.liftSetoid Y) _ _
    exact (le_sup_right : F.liftSetoid Y ≤ _) (by simp [liftSetoid_r, hab])
  have hZ := (sup_le hX hY) h.1
  have e1 : F.form.φ.symm ((F.form.φ y).1, w) = y := by simp [w]
  have e2 : F.form.φ.symm ((F.form.φ y').1, w) = y' := by
    have : w = (F.form.φ y').2 := h.2
    rw [this]; simp
  have : (F.liftSetoid X ⊔ F.liftSetoid Y) (F.form.φ.symm ((F.form.φ y).1, w))
      (F.form.φ.symm ((F.form.φ y').1, w)) := hZ
  rwa [e1, e2] at this

/-- An entry product of `H` at a common `W`-label. -/
theorem columnProduct (p : α) (w : F.W) (y y' : ι) :
    Top.H (F.form.φ.symm (p, w)) y' * star (Top.H (F.form.φ.symm (p, w)) y) =
      (F.form.g y' * F.form.g y * (F.form.V w (F.form.φ y').2 * star (F.form.V w (F.form.φ y).2))) *
        (F.form.U p (F.form.φ y').1 * star (F.form.U p (F.form.φ y).1)) := by
  simp only [F.form.formula, Equiv.apply_symm_apply, star_mul', F.form.star_g]
  have h1 := F.form.g_sq (F.form.φ.symm (p, w))
  linear_combination (F.form.g y' * F.form.g y * (F.form.V w (F.form.φ y').2 *
    star (F.form.V w (F.form.φ y).2)) * (F.form.U p (F.form.φ y').1 *
      star (F.form.U p (F.form.φ y).1))) * h1

/-- **The dual of a lift** is the dual at the factor on the first coordinate. -/
theorem dual_liftSetoid [Nonempty α] (X : Setoid α) (y y' : ι) :
    (hadamardColumnDual Top.H Top.hadamard (F.liftSetoid X)) y y' ↔
      (hadamardColumnDual F.form.U F.U_props.1 X) (F.form.φ y).1 (F.form.φ y').1 := by
  have cne : ∀ w : F.W, F.form.g y' * F.form.g y *
      (F.form.V w (F.form.φ y').2 * star (F.form.V w (F.form.φ y).2)) ≠ 0 := by
    intro w h
    have n := F.liftPhase_normSq y y y'
    have := congrArg Complex.normSq h
    simp only [Complex.normSq_mul, Complex.normSq_zero, Complex.star_def, Complex.normSq_conj,
      F.normSq_g, F.normSq_V, mul_one] at this
    exact one_ne_zero this
  constructor
  · intro h a b hab
    set w := Classical.arbitrary F.W
    have := h (F.form.φ.symm (a, w)) (F.form.φ.symm (b, w)) (by simp [liftSetoid_r, hab])
    simp only [diamondColumnPhase] at this ⊢
    rw [F.columnProduct, F.columnProduct] at this
    exact mul_left_cancel₀ (cne w) this
  · intro h a b hab
    simp only [diamondColumnPhase] at h ⊢
    have ha : F.form.φ.symm ((F.form.φ a).1, (F.form.φ a).2) = a := by simp
    have hb : F.form.φ.symm ((F.form.φ b).1, (F.form.φ a).2) = b := by rw [hab.2]; simp
    have hh := h (F.form.φ a).1 (F.form.φ b).1 hab.1
    simp only [diamondColumnPhase] at hh
    rw [← ha, ← hb, F.columnProduct, F.columnProduct, hh]

/-- If the column dual of a relation at the factor has width `e`, the column dual of its lift at
    the level has width `e` times the size of the second factor. -/
theorem width_dual_liftSetoid [Nonempty α] {X : Setoid α} {e : ℕ}
    (h : ClassAverageWidth (hadamardColumnDual F.form.U F.U_props.1 X) e) :
    ClassAverageWidth (hadamardColumnDual Top.H Top.hadamard (F.liftSetoid X))
      (e * Fintype.card F.W) := by
  intro y
  have eq : matrixAverageClass (hadamardColumnDual Top.H Top.hadamard (F.liftSetoid X)) y =
      ((matrixAverageClass (hadamardColumnDual F.form.U F.U_props.1 X) (F.form.φ y).1) ×ˢ
        Finset.univ).map F.form.φ.symm.toEmbedding := by
    ext y'
    simp only [mem_matrixAverageClass, Finset.mem_map, Finset.mem_product, Finset.mem_univ,
      and_true, Equiv.coe_toEmbedding, F.dual_liftSetoid]
    constructor
    · intro hy; exact ⟨F.form.φ y', hy, by simp⟩
    · rintro ⟨q, hq, rfl⟩
      simpa using hq
  rw [eq, Finset.card_map, Finset.card_product, h, Finset.card_univ]

/-- If a relation lies below its column dual at the factor, its lift lies below its column dual at
    the level. -/
theorem liftSetoid_le_dual [Nonempty α] {X : Setoid α}
    (h : X ≤ hadamardColumnDual F.form.U F.U_props.1 X) :
    F.liftSetoid X ≤ hadamardColumnDual Top.H Top.hadamard (F.liftSetoid X) :=
  fun _ _ hyy => (F.dual_liftSetoid X _ _).mpr (h hyy.1)

end Factor

end SymPlGH.Hardness.Ordinary.Channel
