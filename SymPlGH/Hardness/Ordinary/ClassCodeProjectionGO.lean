module

public import SymPlGH.Hardness.Ordinary.ClassCodeProjection
public import SymPlGH.Hardness.Ordinary.ChartDiamondEntry

/-!
# The codes `G` and `O` of the selected pump are exactly adjoinable

Section 34: the twins of the
diamond `Δ(X)` of the selected pump are `D(F)`, the code `G` (same outer and
active label), and `F ⊔ D(F) = D(E)` is the code `O` (same outer label).

* `sameG_exactAdjoinable`: the twin step applied to `Δ(X)` divided by its
  constant diagonal `Σ X`, whose entries lie in `[0, 1]` and equal one exactly
  on `G` (the chart field `diam_entry`).
* `sameO_exactAdjoinable`: the support step applied to `1_F · 1_G`, whose
  entry at `(u, v)` is `h` when the outer labels agree and zero otherwise.
* `codeProjectionG_exactAdjoinable`, `codeProjectionO_exactAdjoinable`: the
  indicators divided by the class sizes `h s` and `h s 2^e`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open PlanarCounting.Statement SymPlGH.GHStatement
open scoped Classical BigOperators Matrix

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- The relation of the code `G`: same outer and active label. -/
abbrev SameG (C : SeparatedChart P L X) (u v : Fin L.order) : Prop :=
  (C.label u).1 = (C.label v).1 ∧ (C.label u).2.2.1 = (C.label v).2.2.1

/-- The relation of the code `O`: same outer label. -/
abbrev SameO (C : SeparatedChart P L X) (u v : Fin L.order) : Prop :=
  (C.label u).1 = (C.label v).1

/-- **The code `G` is exactly adjoinable.** -/
theorem sameG_exactAdjoinable (C : SeparatedChart P L X) (hX : ClassActualPump P L X) :
    ExactAdjoinable L (fun u v => if SameG C u v then 1 else 0) := by
  have nn : ∀ a b, 0 ≤ X a b := hX.1.1
  obtain ⟨psd, -⟩ := hX.1.2
  have hR : RealAdjoinable L X := realAdjoinable_of_classActual hX.2 hX.1.1
  have hsym : ∀ a b, X a b = X b a := fun a b => (psd_symm psd a b).symm
  have hD := hR.diam hsym
  set Δ := realDiam L.core X with hΔ
  set σ : ℝ := ∑ c, ∑ d, X c d with hσ
  have hdiag : ∀ a, Δ a a = σ := fun a => diam_diag core_unimodular X a
  have hDpsd : Δ.PosSemidef := diam_posSemidef nn
  have hσpos : 0 < σ := by
    obtain ⟨u⟩ : Nonempty (Fin L.order) := ⟨C.label.symm (⟨0, by have := C.two_le_h; omega⟩,
      ⟨0, C.s_pos⟩, 0, ⟨0, by have := C.two_le_h; omega⟩)⟩
    have hu : 0 < X u u := by
      rw [C.pump_form]
      simp only [and_self, ↓reduceIte]
      simp only [Finset.prod_const_one, mul_one]
      exact C.scale_pos
    have h1 : X u u ≤ ∑ d, X u d :=
      Finset.single_le_sum (fun d _ => nn u d) (Finset.mem_univ u)
    have h2 : ∑ d, X u d ≤ σ :=
      Finset.single_le_sum (f := fun c => ∑ d, X c d) (fun c _ => Finset.sum_nonneg fun d _ => nn c d)
        (Finset.mem_univ u)
    linarith
  let M : Matrix (Fin L.order) (Fin L.order) ℝ := fun u v => Δ u v / σ
  have hM : RealAdjoinable L M := by
    refine RealAdjoinable.of_pos_mul (M := M) hσpos ?_
    convert hD using 2 with u v
    simp only [M]
    field_simp [hσpos.ne']
  have bounds (u v : Fin L.order) : 0 ≤ M u v ∧ M u v ≤ 1 := by
    have h0 : 0 ≤ Δ u v := diam_nonneg psd u v
    have hsq : Δ u v ^ 2 ≤ Δ u u * Δ v v := psd_entry_sq_le hDpsd u v
    rw [hdiag, hdiag] at hsq
    have hle : Δ u v ≤ σ := by nlinarith
    exact ⟨div_nonneg h0 hσpos.le, (div_le_one hσpos).mpr hle⟩
  have key : ∀ u v, M u v = 1 ↔ SameG C u v := by
    intro u v
    show M u v = 1 ↔ ((C.label u).1 = (C.label v).1 ∧ (C.label u).2.2.1 = (C.label v).2.2.1)
    rw [← C.diam_entry u v]
    show Δ u v / σ = 1 ↔ Δ u v = Δ u u
    rw [hdiag u, div_eq_one_iff_eq hσpos.ne']
  have e : (fun u v => if SameG C u v then (1 : ℝ) else 0) = fun u v => if M u v = 1 then 1 else 0 := by
    funext u v
    by_cases h : SameG C u v
    · rw [ite_eq_left_iff.mpr (fun e => absurd h e), ite_eq_left_iff.mpr (fun e => absurd ((key u v).mpr h) e)]
    · rw [ite_eq_right_iff.mpr (fun e => absurd e h), ite_eq_right_iff.mpr (fun e => absurd ((key u v).mp e) h)]
  rw [e]
  exact exactAdjoinable_iff.mpr ⟨hM.twin (fun u v => (bounds u v).1) (fun u v => (bounds u v).2),
    fun a b => by
      split_ifs
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩⟩

/-- **The code `O` is exactly adjoinable.** -/
theorem sameO_exactAdjoinable (C : SeparatedChart P L X) (hX : ClassActualPump P L X) :
    ExactAdjoinable L (fun u v => if SameO C u v then 1 else 0) := by
  let F : Matrix (Fin L.order) (Fin L.order) ℝ := fun u v => if SameF C u v then 1 else 0
  let G : Matrix (Fin L.order) (Fin L.order) ℝ := fun u v => if SameG C u v then 1 else 0
  have hFG := (sameF_exactAdjoinable C hX).mul (sameG_exactAdjoinable C hX)
  have e : (fun u v => if SameO C u v then (1 : ℝ) else 0) = fun u v => if (F * G) u v ≠ 0 then 1 else 0 := by
    funext u v
    have hnn : ∀ w, 0 ≤ F u w * G w v := fun w => by
      simp only [F, G]; split_ifs <;> norm_num
    by_cases h : SameO C u v
    · let w := C.label.symm ((C.label u).1, (C.label u).2.1, (C.label v).2.2.1, (C.label u).2.2.2)
      have hw : F u w * G w v = 1 := by
        simp only [F, G, w, SameF, SameG, Equiv.apply_symm_apply, and_true]
        rw [ite_eq_left_iff.mpr (fun e => absurd h e)]
        simp
      have hpos : 0 < (F * G) u v := by
        rw [Matrix.mul_apply]
        exact lt_of_lt_of_le (by rw [hw]; exact one_pos)
          (Finset.single_le_sum (fun w _ => hnn w) (Finset.mem_univ w))
      rw [ite_eq_left_iff.mpr (fun e => absurd h e), ite_eq_left_iff.mpr (fun e => absurd hpos.ne' e)]
    · have hz : (F * G) u v = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun w _ => ?_
        simp only [F, G, SameF, SameG]
        split_ifs with h1 h2
        · exact absurd (h1.1.trans h2.1) h
        · simp
        · simp
        · simp
      rw [ite_eq_right_iff.mpr (fun e => absurd e h), ite_eq_right_iff.mpr (fun e => absurd hz e)]
  rw [e]
  exact hFG.supp

end SymPlGH.Hardness.Ordinary
