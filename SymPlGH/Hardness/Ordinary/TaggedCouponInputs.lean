module

public import SymPlGH.Hardness.Ordinary.TaggedCoupon
public import SymPlGH.Hardness.Ordinary.ResidualCrossings
public import SymPlGH.Hardness.Ordinary.RecordInputsProof

/-!
# Tagged coupons of every compiler data

See Lemma 38.3. The two indicators that the coupon network uses are
approximable at an extremal pump: the `O`-indicator is `approxEven_oInd`, and the indicator of
the code `E` (same outer, residual and active label) is the limit of the Schur powers of the
normalized pump, whose entries equal one exactly on `E` (`approxEven_eIndF`, the first half of
the proof of `approxEven_oInd`). With the normalized diagonal of the core, every compiler data
has a tagged coupon (`hasTaggedCoupon`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open scoped BigOperators ComplexConjugate Matrix
open NoPump Filter Topology

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- **The indicator of the code `E` is approximable** at an extremal pump: the normalized pump
has entries in `[0, 1]`, equal to one exactly on `E`, so its Schur powers tend to `1_E`. -/
theorem approxEven_eIndF (hX : IsExtremalPump P L X) (C : SeparatedChart P L X) :
    (fun x : Fin 2 → Fin L.order => Coupon.eIndF C (x 0) (x 1)) ∈ ApproxEven P L 2 := by
  have hp := hX.1
  have nnX := hp.1.1
  obtain ⟨psdX, -⟩ := hp.1.2
  set D : Matrix (Fin L.order) (Fin L.order) ℝ := C.scale⁻¹ • X with hDdef
  have hD : ClassActual P L D := ClassActual.smul hp.2 (inv_ne_zero C.scale_pos.ne')
  have symm : ∀ a b, D b a = D a b := fun a b => by
    simp only [hDdef, Matrix.smul_apply, smul_eq_mul, psd_symm psdX]
  have nn : ∀ u v, 0 ≤ D u v := fun u v => by
    simp only [hDdef, Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr C.scale_pos.le) (nnX u v)
  have le : ∀ u v, D u v ≤ 1 := fun u v => by
    simp only [hDdef, Matrix.smul_apply, smul_eq_mul]
    rw [inv_mul_le_iff₀ C.scale_pos, mul_one]
    exact psd_entry_le psdX C.scale_pos.le (fun a => Or.inr (pump_diag C a)) u v
  have hone : ∀ u v, D u v = 1 ↔ eKey C u = eKey C v := fun u v => by
    simp only [hDdef, Matrix.smul_apply, smul_eq_mul]
    rw [inv_mul_eq_one₀ C.scale_pos.ne', eq_comm, pump_eq_scale_iff]
  obtain ⟨A, hA, -, lim⟩ := schur_approximants hD symm nn le
  have limE : ∀ u v, Tendsto (fun k => A k u v) atTop (𝓝 (eInd C u v)) := fun u v => by
    have := lim u v
    simp only [hone] at this
    exact this
  have h1 : (fun x : Fin 2 → Fin L.order => ((eInd C (x 0) (x 1) : ℝ) : ℂ)) ∈ ApproxEven P L 2 :=
    ApproxEven.of_tendsto (fun k => ApproxEven.classActual (hA k))
      (fun x => (Complex.continuous_ofReal.tendsto _).comp (limE _ _))
  refine ApproxEven.congr h1 fun x => ?_
  unfold eInd eKey Coupon.eIndF
  by_cases h : (C.label (x 0)).1 = (C.label (x 1)).1 ∧ (C.label (x 0)).2.1 = (C.label (x 1)).2.1 ∧
      (C.label (x 0)).2.2.1 = (C.label (x 1)).2.2.1
  · rw [Coupon.iteT h, Coupon.iteT (by simp [h.1, h.2.1, h.2.2])]
    simp
  · rw [Coupon.iteF h, Coupon.iteF (by
      intro h'
      simp only [Prod.mk.injEq] at h'
      exact h h')]
    simp

variable {C : SeparatedChart P L X} {M : Matrix (Fin L.order) (Fin L.order) P.field.K} {r : ℝ}

/-- **Every compiler data of an extremal pump has a tagged coupon** (Lemma 38.3). -/
theorem hasTaggedCoupon (hdiag : ∀ a, L.core a a = 1) (hX : IsExtremalPump P L X)
    (D : CompilerData C M r) : HasTaggedCoupon D :=
  Coupon.exists_taggedCoupon C D hdiag (approxEven_oInd hX C) (approxEven_eIndF hX C)

end SymPlGH.Hardness.Ordinary
