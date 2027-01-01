module

public import SymPlGH.Hardness.Ordinary.RecordBlock
public import SymPlGH.Hardness.Ordinary.MomentBand
public import SymPlGH.Paper.NeutralRecord.RecordAlgebra
public import SymPlGH.Paper.NeutralRecord.CouponChain
public import SymPlGH.Paper.NeutralRecord.CouponTables
public import SymPlGH.Paper.NeutralRecord.CouponTorsion

/-!
# The value of the record block (Lemma 36.1 with C7(b))

On compiler data at neutral terminals (`NeutralCompilerData`, Lemma 38.3).

Lemma 36.1. The band, as a four-mark tensor
`(s/m) Σ_ν B_ν(u, w) conj B_ν(v, z)` in the plane order `(u, w, z, v)`
(`bandKernel4_neutral`), reads a matrix without hidden dependence through its middle
marks (`bandKernel4_mid_neutral`) and through its outer marks (`bandKernel4_out_neutral`) in
the same way: it keeps the outer label, equates the cube labels and traces out
the active label. Hence the record block of `RecordBlock` at chart labels is
`m⁻² R_a(p_{y₁}, p_{x₁}) conj R_{a'}(p_{y₂}, p_{x₂}) Tr(G_a G_{a'}^*)` on the
matching outer labels and equal cube labels, summed over the tags `a, a'` read
from the two tag tuples (`kBlockV_eq_neutral`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open CompilerFactorization Residual Moments Chart
open scoped BigOperators ComplexConjugate Classical

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)

/-- The band as a four-mark tensor in the plane order `(u, w, z, v)`. -/
def bandKernel4_neutral (u w z v : Fin L.order) : ℂ :=
  (C.s : ℂ) / (2 : ℂ) ^ C.e * ∑ ν, bandBasis C ν u w * conj (bandBasis C ν v z)

/-- The labels of a class without its active label. -/
def hfLabel_neutral (u : Fin L.order) : Fin C.h × Fin C.s × Cube C.e :=
  ((C.label u).1, (C.label u).2.1, (C.label u).2.2.1)

/-- The `F`-label of a chart colour is its first three coordinates. -/
theorem hfLabel_colour_neutral (i : Fin C.h) (p : Fin C.s) (x : Cube C.e) (a : Fin C.h) :
    hfLabel_neutral C (colour C i p x a) = (i, p, x) := by
  simp [hfLabel_neutral, label_colour]

/-- The band channel acts through the four-mark band kernel. -/
theorem bandChannel_kernel4_neutral (Y : Matrix (Fin L.order) (Fin L.order) ℂ) (u v : Fin L.order) :
    bandChannel C Y u v = ∑ w, ∑ z, bandKernel4_neutral C u w z v * Y w z := by
  unfold bandChannel bandKernel4_neutral
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun ν _ => ?_
  ring

/-- The band channel of a matrix without hidden dependence. -/
theorem bandChannel_hf_neutral (Y : Matrix (Fin L.order) (Fin L.order) ℂ)
    (m : Fin C.h × Fin C.s × Cube C.e → Fin C.h × Fin C.s × Cube C.e → ℂ)
    (hY : ∀ w z, Y w z = m (hfLabel_neutral C w) (hfLabel_neutral C z)) (u v : Fin L.order) :
    bandChannel C Y u v = if (C.label u).1 = (C.label v).1 ∧ (C.label u).2.2.1 = (C.label v).2.2.1 then
      ((2 : ℂ) ^ C.e)⁻¹ * ∑ y, m ((C.label u).1, (C.label u).2.1, y) ((C.label u).1, (C.label v).2.1, y)
    else 0 := by
  obtain ⟨⟨i, p, x, a⟩, rfl⟩ : ∃ l, C.label.symm l = u := ⟨C.label u, by simp⟩
  obtain ⟨⟨i', p', x', a'⟩, rfl⟩ : ∃ l, C.label.symm l = v := ⟨C.label v, by simp⟩
  let Y' : Matrix (Fin L.order) (Fin L.order) ℂ := fun w z =>
    if (C.label w).1 = i ∧ (C.label z).1 = i then Y w z else 0
  have key := bandChannel_hiddenFree C Y' i (fun p p' y y' => m (i, p, y) (i, p', y'))
    (fun i₁ p₁ y₁ c₁ p₂ y₂ c₂ => by
      simp only [Y', label_colour, and_self, hY, hfLabel_colour_neutral]
      split_ifs <;> simp_all) i p x a i' p' x' a'
  have e : bandChannel C Y (colour C i p x a) (colour C i' p' x' a') =
      bandChannel C Y' (colour C i p x a) (colour C i' p' x' a') := by
    rw [bandChannel_colour, bandChannel_colour]
    simp only [Y', label_colour, and_self, ite_true]
  have hu : C.label.symm (i, p, x, a) = colour C i p x a := rfl
  have hv : C.label.symm (i', p', x', a') = colour C i' p' x' a' := rfl
  rw [hu, hv, e, key]
  simp only [label_colour]
  by_cases h : i = i' ∧ x = x'
  · simp [h]
  · rw [ite_eq_right (fun h' => h ⟨h'.1, h'.2.1⟩), ite_eq_right h]

/-- **The band through its middle marks** on a matrix without hidden dependence. -/
theorem bandKernel4_mid_neutral (m : Fin C.h × Fin C.s × Cube C.e → Fin C.h × Fin C.s × Cube C.e → ℂ)
    (u v : Fin L.order) :
    ∑ w, ∑ z, bandKernel4_neutral C u w z v * m (hfLabel_neutral C w) (hfLabel_neutral C z) =
      if (C.label u).1 = (C.label v).1 ∧ (C.label u).2.2.1 = (C.label v).2.2.1 then
        ((2 : ℂ) ^ C.e)⁻¹ * ∑ y, m ((C.label u).1, (C.label u).2.1, y) ((C.label u).1, (C.label v).2.1, y)
      else 0 := by
  rw [← bandChannel_hf_neutral C (Matrix.of fun w z => m (hfLabel_neutral C w) (hfLabel_neutral C z)) m (fun _ _ => rfl),
    bandChannel_kernel4_neutral]
  simp only [Matrix.of_apply]

/-- Exchanging the cube coordinates of a band index conjugates and transposes the basis matrix. -/
theorem bandBasis_swap_neutral (ν : BandIndex C) (u w : Fin L.order) :
    bandBasis C (ν.1, ν.2.1, ν.2.2.2, ν.2.2.1) w u = conj (bandBasis C ν u w) := by
  unfold bandBasis
  by_cases h : (C.label u).1 = ν.1 ∧ (C.label w).1 = ν.1 ∧ (C.label u).2.1 = (C.label w).2.1 ∧
      (C.label u).2.2.1 = ν.2.2.1 ∧ (C.label w).2.2.1 = ν.2.2.2
  · rw [ite_eq_left ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.2, h.2.2.2.1⟩, ite_eq_left h]
    simp only [map_mul, map_inv₀, Complex.conj_ofReal, Complex.conj_conj]
    ring
  · rw [ite_eq_right (fun h' => h ⟨h'.2.1, h'.1, h'.2.2.1.symm, h'.2.2.2.2, h'.2.2.2.1⟩),
      ite_eq_right h, map_zero]

/-- The four-mark band kernel satisfies `bandKernel4_neutral u w z v = conj (bandKernel4_neutral w u v z)`. -/
theorem bandKernel4_swap_neutral (u w z v : Fin L.order) :
    bandKernel4_neutral C u w z v = conj (bandKernel4_neutral C w u v z) := by
  unfold bandKernel4_neutral
  let σ : BandIndex C ≃ BandIndex C :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _))
  rw [map_mul, map_sum, ← σ.sum_comp]
  congr 1
  · rw [map_div₀, map_pow, map_natCast, map_ofNat]
  · refine Finset.sum_congr rfl fun ν _ => ?_
    have h1 := bandBasis_swap_neutral C ν w u
    have h2 := bandBasis_swap_neutral C ν z v
    simp only [σ, Equiv.prodCongr_apply, Equiv.coe_refl, id, Prod.map, Equiv.prodComm_apply,
      Prod.swap] at h1 h2 ⊢
    rw [h1, h2, map_mul, Complex.conj_conj]

/-- **The band through its outer marks** on a matrix without hidden dependence. -/
theorem bandKernel4_out_neutral (m : Fin C.h × Fin C.s × Cube C.e → Fin C.h × Fin C.s × Cube C.e → ℂ)
    (w z : Fin L.order) :
    ∑ u, ∑ v, bandKernel4_neutral C u w z v * m (hfLabel_neutral C u) (hfLabel_neutral C v) =
      if (C.label w).1 = (C.label z).1 ∧ (C.label w).2.2.1 = (C.label z).2.2.1 then
        ((2 : ℂ) ^ C.e)⁻¹ * ∑ y, m ((C.label w).1, (C.label w).2.1, y) ((C.label w).1, (C.label z).2.1, y)
      else 0 := by
  have h := bandKernel4_mid_neutral C (fun a b => conj (m a b)) w z
  have e : ∑ u, ∑ v, bandKernel4_neutral C u w z v * m (hfLabel_neutral C u) (hfLabel_neutral C v) =
      conj (∑ u, ∑ v, bandKernel4_neutral C w u v z * conj (m (hfLabel_neutral C u) (hfLabel_neutral C v))) := by
    simp only [map_sum, map_mul, Complex.conj_conj, bandKernel4_swap_neutral C _ w z]
  rw [e, h]
  split_ifs
  · simp only [map_mul, map_inv₀, map_pow, map_ofNat, map_sum, Complex.conj_conj]
  · simp

section Block

variable {C} {M : Matrix (Fin L.order) (Fin L.order) P.field.K} {r : ℝ} (D : NeutralCompilerData C M r)

/-- The entry of the tag matrix of `t` at labels without active label. -/
def tagEntry_neutral (t : D.F.Tag) (α β : Fin C.h × Fin C.s × Cube C.e) : D.F.K' :=
  if α.1 = D.F.outLabel t ∧ β.1 = D.F.inLabel t then D.F.R t α.2.1 β.2.1 * D.F.G t α.2.2 β.2.2 else 0

/-- The coupon tag matrix is the tag entry at the `F`-labels. -/
theorem couponTagMatrix_apply_neutral (t : D.F.Tag) (w u : Fin L.order) :
    couponTagMatrix_neutral D t w u = tagEntry_neutral D t (hfLabel_neutral C w) (hfLabel_neutral C u) := by
  unfold couponTagMatrix_neutral
  rw [fibre_entry]
  rfl

variable {t₀ : ℕ} (enc : D.F.Tag → Fin t₀ → Fin C.h)

/-- The indicator that a tag tuple reads the encoding of `t`. -/
def tagMatchInd_neutral (t : D.F.Tag) (z : List (Fin L.order)) : ℂ :=
  if List.ofFn (enc t) = z.map (outerOf_neutral (C := C)) then 1 else 0

/-- The coupon read at labels without active label, summed over the tags of a tag tuple. -/
def couponHF_neutral (z : List (Fin L.order)) (α β : Fin C.h × Fin C.s × Cube C.e) : ℂ :=
  ∑ t, tagMatchInd_neutral D enc t z * D.F.φ (tagEntry_neutral D t α β)

/-- **The record block at chart labels.** -/
def kBlockHF_neutral (x₂ x₁ : Fin L.order) (za : List (Fin L.order)) (y₁ y₂ : Fin L.order)
    (zr : List (Fin L.order)) : ℂ :=
  if (C.label x₁).1 = (C.label x₂).1 ∧ (C.label x₁).2.2.1 = (C.label x₂).2.2.1 then
    ((2 : ℂ) ^ C.e)⁻¹ * ∑ y', (if (C.label y₁).1 = (C.label y₂).1 ∧
        (C.label y₁).2.2.1 = (C.label y₂).2.2.1 then
      ((2 : ℂ) ^ C.e)⁻¹ * ∑ y, couponHF_neutral D enc za ((C.label y₁).1, (C.label y₁).2.1, y)
          ((C.label x₁).1, (C.label x₁).2.1, y') *
        conj (couponHF_neutral D enc zr.reverse ((C.label y₁).1, (C.label y₂).2.1, y)
          ((C.label x₁).1, (C.label x₂).2.1, y'))
    else 0)
  else 0

/-- Under the band and closure readings, the value of the record block equals its form on
    `F`-labels. -/
theorem kBlockV_eq_neutral {B : (Fin 4 → Fin L.order) → ℂ} (hB : ∀ u w z v, B ![u, w, z, v] = bandKernel4_neutral C u w z v)
    {cl : List (Fin L.order) → ℂ}
    (hcl : ∀ w u (z : List (Fin L.order)), z.length = t₀ →
      cl (w :: u :: z) = ∑ t, tagMatchInd_neutral D enc t z * D.F.φ (couponTagMatrix_neutral D t w u))
    (x₂ x₁ : Fin L.order) (za : List (Fin L.order)) (y₁ y₂ : Fin L.order) (zr : List (Fin L.order))
    (hza : za.length = t₀) (hzr : zr.length = t₀) :
    kBlockV B cl x₂ x₁ za y₁ y₂ zr = kBlockHF_neutral D enc x₂ x₁ za y₁ y₂ zr := by
  have h1 : ∀ w u, cl (w :: u :: za) = couponHF_neutral D enc za (hfLabel_neutral C w) (hfLabel_neutral C u) := fun w u => by
    rw [hcl w u za hza]; simp only [couponTagMatrix_apply_neutral]; rfl
  have h2 : ∀ w u, cl (w :: u :: zr.reverse) = couponHF_neutral D enc zr.reverse (hfLabel_neutral C w) (hfLabel_neutral C u) :=
    fun w u => by
      rw [hcl w u zr.reverse (by simp [hzr])]; simp only [couponTagMatrix_apply_neutral]; rfl
  unfold kBlockV
  simp only [hB, h1, h2]
  -- reorder to `u₁, u₂` outside and `w₁, w₂` inside
  have e : ∀ f : Fin L.order → Fin L.order → Fin L.order → Fin L.order → ℂ,
      ∑ u₂, ∑ w₂, ∑ w₁, ∑ u₁, f u₂ w₂ w₁ u₁ = ∑ u₁, ∑ u₂, ∑ w₁, ∑ w₂, f u₂ w₂ w₁ u₁ := by
    intro f
    calc ∑ u₂, ∑ w₂, ∑ w₁, ∑ u₁, f u₂ w₂ w₁ u₁ = ∑ u₂, ∑ w₂, ∑ u₁, ∑ w₁, f u₂ w₂ w₁ u₁ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ u₂, ∑ u₁, ∑ w₂, ∑ w₁, f u₂ w₂ w₁ u₁ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ u₁, ∑ u₂, ∑ w₂, ∑ w₁, f u₂ w₂ w₁ u₁ := Finset.sum_comm
      _ = ∑ u₁, ∑ u₂, ∑ w₁, ∑ w₂, f u₂ w₂ w₁ u₁ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [e]
  have inner : ∀ u₁ u₂, ∑ w₁, ∑ w₂, bandKernel4_neutral C x₁ u₁ u₂ x₂ *
      couponHF_neutral D enc za (hfLabel_neutral C w₁) (hfLabel_neutral C u₁) * bandKernel4_neutral C w₁ y₁ y₂ w₂ *
      conj (couponHF_neutral D enc zr.reverse (hfLabel_neutral C w₂) (hfLabel_neutral C u₂)) =
      bandKernel4_neutral C x₁ u₁ u₂ x₂ *
        (if (C.label y₁).1 = (C.label y₂).1 ∧ (C.label y₁).2.2.1 = (C.label y₂).2.2.1 then
          ((2 : ℂ) ^ C.e)⁻¹ * ∑ y, couponHF_neutral D enc za ((C.label y₁).1, (C.label y₁).2.1, y) (hfLabel_neutral C u₁) *
            conj (couponHF_neutral D enc zr.reverse ((C.label y₁).1, (C.label y₂).2.1, y) (hfLabel_neutral C u₂))
        else 0) := by
    intro u₁ u₂
    rw [← bandKernel4_out_neutral C (fun α β => couponHF_neutral D enc za α (hfLabel_neutral C u₁) *
      conj (couponHF_neutral D enc zr.reverse β (hfLabel_neutral C u₂))) y₁ y₂, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w₂ _ => ?_
    ring
  simp only [inner]
  exact bandKernel4_mid_neutral C (fun β₁ β₂ =>
    if (C.label y₁).1 = (C.label y₂).1 ∧ (C.label y₁).2.2.1 = (C.label y₂).2.2.1 then
      ((2 : ℂ) ^ C.e)⁻¹ * ∑ y, couponHF_neutral D enc za ((C.label y₁).1, (C.label y₁).2.1, y) β₁ *
        conj (couponHF_neutral D enc zr.reverse ((C.label y₁).1, (C.label y₂).2.1, y) β₂)
    else 0) x₁ x₂

end Block

end SymPlGH.Hardness.Ordinary
