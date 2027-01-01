module

public import SymPlGH.Hardness.Ordinary.RecordGen
public import SymPlGH.Hardness.Ordinary.RecordTrace
public import SymPlGH.Paper.NeutralRecord.RecordAlgebra
public import SymPlGH.Paper.NeutralRecord.CouponChain
public import SymPlGH.Paper.NeutralRecord.CouponTables
public import SymPlGH.Paper.NeutralRecord.CouponTorsion
public import SymPlGH.Paper.NeutralRecord.RecordValue
public import SymPlGH.Paper.NeutralRecord.RecordGen

@[expose] public section

attribute [local simp] Function.swap

/-!
# The record block as a sum of Kronecker products (Lemma 38.5)

On compiler data at neutral terminals (`NeutralCompilerData`, Lemma 38.3).

See Lemma 38.5: `K_{a,a'}(Y) = m c R_a Y R_{a'}^*` on the
`F`-fibres. On `F`-labels the record block at the outer labels `za, zr` of its
tag slots (`kFv_neutral`) is `m⁻²` times the sum over pairs of tags `(a, a')` read
from `za` and from `zr` reversed, with the same outer labels, of
`Tr(G_a G_{a'}^*)` times the Kronecker product of the residual matrices on
`F`-labels `R̂_a ⊗ conj R̂_{a'}` (`kFv_eq_sum_neutral`), where `R̂_a(x, y)` is
`R_a(p_y, p_x)` from `i(a)` to `j(a)` (`rHat_neutral`).
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open CompilerFactorization Residual Moments Chart
open scoped BigOperators ComplexConjugate Classical

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  {C : SeparatedChart P L X} {M : Matrix (Fin L.order) (Fin L.order) P.field.K} {r : ℝ}
  (D : NeutralCompilerData C M r) {t₀ : ℕ} (enc : D.F.Tag → Fin t₀ → Fin C.h)

/-- The record block on `F`-labels at the outer labels of its tag slots. -/
def kFv_neutral (x₂ x₁ : Fin C.h × Fin C.s) (za : List (Fin C.h)) (y₁ y₂ : Fin C.h × Fin C.s)
    (zr : List (Fin C.h)) : ℂ :=
  if x₁.1 = x₂.1 ∧ y₁.1 = y₂.1 then
    ((2 : ℂ) ^ C.e)⁻¹ ^ 2 * ∑ y', ∑ y, couponHFO_neutral D enc za (y₁.1, y₁.2, y) (x₁.1, x₁.2, y') *
      conj (couponHFO_neutral D enc zr.reverse (y₁.1, y₂.2, y) (x₁.1, x₂.2, y'))
  else 0

/-- The record block on `F`-labels depends on the tag positions only through their outer labels. -/
theorem kF_eq_kFv_neutral (x₂ x₁ : Fin C.h × Fin C.s) (za : List (Fin C.h × Fin C.s)) (y₁ y₂ : Fin C.h × Fin C.s)
    (zr : List (Fin C.h × Fin C.s)) (hza : za.length = t₀) (hzr : zr.length = t₀) :
    kF_neutral D enc (x₂ :: x₁ :: (za ++ y₁ :: y₂ :: zr)) =
      kFv_neutral D enc x₂ x₁ (za.map Prod.fst) y₁ y₂ (zr.map Prod.fst) := by
  have g0 : (x₂ :: x₁ :: (za ++ y₁ :: y₂ :: zr)).getD 0 (fZero_neutral C) = x₂ := rfl
  have g1 : (x₂ :: x₁ :: (za ++ y₁ :: y₂ :: zr)).getD 1 (fZero_neutral C) = x₁ := rfl
  have g2 : (x₂ :: x₁ :: (za ++ y₁ :: y₂ :: zr)).getD (2 + t₀) (fZero_neutral C) = y₁ := by
    rw [show 2 + t₀ = t₀ + 1 + 1 by omega]
    simp only [List.getD_cons_succ]
    rw [List.getD_append_right _ _ _ _ (by omega), hza, Nat.sub_self]
    rfl
  have g3 : (x₂ :: x₁ :: (za ++ y₁ :: y₂ :: zr)).getD (3 + t₀) (fZero_neutral C) = y₂ := by
    rw [show 3 + t₀ = (t₀ + 1) + 1 + 1 by omega]
    simp only [List.getD_cons_succ]
    rw [List.getD_append_right _ _ _ _ (by omega), hza, show t₀ + 1 - t₀ = 1 by omega]
    rfl
  have t1 : ((x₂ :: x₁ :: (za ++ y₁ :: y₂ :: zr)).drop 2).take t₀ = za := by
    show (za ++ y₁ :: y₂ :: zr).take t₀ = za
    rw [List.take_left' hza]
  have t2 : ((x₂ :: x₁ :: (za ++ y₁ :: y₂ :: zr)).drop (4 + t₀)).take t₀ = zr := by
    rw [show 4 + t₀ = (t₀ + 2) + 2 by omega]
    show ((za ++ y₁ :: y₂ :: zr).drop (t₀ + 2)).take t₀ = zr
    rw [show za ++ y₁ :: y₂ :: zr = (za ++ [y₁, y₂]) ++ zr by simp,
      List.drop_left' (by simp [hza]), ← hzr, List.take_length]
  unfold kF_neutral kFv_neutral
  rw [g0, g1, g2, g3, t1, t2]

/-- The residual matrix of a tag on `F`-labels, read from the `x`-side to the `y`-side. -/
def rHat_neutral (t : D.F.Tag) : Matrix (Fin C.h × Fin C.s) (Fin C.h × Fin C.s) ℂ :=
  ((rTil D.F t).map D.F.φ).transpose

/-- The lifted residual matrix of a tag is its residual matrix on matching outer labels and zero
    otherwise. -/
theorem rTil_apply_neutral (t : D.F.Tag) (y x : Fin C.h × Fin C.s) :
    rTil D.F t y x = if y.1 = D.F.outLabel t ∧ x.1 = D.F.inLabel t then D.F.R t y.2 x.2 else 0 := by
  rcases y with ⟨yi, yp⟩
  rcases x with ⟨xi, xp⟩
  simp only [rTil, Matrix.mul_apply, Matrix.transpose_apply, fEmb, Prod.mk.injEq]
  by_cases h1 : yi = D.F.outLabel t <;> by_cases h2 : xi = D.F.inLabel t <;> simp [h1, h2]

/-- The reading residual matrix of a tag is its embedded transposed residual matrix on matching
    outer labels and zero otherwise. -/
theorem rHat_apply_neutral (t : D.F.Tag) (x y : Fin C.h × Fin C.s) :
    rHat_neutral D t x y = if x.1 = D.F.inLabel t ∧ y.1 = D.F.outLabel t then D.F.φ (D.F.R t y.2 x.2) else 0 := by
  simp only [rHat_neutral, Matrix.transpose_apply, Matrix.map_apply, rTil_apply_neutral]
  by_cases h : y.1 = D.F.outLabel t ∧ x.1 = D.F.inLabel t
  · rw [ite_eq_left h, ite_eq_left ⟨h.2, h.1⟩]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.2, h'.1⟩, map_zero]

/-- `Tr(G_a G_{a'}^*)` in `ℂ`. -/
def gPair_neutral (t t' : D.F.Tag) : ℂ :=
  ∑ y', ∑ y, D.F.φ (D.F.G t y y') * conj (D.F.φ (D.F.G t' y y'))

/-- The indicator that a tuple of outer labels encodes the tag `t`. -/
def encInd_neutral (t : D.F.Tag) (z : List (Fin C.h)) : ℂ := if List.ofFn (enc t) = z then 1 else 0

/-- The encoding indicator is real. -/
theorem conj_encInd_neutral (t : D.F.Tag) (z : List (Fin C.h)) : conj (encInd_neutral D enc t z) = encInd_neutral D enc t z := by
  unfold encInd_neutral; split_ifs <;> simp

/-- The coefficient of a pair of tags in the record block. -/
def pairCoef_neutral (p : D.F.Tag × D.F.Tag) (za zr : List (Fin C.h)) : ℂ :=
  ((2 : ℂ) ^ C.e)⁻¹ ^ 2 * (encInd_neutral D enc p.1 za * encInd_neutral D enc p.2 zr.reverse *
    (if D.F.inLabel p.1 = D.F.inLabel p.2 ∧ D.F.outLabel p.1 = D.F.outLabel p.2 then 1 else 0) *
      gPair_neutral D p.1 p.2)

/-- The embedded tag entry is the product of the residual and active factors on matching outer
    labels and zero otherwise. -/
theorem phi_tagEntry_neutral (t : D.F.Tag) (α β : Fin C.h × Fin C.s × Cube C.e) :
    D.F.φ (tagEntry_neutral D t α β) = if α.1 = D.F.outLabel t ∧ β.1 = D.F.inLabel t then
      D.F.φ (D.F.R t α.2.1 β.2.1) * D.F.φ (D.F.G t α.2.2 β.2.2) else 0 := by
  unfold tagEntry_neutral
  split_ifs <;> simp

/-- The double sum over `y', y` of `a (if P then u g else 0)` times the conjugate of `b (if Q then
    u' g' else 0)` is `a · conj b · u · conj u'` times the sum of `g · conj g'` when `P` and `Q`
    both hold, and zero otherwise. -/
theorem sum_ite_pair_conj_neutral {Pr Qr : Prop} [Decidable Pr] [Decidable Qr] (a b u u' : ℂ)
    (g g' : Cube C.e → Cube C.e → ℂ) :
    ∑ y', ∑ y, (a * (if Pr then u * g y y' else 0)) * conj (b * (if Qr then u' * g' y y' else 0)) =
      if Pr ∧ Qr then a * conj b * (u * conj u') * ∑ y', ∑ y, g y y' * conj (g' y y') else 0 := by
  by_cases hP : Pr <;> by_cases hQ : Qr <;> simp only [hP, hQ, and_self, and_true, and_false,
    ↓reduceIte, mul_zero, zero_mul, map_zero, Finset.sum_const_zero]
  simp only [Finset.mul_sum, map_mul]
  refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- **The record block as a sum of Kronecker products.** -/
theorem kFv_eq_sum_neutral (x₂ x₁ : Fin C.h × Fin C.s) (za : List (Fin C.h)) (y₁ y₂ : Fin C.h × Fin C.s)
    (zr : List (Fin C.h)) :
    kFv_neutral D enc x₂ x₁ za y₁ y₂ zr = ∑ p : D.F.Tag × D.F.Tag, pairCoef_neutral D enc p za zr *
      (rHat_neutral D p.1 x₁ y₁ * conj (rHat_neutral D p.2 x₂ y₂)) := by
  have term : ∀ t t' : D.F.Tag,
      (if x₁.1 = x₂.1 ∧ y₁.1 = y₂.1 then ((2 : ℂ) ^ C.e)⁻¹ ^ 2 * ∑ y', ∑ y,
        (encInd_neutral D enc t za * D.F.φ (tagEntry_neutral D t (y₁.1, y₁.2, y) (x₁.1, x₁.2, y'))) *
          conj (encInd_neutral D enc t' zr.reverse * D.F.φ (tagEntry_neutral D t' (y₁.1, y₂.2, y) (x₁.1, x₂.2, y')))
        else 0) =
      pairCoef_neutral D enc (t, t') za zr * (rHat_neutral D t x₁ y₁ * conj (rHat_neutral D t' x₂ y₂)) := by
    intro t t'
    simp only [phi_tagEntry_neutral, sum_ite_pair_conj_neutral, pairCoef_neutral, rHat_apply_neutral, gPair_neutral, conj_encInd_neutral]
    by_cases hA : x₁.1 = D.F.inLabel t ∧ y₁.1 = D.F.outLabel t
    · rw [ite_eq_left hA]
      by_cases hB : x₂.1 = D.F.inLabel t' ∧ y₂.1 = D.F.outLabel t'
      · rw [ite_eq_left hB]
        by_cases hC : D.F.inLabel t = D.F.inLabel t' ∧ D.F.outLabel t = D.F.outLabel t'
        · have hD : x₁.1 = x₂.1 ∧ y₁.1 = y₂.1 :=
            ⟨hA.1.trans (hC.1.trans hB.1.symm), hA.2.trans (hC.2.trans hB.2.symm)⟩
          rw [ite_eq_left hD, ite_eq_left ⟨⟨hA.2, hA.1⟩, hD.2 ▸ hB.2, hD.1 ▸ hB.1⟩, ite_eq_left hC]
          ring
        · rw [ite_eq_right hC]
          have hF : ¬ ((y₁.1 = D.F.outLabel t ∧ x₁.1 = D.F.inLabel t) ∧
              (y₁.1 = D.F.outLabel t' ∧ x₁.1 = D.F.inLabel t')) := fun h =>
            hC ⟨hA.1.symm.trans h.2.2, hA.2.symm.trans h.2.1⟩
          rw [ite_eq_right hF]
          simp
      · rw [ite_eq_right hB]
        by_cases hD : x₁.1 = x₂.1 ∧ y₁.1 = y₂.1
        · have hF : ¬ ((y₁.1 = D.F.outLabel t ∧ x₁.1 = D.F.inLabel t) ∧
              (y₁.1 = D.F.outLabel t' ∧ x₁.1 = D.F.inLabel t')) := fun h =>
            hB ⟨hD.1 ▸ h.2.2, hD.2 ▸ h.2.1⟩
          rw [ite_eq_left hD, ite_eq_right hF]
          simp
        · rw [ite_eq_right hD]
          simp
    · rw [ite_eq_right hA]
      have hF : ¬ ((y₁.1 = D.F.outLabel t ∧ x₁.1 = D.F.inLabel t) ∧
          (y₁.1 = D.F.outLabel t' ∧ x₁.1 = D.F.inLabel t')) := fun h => hA ⟨h.1.2, h.1.1⟩
      rw [ite_eq_right hF]
      simp
  unfold kFv_neutral couponHFO_neutral
  simp only [Fintype.sum_prod_type]
  rw [← Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => term t t']
  by_cases hD : x₁.1 = x₂.1 ∧ y₁.1 = y₂.1
  · simp only [hD, and_self, ↓reduceIte, map_sum, Finset.sum_mul_sum, encInd_neutral]
    rw [sum4_swap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
  · simp [hD]

end SymPlGH.Hardness.Ordinary
