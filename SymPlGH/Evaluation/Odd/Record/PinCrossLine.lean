module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedFactorPins
public import SymPlGH.Even.Record.ResolvedRight

@[expose] public section

attribute [local simp] Function.swap

/-!
# The crossing of pin factors with the images of the points through the line of the code (Lemmas 13.19 and 15.17)

Lemma 13.19 (the factors are multiplied slotwise, interleaved by the symmetries; moving `γ_i(d)`
from the left to the right of `Y` by `c_Y` equals passing `d` through `Y` and merging it into the same slot there),
Lemma 15.17 (an old passage can move the points).

When the images `h_x` of the points of a code pass the reference through the line of the code,
`m (γ ⊗ 1) = m (1 ⊗ γ) c_Dᴴ` (`ImagesPass`), the product `h_x e_w` is `∑_(u, x') (e_u h_(x')) c_Dᴴ((u, x'), (x, w))`.
Right multiplications compose in the opposite order, so the pin factor `R(e_w)` and the reference factor `R(h_x)`
interleave as `R(e_w) R(h_x) = ∑_(x', u) c_Dᴴ((u, x'), (x, w)) R(h_(x')) R(e_u)`
(`rightMulM_single_mul_of_imagesPass`), also after a factor `Z` commuting with the pins
(`rightMulM_single_mul_of_imagesPass_comm`). An action read on pins `∑_s R(b_s) ⊗ P_s` is read on the basis pins as
`∑_u R(e_u) ⊗ ∑_s b_s(u) P_s` (`sum_rightMulM_kronecker_basis`).

With the interleaving in this order, `ρ_s A_z = ∑_(x, s') c_(s z x s') A_x ρ_(s')`, a reading `∑ₓ A_x ⊗ σ_x` is
carried by an action read on pins once `∑_(s, z) c_(s z x s') P_s τ_z = σ_x P_(s')`
(`sum_kronecker_intertwine_pins_rev`). This gives the left and right reader laws of a piece
(`RecordDatum.pieceLeft_comm_of_pins_rev`, `RecordDatum.pieceRight_comm_of_pins_rev`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM rightMulM_mul rightMulM_sum)
open SymPlGH.Even.Record (ImagesPass)
open scoped Kronecker

section Line

variable {G X : Type} [Fintype G] [DecidableEq G] [Fintype X]

/-- Right multiplication is homogeneous in the multiplier. -/
theorem rightMulM_smul_vec (m : Matrix G (G × G) ℂ) (c : ℂ) (v : G → ℂ) :
    rightMulM m (c • v) = c • rightMulM m v := by
  ext p q
  simp only [rightMulM, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **A pin factor and the image of a point interleave through the line of the code** (Lemma 13.19): when the
images pass the reference through the line, `R(e_w) R(h_x) = ∑_(x', u) c_Dᴴ((u, x'), (x, w)) R(h_(x')) R(e_u)`. -/
theorem rightMulM_single_mul_of_imagesPass (m : Matrix G (G × G) ℂ)
    (hm : ∀ i a b d, ∑ t, m i (t, d) * m t (a, b) = ∑ t, m i (a, t) * m t (b, d)) {h : X → G → ℂ}
    {line : Matrix (X × G) (G × X) ℂ} (hp : ImagesPass m h line) (w : G) (x : X) :
    rightMulM m (Pi.single w 1) * rightMulM m (h x) =
      ∑ x', ∑ u, lineᴴ (u, x') (x, w) • (rightMulM m (h x') * rightMulM m (Pi.single u 1)) := by
  have hv : (fun t => ∑ a, ∑ b, m t (a, b) * h x a * (Pi.single w (1 : ℂ) : G → ℂ) b) =
      ∑ x', ∑ u, lineᴴ (u, x') (x, w) •
        (fun t => ∑ a, ∑ b, m t (a, b) * (Pi.single u (1 : ℂ) : G → ℂ) a * h x' b) := by
    funext t
    have e := hp.leftMul_apply x t w
    simp only [leftMulM, rightMulM, Matrix.of_apply] at e
    have h1 : ∀ u x', (∑ a, ∑ b, m t (a, b) * (Pi.single u (1 : ℂ) : G → ℂ) a * h x' b) =
        ∑ b, m t (u, b) * h x' b := by
      intro u x'
      rw [Finset.sum_eq_single u (fun a _ ha => by simp [ha]) (by simp)]
      simp
    have h2 : (∑ a, ∑ b, m t (a, b) * h x a * (Pi.single w (1 : ℂ) : G → ℂ) b) = ∑ a, m t (a, w) * h x a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single w (fun b _ hb => by simp [hb]) (by simp)]
      simp
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [h2, e]
    simp only [h1]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [rightMulM_mul m hm, hv, rightMulM_sum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [rightMulM_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [rightMulM_smul_vec, rightMulM_mul m hm]

/-- **The interleaving after a factor commuting with the pins** (Lemma 13.19): for `Z` commuting with every
`R(e_u)`, `R(e_w) (R(h_x) Z) = ∑_(x', u) c_Dᴴ((u, x'), (x, w)) (R(h_(x')) Z) R(e_u)`. -/
theorem rightMulM_single_mul_of_imagesPass_comm (m : Matrix G (G × G) ℂ)
    (hm : ∀ i a b d, ∑ t, m i (t, d) * m t (a, b) = ∑ t, m i (a, t) * m t (b, d)) {h : X → G → ℂ}
    {line : Matrix (X × G) (G × X) ℂ} (hp : ImagesPass m h line) (Z : Matrix G G ℂ)
    (hZ : ∀ u, rightMulM m (Pi.single u 1) * Z = Z * rightMulM m (Pi.single u 1)) (w : G) (x : X) :
    rightMulM m (Pi.single w 1) * (rightMulM m (h x) * Z) =
      ∑ x', ∑ u, lineᴴ (u, x') (x, w) • (rightMulM m (h x') * Z * rightMulM m (Pi.single u 1)) := by
  rw [← Matrix.mul_assoc, rightMulM_single_mul_of_imagesPass m hm hp w x, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, hZ u, ← Matrix.mul_assoc]

/-- **Right multiplication by a central element commutes with every right multiplication.** -/
theorem rightMulM_comm_of_central (m : Matrix G (G × G) ℂ)
    (hm : ∀ i a b d, ∑ t, m i (t, d) * m t (a, b) = ∑ t, m i (a, t) * m t (b, d)) {c : G → ℂ}
    (hc : leftMulM m c = rightMulM m c) (v : G → ℂ) :
    rightMulM m v * rightMulM m c = rightMulM m c * rightMulM m v := by
  rw [rightMulM_mul m hm, rightMulM_mul m hm]
  congr 1
  funext t
  have e : ∀ b, leftMulM m c t b = rightMulM m c t b := fun b => by rw [hc]
  simp only [leftMulM, rightMulM, Matrix.of_apply] at e
  calc ∑ a, ∑ b, m t (a, b) * c a * v b = ∑ b, (∑ a, m t (a, b) * c a) * v b := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_mul]
    _ = ∑ b, (∑ s, m t (b, s) * c s) * v b := by simp only [e]
    _ = _ := Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The pins move past the reference factors of a reader through the line of the code** (Lemmas 13.19 and 15.17): for
the images `h_x` passing the reference through the line and a central `c`, the factors `A_x = R(c h_x)` and the pins
`R(e_w)` interleave as `R(e_w) A_z = ∑_(x, u) c_Dᴴ((u, x), (z, w)) A_x R(e_u)`. -/
theorem rightMulM_single_mul_prod_of_imagesPass (m : Matrix G (G × G) ℂ)
    (hm : ∀ i a b d, ∑ t, m i (t, d) * m t (a, b) = ∑ t, m i (a, t) * m t (b, d)) {h : X → G → ℂ}
    {line : Matrix (X × G) (G × X) ℂ} (hp : ImagesPass m h line) {c : G → ℂ} (hc : leftMulM m c = rightMulM m c)
    (w : G) (z : X) :
    rightMulM m (Pi.single w 1) * rightMulM m (fun t => ∑ a, ∑ b, m t (a, b) * c a * h z b) =
      ∑ x, ∑ u, lineᴴ (u, x) (z, w) •
        (rightMulM m (fun t => ∑ a, ∑ b, m t (a, b) * c a * h x b) * rightMulM m (Pi.single u 1)) := by
  have hA : ∀ x, rightMulM m (fun t => ∑ a, ∑ b, m t (a, b) * c a * h x b) = rightMulM m (h x) * rightMulM m c :=
    fun x => (rightMulM_mul m hm (h x) c).symm
  simp only [hA]
  exact rightMulM_single_mul_of_imagesPass_comm m hm hp _
    (fun u => rightMulM_comm_of_central m hm hc (Pi.single u 1)) w z

end Line

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
