module

public import SymPlGH.Evaluation.Ordinary.ClassWordStatePlace
public import SymPlGH.Evaluation.Ordinary.ClassStarPlace

@[expose] public section

attribute [local simp] Function.swap

/-!
# The code passes the split star and the left action on `Xᵛ`

Lemmas 17.7 and 17.16, for the two odd extras that are maps
(`splitTilde`, `leftActDualTilde`). Bend the input of the split tilde up to the left: the bent split
star is the state `σ((b, a), ((a', b'), c)) = splitTilde((a', b'), c)(a, b)` of the five strands
`Z5` (`splitBent`). Its sum is `n ‖φ‖²` and its squared norm `n ‖φ‖⁴` (`splitBent_sum`,
`splitBent_norm`). Normalised, it is placed in the class library by the split star
(`splitBentT_placed`), so its passage blocks lie in the code (for five strands) and the
code passes it (`splitBent_codePasses`).
-/

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

section Bent

variable {n : ℕ} (D : TriangleData n) (φ : Fin n → ℂ)

/-- The bent split star: the split tilde with its input bent up to the left, a state of `Z5`. -/
def splitBent (z : (Fin n × Fin n) × ((Fin n × Fin n) × Fin n)) : ℂ :=
  splitTilde D φ z.2 (z.1.2, z.1.1)

/-- `‖φ‖²`. -/
def phiNorm : ℂ := ∑ b, star (φ b) * φ b

/-- The entries of the split bend. -/
theorem splitBent_apply (b a a' b' c : Fin n) :
    splitBent D φ ((b, a), ((a', b'), c)) =
      if a' = a ∧ c = a then star (D.H a b') * φ b' * (D.H a b * star (φ b)) else 0 :=
  splitTilde_apply D a' b' c a b

/-- **The sum of the bent split star**: `Σ σ = n ‖φ‖²`. -/
theorem splitBent_sum : ∑ z, splitBent D φ z = n * phiNorm φ := by
  simp only [Fintype.sum_prod_type, splitBent_apply, ite_and]
  simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  calc ∑ b, ∑ a, ∑ b', star (D.H a b') * φ b' * (D.H a b * star (φ b))
      = ∑ b, ∑ b', (∑ a, D.H a b * star (D.H a b')) * (φ b' * star (φ b)) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring
    _ = n * phiNorm φ := by
        simp only [H_cols, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, phiNorm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring

/-- **The squared norm of the bent split star**: `Σ |σ|² = n ‖φ‖⁴`. -/
theorem splitBent_norm : ∑ z, star (splitBent D φ z) * splitBent D φ z = n * (phiNorm φ * phiNorm φ) := by
  simp only [Fintype.sum_prod_type, splitBent_apply, ite_and, star_ite_odd, star_zero, ite_mul,
    zero_mul, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  have e : ∀ b a b', star (star (D.H a b') * φ b' * (D.H a b * star (φ b))) *
      (star (D.H a b') * φ b' * (D.H a b * star (φ b))) =
      (star (φ b') * φ b') * (star (φ b) * φ b) := by
    intro b a b'
    have h1 := D.entry_unit a b'
    have h2 := D.entry_unit a b
    simp only [star_mul', star_star]
    calc _ = (D.H a b' * star (D.H a b')) * (D.H a b * star (D.H a b)) *
          ((star (φ b') * φ b') * (star (φ b) * φ b)) := by ring
      _ = _ := by rw [h1, h2, one_mul, one_mul]
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, phiNorm,
    ← Finset.sum_mul, ← Finset.mul_sum]

end Bent


/-- The maps the code passes are closed under scalars. -/
theorem CodePasses.smul {n : ℕ} {D : TriangleData n} {PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}
    {X Y : Word Unit} {g : Matrix (cI D PK Y) (cI D PK X) ℂ} (hg : CodePasses D PK g) (k : ℂ) :
    CodePasses D PK (k • g) := by
  intro y x' q x₀
  have h := hg y x' q x₀
  simp only [Matrix.smul_apply, smul_eq_mul]
  calc ∑ k' : Fin n × Fin n, ∑ y₀ : cI D PK Y, cpair D PK Y (y, x') (k', y₀) * PK k' q * (k * g y₀ x₀)
      = k * ∑ k' : Fin n × Fin n, ∑ y₀ : cI D PK Y, cpair D PK Y (y, x') (k', y₀) * PK k' q * g y₀ x₀ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y₀ _ => ?_
        ring
    _ = _ := by
        rw [h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        ring

section Lift

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- The square root of the library order is nonzero. -/
theorem sqrt_order_ne_zero : ((Real.sqrt L.order : ℂ)) ≠ 0 := by
  intro h0
  have := sqrt_order_mul L
  rw [h0, zero_mul] at this
  exact (Nat.cast_ne_zero.mpr L.order_pos.ne') this.symm

/-- The lifted vector `liftPhi L r c` is the field vector of degree `r` scaled by `(c √order)⁻¹`. -/
theorem liftPhi_eq (r : ℕ) (c : ℂ) (b : Fin L.order) :
    liftPhi L r c b = (c⁻¹ * ((Real.sqrt L.order : ℂ))⁻¹) * fieldV L r b := by
  unfold liftPhi fieldV
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-- `‖φ‖²` for the presenting vector of the lift: `|c|⁻² ‖W(r)‖²`. -/
theorem phiNorm_liftPhi (r : ℕ) {c : ℂ} (hc : c ≠ 0) :
    phiNorm (liftPhi L r c) = (star c * c)⁻¹ * momentNorm L r := by
  have hs := sqrt_order_mul L
  have hs0 := sqrt_order_ne_zero L
  have hsr : star ((Real.sqrt L.order : ℂ)) = (Real.sqrt L.order : ℂ) := Complex.conj_ofReal _
  have hn : (L.order : ℂ) ≠ 0 := by exact_mod_cast L.order_pos.ne'
  have e : ∀ b, star (liftPhi L r c b) * liftPhi L r c b =
      ((star c * c) * (L.order : ℂ))⁻¹ * (star (fieldV L r b) * fieldV L r b) := by
    intro b
    rw [liftPhi_eq]
    simp only [star_mul', star_inv₀, hsr]
    rw [← hs]
    have hcs : star c ≠ 0 := star_ne_zero.mpr hc
    field_simp
  unfold phiNorm
  rw [Finset.sum_congr rfl fun b _ => e b, ← Finset.mul_sum, fieldV_norm]
  have hcs : star c ≠ 0 := star_ne_zero.mpr hc
  field_simp

/-- The norm `phiNorm φ` is real: it equals its conjugate. -/
theorem phiNorm_star (φ : Fin q → ℂ) : star (phiNorm φ) = phiNorm φ := by
  simp only [phiNorm, star_sum, star_mul', star_star]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The norm of the lifted vector is nonzero for `c ≠ 0` and a nonzero lift moment. -/
theorem phiNorm_liftPhi_ne_zero {r : ℕ} {c : ℂ} (hc : c ≠ 0) (hW : ∃ a, liftMoment L a r ≠ 0) :
    phiNorm (liftPhi L r c) ≠ 0 := by
  rw [phiNorm_liftPhi L r hc]
  exact mul_ne_zero (inv_ne_zero (mul_ne_zero (star_ne_zero.mpr hc) hc)) (momentNorm_ne_zero L hW)

/-- The normalisation of the bent split star. -/
def splitScaleT (r : ℕ) (c : ℂ) : ℂ := (Real.sqrt L.order : ℂ) * phiNorm (liftPhi L r c)

/-- The normalised bent split star. -/
def splitBentT (hdiag : ∀ a, L.core a a = 1) (r : ℕ) (c : ℂ)
    (z : (Fin L.order × Fin L.order) × ((Fin L.order × Fin L.order) × Fin L.order)) : ℂ :=
  (splitScaleT L r c)⁻¹ * splitBent (triangleDataOfLift L hdiag) (liftPhi L r c) z

/-- The scale of the split bend is nonzero for `c ≠ 0` and a nonzero lift moment. -/
theorem splitScaleT_ne_zero {r : ℕ} {c : ℂ} (hc : c ≠ 0) (hW : ∃ a, liftMoment L a r ≠ 0) :
    splitScaleT L r c ≠ 0 :=
  mul_ne_zero (sqrt_order_ne_zero L) (phiNorm_liftPhi_ne_zero L hc hW)

/-- The normalized split bend state is a unit vector. -/
theorem splitBentT_norm (hdiag : ∀ a, L.core a a = 1) {r : ℕ} {c : ℂ} (hc : c ≠ 0)
    (hW : ∃ a, liftMoment L a r ≠ 0) :
    ∑ z, star (splitBentT L hdiag r c z) * splitBentT L hdiag r c z = 1 := by
  have hP := phiNorm_liftPhi_ne_zero L hc hW
  have hs := sqrt_order_mul L
  have hs0 := sqrt_order_ne_zero L
  have hsr : star ((Real.sqrt L.order : ℂ)) = (Real.sqrt L.order : ℂ) := Complex.conj_ofReal _
  have e : ∀ z, star (splitBentT L hdiag r c z) * splitBentT L hdiag r c z =
      (splitScaleT L r c * splitScaleT L r c)⁻¹ *
        (star (splitBent (triangleDataOfLift L hdiag) (liftPhi L r c) z) *
          splitBent (triangleDataOfLift L hdiag) (liftPhi L r c) z) := by
    intro z
    simp only [splitBentT, splitScaleT, star_mul', star_inv₀, hsr, phiNorm_star, mul_inv]
    ring
  simp only [e, ← Finset.mul_sum, splitBent_norm, splitScaleT]
  rw [← hs]
  field_simp

/-- The entries of the normalized split bend state have a nonzero sum. -/
theorem splitBentT_sum_ne_zero (hdiag : ∀ a, L.core a a = 1) {r : ℕ} {c : ℂ} (hc : c ≠ 0)
    (hW : ∃ a, liftMoment L a r ≠ 0) : ∑ z, splitBentT L hdiag r c z ≠ 0 := by
  have hP := phiNorm_liftPhi_ne_zero L hc hW
  have hs0 := sqrt_order_ne_zero L
  have hn : (L.order : ℂ) ≠ 0 := by exact_mod_cast L.order_pos.ne'
  simp only [splitBentT, ← Finset.mul_sum, splitBent_sum]
  exact mul_ne_zero (inv_ne_zero (splitScaleT_ne_zero L hc hW)) (mul_ne_zero hn hP)

/-- **The normalised bent split star is placed** in the class library. -/
theorem splitBentT_placed (hdiag : ∀ a, L.core a a = 1) {r : ℕ} (hr : Odd r) (hrh : r < L.period)
    {c : ℂ} (hc : c ≠ 0) (hW : ∃ a, liftMoment L a r ≠ 0) :
    Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := Z5)
        (Matrix.of fun z _ => splitBentT L hdiag r c z :
          Matrix ((Fin L.order × Fin L.order) × ((Fin L.order × Fin L.order) × Fin L.order)) Unit ℂ))) := by
  have hg := splitStar_mem L hdiag hr hrh
  have hscale : (c * star c * (L.order : ℂ)) * splitScaleT L r c ≠ 0 :=
    mul_ne_zero (splitScale_ne_zero L hc) (splitScaleT_ne_zero L hc hW)
  refine ⟨unscale hscale ((boundaryPlace (a := 0) (b := 5) _ hg).congr ?_)⟩
  ext y x
  have e0 : TwoSorted.operatorContour x y 0 = y 0 := contour_right x y 0
  have e1 : TwoSorted.operatorContour x y 1 = y 1 := contour_right x y 1
  have e2 : TwoSorted.operatorContour x y 2 = y 2 := contour_right x y 2
  have e3 : TwoSorted.operatorContour x y 3 = y 3 := contour_right x y 3
  have e4 : TwoSorted.operatorContour x y 4 = y 4 := contour_right x y 4
  change splitStarFn L r (TwoSorted.operatorContour x y) =
    ((c * star c * (L.order : ℂ)) * splitScaleT L r c) *
      splitBentT L hdiag r c (((y 0, y 1), ((y 2, y 3), y 4)))
  rw [splitStarFn_apply L hdiag r hc, e0, e1, e2, e3, e4, splitBentT, splitBent]
  dsimp only
  rw [← mul_assoc, mul_assoc (c * star c * (L.order : ℂ)), mul_inv_cancel₀
    (splitScaleT_ne_zero L hc hW), mul_one]

end Lift


section Passes

/-- The cable over a word does not depend on the alphabet carrying it. -/
theorem wordCableS_eq {n : ℕ} (D : TriangleData n) (Z : Word Unit)
    (tv : Matrix (Index (fun _ : Unit => n) Z) Unit ℂ) (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) :
    ∀ Y : Word Unit, (wordCableS D Z tv Y : Matrix (Index (fun _ : Unit => n) Y × Fin n)
      (Fin n × Index (fun _ : Unit => n) Y) ℂ) = wordCable D PK Y
  | .empty => rfl
  | .letter () => rfl
  | .tensor Y₁ Y₂ => by
    have ih₁ := wordCableS_eq D Z tv PK Y₁
    have ih₂ := wordCableS_eq D Z tv PK Y₂
    ext ⟨⟨y₁, y₂⟩, e'⟩ ⟨e, x₁, x₂⟩
    change ∑ e₁, wordCableS D Z tv Y₁ (y₁, e₁) (e, x₁) * wordCableS D Z tv Y₂ (y₂, e') (e₁, x₂) =
      ∑ e₁, wordCable D PK Y₁ (y₁, e₁) (e, x₁) * wordCable D PK Y₂ (y₂, e') (e₁, x₂)
    rw [ih₁, ih₂]
    rfl

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- **The code passes the bent split star** (Lemma 17.7 for five strands): its passage blocks
lie in the code of the first opening. -/
theorem splitBent_codePasses (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) {r : ℕ} (hr : Odd r) (hrh : r < L.period) {c : ℂ} (hc : c ≠ 0)
    (hW : ∃ a, liftMoment L a r ≠ 0) :
    CodePasses (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt)))
      (X := .empty) (Y := Z5)
      (Matrix.of fun z _ => splitBent (triangleDataOfLift L hdiag) (liftPhi L r c) z) := by
  have : NeZero L.order := ⟨L.order_pos.ne'⟩
  have hstar : ∀ m f, f ∈ (classLibrary L).values m →
      (fun y => star (f y)) ∈ (classLibrary L).values m :=
    fun _ _ hf => classLibrary_star L scale hf
  let tv : Matrix ((Fin L.order × Fin L.order) × ((Fin L.order × Fin L.order) × Fin L.order)) Unit ℂ :=
    Matrix.of fun z _ => splitBentT L hdiag r c z
  obtain ⟨F0⟩ := exists_placed_read_wordState (triangleDataOfLift L hdiag) Z5 tv L.order_pos hstar (unit_mem L) (wire_mem L)
    (copy_mem L) (four_mem L) (splitBentT_placed L hdiag hr hrh hc hW) (wordStateWDiagram (triangleDataOfLift L hdiag) Z5 tv)
  have hcab : (wordCableS (triangleDataOfLift L hdiag) Z5 tv Z5 :
      Matrix (Index (fun _ : Unit => L.order) Z5 × Fin L.order)
        (Fin L.order × Index (fun _ : Unit => L.order) Z5) ℂ) =
      wordCable (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt))) Z5 :=
    wordCableS_eq _ _ _ _ Z5
  have F := F0.congr (by rw [read_wordStateWDiagram, hcab]; rfl :
    rectOf L.order ((wordStateAlphabet (triangleDataOfLift L hdiag) Z5 tv).read'
        (wordStateWDiagram (triangleDataOfLift L hdiag) Z5 tv)) =
      rectOf L.order (X := .letter ()) (Y := .tensor Z5 (.letter ()))
        (Matrix.of (cableW (wordCable (triangleDataOfLift L hdiag)
          (codePK (codeAtomsOf (liftCodeModel L frt))) Z5) (splitBentT L hdiag r c))))
  have fin4 := pullLibrary_finite (M.map ι) L.row_card L.rowSize_pos
    ((ordinaryFRT_map_iff M ι).mpr frt) 4
  have laws := wordCable_laws (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt))) Z5
  have member : cableChannel (wordCable (triangleDataOfLift L hdiag)
      (codePK (codeAtomsOf (liftCodeModel L frt))) Z5) (splitBentT L hdiag r c) ∈
      PlacedAnchoredChannel.expectationFamily (classLibrary L) (RingHom.id ℂ) :=
    z5Channel_mem (n := L.order) (Lib := classLibrary L) hstar
      (c := wordCable (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt))) Z5)
      (t := splitBentT L hdiag r c) laws (splitBentT_norm L hdiag hc hW)
      (splitBentT_sum_ne_zero L hdiag hc hW) F fin4
  have blocks : ∀ a, cableBlock (wordCable (triangleDataOfLift L hdiag)
      (codePK (codeAtomsOf (liftCodeModel L frt))) Z5) (splitBentT L hdiag r c) a ∈
      (codeAtomsOf (liftCodeModel L frt)).code := fun a =>
    cableKraus_mem_code L (liftCodeModel L frt) (Y := Index (fun _ : Unit => L.order) Z5)
      (c := wordCable (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt))) Z5)
      (t := splitBentT L hdiag r c) laws (splitBentT_norm L hdiag hc hW) member a
  have passT := codePasses_state (triangleDataOfLift L hdiag) (codeAtomsOf (liftCodeModel L frt))
    (transpose_mem_code (liftCodeModel L frt)) (Z := Z5) (splitBentT L hdiag r c) blocks
  have e : (Matrix.of fun z (_ : cI (triangleDataOfLift L hdiag)
      (codePK (codeAtomsOf (liftCodeModel L frt))) .empty) =>
      splitBent (triangleDataOfLift L hdiag) (liftPhi L r c) z) =
      splitScaleT L r c • (Matrix.of fun z (_ : cI (triangleDataOfLift L hdiag)
        (codePK (codeAtomsOf (liftCodeModel L frt))) .empty) => splitBentT L hdiag r c z) := by
    ext z u
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, splitBentT]
    rw [← mul_assoc, mul_inv_cancel₀ (splitScaleT_ne_zero L hc hW), one_mul]
  convert passT.smul (splitScaleT L r c) using 1
  exact e

end Passes

end SymPlGH.Evaluation.Ordinary
