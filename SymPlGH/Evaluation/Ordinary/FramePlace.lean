module

public import SymPlGH.Evaluation.Ordinary.FrameExtras
public import SymPlGH.Evaluation.Ordinary.FrameEdgeNet
public import SymPlGH.Evaluation.Ordinary.ClassCodeExtendPlace
public import SymPlGH.Evaluation.Ordinary.ClassStarPlace
public import SymPlGH.Evaluation.Ordinary.ClassFieldPassage
public import SymPlGH.Evaluation.Ordinary.ClassLineChargeLift
public import SymPlGH.Evaluation.Ordinary.ClassEvenLineCharge
public import SymPlGH.Evaluation.Ordinary.ClassCodeOpening

/-!
# The extras of the frame ambient are placed in the class library

Lemma 17.2 (at an all-even boundary the phase is one) and Lemmas 17.7, 17.9 and 17.16, with
Section 43. Every extra of the frame ambient of an ordinary sheet (`FrameExtra`) is zero or a
placed rectangle of the class library (`frameExtra_placedOrZero`):

* the odd extras: the odd field states (`fieldT_placed`), the split tilde (`splitTildePlace`) and the left action
  tilde on `Xᵛ` (`leftActDualTildePlace`);
* the even field state of an even residue is a nonzero multiple of the normalised even line (`evenLineT_placed`), or
  zero when its moments vanish;
* the odd weight in the chart is a nonzero multiple of the normalised odd line (`lineT_placed`), or zero;
* the edge state in the chart and the class product of two odd letters in the chart are nonzero multiples of the plane
  class nets `edgeStarFn` and `selfPairStarFn` read on their contours (`frameEdgePlace`, `frameSelfPairPlace`).

Hence every diagram of the frame alphabet is zero or placed (`frameAlph_placedOrZero`, by
`placedOrZero_read_codeExtend`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- A nonzero multiple of a placed rectangle is placed. -/
def placeSmul {n a b : ℕ} {Lib : OrderedTensorLibrary (Fin n) ℂ} {A : Matrix (Fin b → Fin n) (Fin a → Fin n) ℂ}
    {c : ℂ} (hc : c ≠ 0) (P : PlacedRectangular Lib (RingHom.id ℂ) A) :
    PlacedRectangular Lib (RingHom.id ℂ) (c • A) :=
  unscale (inv_ne_zero hc) (P.congr (by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]))

/-- The rectangular form of a scalar multiple is the scalar multiple of the rectangular form. -/
theorem rectOf_smul (n : ℕ) {X Y : Word Unit} (c : ℂ)
    (A : Matrix (Index (fun _ : Unit => n) Y) (Index (fun _ : Unit => n) X) ℂ) :
    rectOf n (c • A) = c • rectOf n A := rfl

/-! ### Entries of the extras in the chart -/

/-- In class coordinates the frame edge has entry `star (L.core C₁ y₁) * liftPhi y₁ * (star (L.core
    C₂ y₂) * liftPhi y₂) * L.core C₁ C₂`. -/
theorem frameEdge_apply (hdiag : ∀ a, L.core a a = 1) (r₀ : ℕ) (c₀ : ℂ) (C₁ y₁ C₂ y₂ : Fin L.order) :
    ((frameOddChart L hdiag r₀ c₀ ⊗ₖ frameOddChart L hdiag r₀ c₀) * frameEdgeVec L hdiag) ((C₁, y₁), (C₂, y₂)) () =
      star (L.core C₁ y₁) * liftPhi L r₀ c₀ y₁ * (star (L.core C₂ y₂) * liftPhi L r₀ c₀ y₂) * L.core C₁ C₂ := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, frameOddChart, oddIso,
    frameEdgeVec, Matrix.of_apply]
  rw [Finset.sum_eq_single C₁ (fun A _ hA => by simp [Ne.symm hA]) (by simp)]
  rw [Finset.sum_eq_single C₂ (fun B _ hB => by simp [Ne.symm hB]) (by simp)]
  simp [triangleDataOfLift]

/-- In class coordinates the frame self-pair at `C` vanishes unless `C₁ = C₂ = C`, where it is
    `L.core C y₁ * star (liftPhi y₁) * (L.core C y₂ * star (liftPhi y₂))`. -/
theorem frameSelfPair_apply (hdiag : ∀ a, L.core a a = 1) (r₀ : ℕ) (c₀ : ℂ) (C C₁ y₁ C₂ y₂ : Fin L.order) :
    ((classCopy (n := L.order))ᴴ * ((frameOddChart L hdiag r₀ c₀)ᴴ ⊗ₖ (frameOddChart L hdiag r₀ c₀)ᴴ)) C
        ((C₁, y₁), (C₂, y₂)) =
      (if C₁ = C ∧ C₂ = C then 1 else 0) * (L.core C y₁ * star (liftPhi L r₀ c₀ y₁)) *
        (L.core C y₂ * star (liftPhi L r₀ c₀ y₂)) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
    classCopy, frameOddChart, oddIso]
  rw [Finset.sum_eq_single C (fun A _ hA => by simp [hA]) (by simp)]
  rw [Finset.sum_eq_single C (fun B _ hB => by simp [hB]) (by simp)]
  by_cases h1 : C₁ = C
  · by_cases h2 : C₂ = C
    · simp [h1, h2, triangleDataOfLift]
    · simp [h2]
  · simp [h1]

/-- In class coordinates the frame odd weight of degree `r` has entry `star (L.core C y) * liftPhi
    y * liftMoment L C r`. -/
theorem frameOddWeight_apply (hdiag : ∀ a, L.core a a = 1) (r₀ : ℕ) (c₀ : ℂ) (r : ℕ) (C y : Fin L.order) :
    (frameOddChart L hdiag r₀ c₀ * frameMomentVec L r) (C, y) () =
      star (L.core C y) * liftPhi L r₀ c₀ y * liftMoment L C r := by
  simp only [Matrix.mul_apply, frameOddChart, oddIso, frameMomentVec, Matrix.of_apply]
  rw [Finset.sum_eq_single C (fun A _ hA => by simp [Ne.symm hA]) (by simp)]
  simp [triangleDataOfLift]

/-- The field vector of the reference residue through the moments: `φ = c⁻¹ n^{-1/2} V`. -/
theorem liftPhi_eq_fieldV (r₀ : ℕ) (c₀ : ℂ) (y : Fin L.order) :
    liftPhi L r₀ c₀ y = c₀⁻¹ * ((Real.sqrt L.order : ℝ) : ℂ)⁻¹ * fieldV L r₀ y := by
  simp only [liftPhi, fieldV, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-! ### The placements -/

/-- **The edge state in the chart is placed**: a nonzero multiple of the edge net on its contour. -/
def frameEdgePlace (hdiag : ∀ a, L.core a a = 1) {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < L.period) {c₀ : ℂ}
    (hc₀ : c₀ ≠ 0) :
    PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := .tensor pair pair)
        ((frameOddChart L hdiag r₀ c₀ ⊗ₖ frameOddChart L hdiag r₀ c₀) * frameEdgeVec L hdiag)) := by
  have hs : (c₀ * ((Real.sqrt L.order : ℝ) : ℂ)) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero hc₀ (sqrt_order_ne_zero L))
  refine unscale hs ((boundaryPlace (a := 0) (b := 4) (edgeStarFn L r₀) (edgeStar_mem L hdiag hr₀ hrh₀)).congr ?_)
  ext y x
  have e0 : TwoSorted.operatorContour x y 0 = y 0 := contour_right x y 0
  have e1 : TwoSorted.operatorContour x y 1 = y 1 := contour_right x y 1
  have e2 : TwoSorted.operatorContour x y 2 = y 2 := contour_right x y 2
  have e3 : TwoSorted.operatorContour x y 3 = y 3 := contour_right x y 3
  change edgeStarFn L r₀ (TwoSorted.operatorContour x y) =
    (c₀ * ((Real.sqrt L.order : ℝ) : ℂ)) ^ 2 *
      ((frameOddChart L hdiag r₀ c₀ ⊗ₖ frameOddChart L hdiag r₀ c₀) * frameEdgeVec L hdiag) ((y 0, y 1), (y 2, y 3)) ()
  rw [frameEdge_apply, edgeStarFn, e0, e1, e2, e3, liftPhi_eq_fieldV, liftPhi_eq_fieldV]
  have hn := sqrt_order_ne_zero L
  simp only [fieldV]
  field_simp

/-- **The class product of two odd letters in the chart is placed**: a nonzero multiple of the self-pair net on its
contour. -/
def frameSelfPairPlace (hdiag : ∀ a, L.core a a = 1) {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < L.period) {c₀ : ℂ}
    (hc₀ : c₀ ≠ 0) :
    PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .tensor pair pair) (Y := .letter ())
        ((classCopy (n := L.order))ᴴ * ((frameOddChart L hdiag r₀ c₀)ᴴ ⊗ₖ (frameOddChart L hdiag r₀ c₀)ᴴ))) := by
  have hs : (star c₀ * ((Real.sqrt L.order : ℝ) : ℂ)) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (star_ne_zero.mpr hc₀) (sqrt_order_ne_zero L))
  refine unscale hs ((boundaryPlace (a := 4) (b := 1) (selfPairStarFn L r₀)
    (selfPairStar_mem L hdiag hr₀ hrh₀)).congr ?_)
  ext y x
  have e0 : TwoSorted.operatorContour x y 0 = x 3 := contour_left x y 0
  have e1 : TwoSorted.operatorContour x y 1 = x 2 := contour_left x y 1
  have e2 : TwoSorted.operatorContour x y 2 = x 1 := contour_left x y 2
  have e3 : TwoSorted.operatorContour x y 3 = x 0 := contour_left x y 3
  have e4 : TwoSorted.operatorContour x y 4 = y 0 := contour_right x y 0
  change selfPairStarFn L r₀ (TwoSorted.operatorContour x y) =
    (star c₀ * ((Real.sqrt L.order : ℝ) : ℂ)) ^ 2 *
      ((classCopy (n := L.order))ᴴ * ((frameOddChart L hdiag r₀ c₀)ᴴ ⊗ₖ (frameOddChart L hdiag r₀ c₀)ᴴ)) (y 0)
        ((x 0, x 1), (x 2, x 3))
  rw [frameSelfPair_apply, selfPairStarFn, e0, e1, e2, e3, e4, liftPhi_eq_fieldV, liftPhi_eq_fieldV]
  have hn := sqrt_order_ne_zero L
  have hsr : star (((Real.sqrt L.order : ℝ) : ℂ)) = ((Real.sqrt L.order : ℝ) : ℂ) := Complex.conj_ofReal _
  by_cases h1 : x 0 = y 0
  · by_cases h2 : x 2 = y 0
    · have hc : x 2 = y 0 ∧ x 0 = y 0 := ⟨h2, h1⟩
      have hc' : x 0 = y 0 ∧ x 2 = y 0 := ⟨h1, h2⟩
      rw [ite_eq_left hc, ite_eq_left hc']
      have hsc : star c₀ ≠ 0 := star_ne_zero.mpr hc₀
      simp only [fieldV, star_mul', star_inv₀, hsr, star_sum, star_star]
      field_simp
    · have hc : ¬ (x 2 = y 0 ∧ x 0 = y 0) := fun h => h2 h.1
      have hc' : ¬ (x 0 = y 0 ∧ x 2 = y 0) := fun h => h2 h.2
      rw [ite_eq_right hc, ite_eq_right hc']
      ring
  · have hc : ¬ (x 2 = y 0 ∧ x 0 = y 0) := fun h => h1 h.2
    have hc' : ¬ (x 0 = y 0 ∧ x 2 = y 0) := fun h => h1 h.1
    rw [ite_eq_right hc, ite_eq_right hc']
    ring

/-- **The even field state of an even residue is zero or placed.** -/
theorem frameEvenWeight_placedOrZero (hdiag : ∀ a, L.core a a = 1) {r : ℕ} (hr : Even r) (h2 : 2 ≤ r) :
    frameMomentVec L r = 0 ∨ Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := .letter ()) (frameMomentVec L r))) := by
  by_cases hW : ∃ a, liftMoment L a r ≠ 0
  · right
    obtain ⟨P⟩ := evenLineT_placed L hdiag hr (by omega) hW
    have hpos := evenLineNorm_pos L hW
    have hs : ((Real.sqrt (evenLineNorm L r) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
    refine ⟨(placeSmul hs P).congr ?_⟩
    rw [← rectOf_smul]
    congr 1
    ext C u
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, evenLineT, frameMomentVec]
    rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  · left
    push Not at hW
    ext C u
    simp [frameMomentVec, hW C]

/-- **The odd weight in the chart is zero or placed.** -/
theorem frameOddWeight_placedOrZero (hdiag : ∀ a, L.core a a = 1) {r₀ r : ℕ} (hr₀ : Odd r₀) (hr : Odd r)
    (hrh₀ : r₀ < L.period) (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0) {c₀ : ℂ} (hc₀ : c₀ ≠ 0) :
    frameOddChart L hdiag r₀ c₀ * frameMomentVec L r = 0 ∨
      Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
        (rectOf L.order (X := .empty) (Y := pair) (frameOddChart L hdiag r₀ c₀ * frameMomentVec L r))) := by
  by_cases hW : ∃ a, liftMoment L a r ≠ 0
  · right
    obtain ⟨P⟩ := lineT_placed L hdiag hr₀ hr hrh₀ hW₀ hW
    have hpos := lineNorm_pos L hW₀ hW
    have hl : ((Real.sqrt (lineNorm L r₀ r) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
    have hn := sqrt_order_ne_zero L
    have hκ : c₀⁻¹ * ((Real.sqrt L.order : ℝ) : ℂ)⁻¹ * ((Real.sqrt (lineNorm L r₀ r) : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (inv_ne_zero hc₀) (inv_ne_zero hn)) hl
    refine ⟨(placeSmul hκ P).congr ?_⟩
    rw [← rectOf_smul]
    congr 1
    ext ⟨C, y⟩ u
    rw [Matrix.smul_apply, frameOddWeight_apply]
    simp only [Matrix.of_apply, smul_eq_mul, lineT, lineG, liftPhi_eq_fieldV]
    field_simp
  · left
    push Not at hW
    have h0 : frameMomentVec L r = 0 := by
      ext C u
      simp [frameMomentVec, hW C]
    rw [h0, Matrix.mul_zero]

/-- **Every extra of the frame ambient is zero or a placed rectangle of the class library**, for a reference odd
residue `r₀ < h` with a nonzero moment and a nonzero normalisation `c₀`. -/
theorem frameExtra_placedOrZero (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) (frt : OrdinaryFRT M)
    {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < L.period) {c₀ : ℂ} (hc₀ : c₀ ≠ 0) (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0)
    {X Y : Word Unit} (g : FrameExtra L X Y) :
    frameExtraMat L hdiag frt r₀ c₀ g = 0 ∨
      Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
        (rectOf L.order (frameExtraMat L hdiag frt r₀ c₀ g))) := by
  cases g with
  | odd g =>
    right
    cases g with
    | field r hr hrh hW => exact fieldT_placed L hdiag hr hrh hW
    | split => exact ⟨splitTildePlace L hdiag hr₀ hrh₀ hc₀⟩
    | leftAct => exact ⟨leftActDualTildePlace L hdiag scale hr₀ hrh₀ hc₀⟩
  | evenWeight r hr h2 hrh => exact frameEvenWeight_placedOrZero L hdiag hr h2
  | oddWeight r hr hrh => exact frameOddWeight_placedOrZero L hdiag hr₀ hr hrh₀ hW₀ hc₀
  | selfPair => exact Or.inr ⟨frameSelfPairPlace L hdiag hr₀ hrh₀ hc₀⟩
  | edge => exact Or.inr ⟨frameEdgePlace L hdiag hr₀ hrh₀ hc₀⟩

/-- **Every diagram of the frame alphabet is zero or a placed rectangle of the class library** Lemma 17.2. -/
theorem frameAlph_placedOrZero (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) (frt : OrdinaryFRT M)
    {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < L.period) {c₀ : ℂ} (hc₀ : c₀ ≠ 0) (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0)
    {X Y : Word Unit} (d : Diagram (frameAlph L hdiag frt r₀ c₀).Gen X Y) :
    (frameAlph L hdiag frt r₀ c₀).read' d = 0 ∨
      Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
        (rectOf L.order ((frameAlph L hdiag frt r₀ c₀).read' d))) :=
  placedOrZero_read_codeExtend (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt)))
    L.order_pos (fun _ _ hf => classLibrary_star L scale hf) (unit_mem L) (wire_mem L) (copy_mem L) (four_mem L)
    (code_pk_place L (liftCodeModel L frt))
    (fun e => frameExtra_placedOrZero L hdiag scale frt hr₀ hrh₀ hc₀ hW₀ e) d

end SymPlGH.Evaluation.Ordinary
