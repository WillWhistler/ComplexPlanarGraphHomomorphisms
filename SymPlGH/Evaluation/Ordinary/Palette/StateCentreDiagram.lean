module

public import SymPlGH.Evaluation.Symmetric.CentreCopyPoints
public import SymPlGH.Evaluation.Symmetric.CentreUnitNorm
public import SymPlGH.Evaluation.Symmetric.ReadingDiagram
public import SymPlGH.Evaluation.Symmetric.ReadingTensorPoints
public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreCode
public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreTags
public import SymPlGH.Algebra.SuperStar.SwapSeparability

/-!
# The centre projection of the strand on orthonormal points of its neutral part

See Lemma 17.19. Let a reading of the palette with field lines on states carry orthonormal points `u_n` of the
strand such that the vacuum pin reads as `c Π` for the projection `Π = Σ u_n^† u_n` onto their span, the read product
has coordinates `M` on the points, the read crossing of the strand with itself exchanges the factors of the tensor
points of the `u_n`, and the read unit has coordinates `e`. Then on the tensor points the diagram of the product of the
neutral part reads as `c³` times the coordinates of `M` (`mulN_tensorPoint`), its adjoint as `c³ M^*`
(`mulN_adjoint_point`), the crossing as `c⁴` times the flip (`crossN_tensorPoint`), the cup as `c³` times the cup
coordinates `C = M^* e` (`cupN_unit`), and, when `C^* C = 1`, the curl as `c^10` (`curlN_point`). So the centre
diagram reads as `c^20 M c M^*` on the points (`pzDiag_point`) and is supported on `Π` (`pzDiag_support`).

As properties of the points (`PointsOrth`, `PinScales`, `MulCoords`, `UnitCoords`, `CrossFlips`) these give the centre
projection on the points (`statePZ_point_of`) and its support (`statePZ_support_of`). For the coordinate algebra of
`s M` and `s⁻¹ e`, with blocks of one dimension `D` and `pzScale c^20 = s s̄`, the centre projection is the sum of the
projections onto the normalized block points (`statePZ_eq_centreSum`), which it fixes (`statePZ_fix_centre`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open OpenedPoints (tensorPt)
open scoped Matrix

universe u v

section Generic

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q} {V : Q} {k : ℕ}
  (u : Fin k → (𝟙_ Q ⟶ V))

/-- Scalars pass out of a tensor of two maps. -/
theorem tensorHom_smul_smul' {X Y X' Y' : Q} (a b : ℂ) (f : X ⟶ Y) (g : X' ⟶ Y') :
    (a • f) ⊗ₘ (b • g) = (a * b) • (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]

/-- **A point followed by the projection onto the span of orthonormal points** is the point with its pairings as
coordinates. -/
theorem comp_pointsProj_eq (w : 𝟙_ Q ⟶ V) (x : Fin k → ℂ) (hx : ∀ n, w ≫ d.adjoint (u n) = x n • 𝟙 _) :
    w ≫ pointsProj d u = coordPt u x := by
  rw [pointsProj, Preadditive.comp_sum, coordPt_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Category.assoc, hx, Linear.smul_comp, Category.id_comp]

variable {u} (horth : ∀ i j, u j ≫ d.adjoint (u i) = if i = j then 𝟙 _ else 0)
include horth

/-- **A point followed by the adjoint of a point with coordinates** is the conjugate coordinate. -/
theorem point_comp_adjoint_coordPt (x : Fin k → ℂ) (m : Fin k) :
    u m ≫ d.adjoint (coordPt u x) = star (x m) • 𝟙 _ := by
  have h := congrArg d.adjoint (coordPt_comp_adjoint horth x m)
  rw [d.adjoint_comp, d.adjoint_adjoint, map_smulₛₗ, d.adjoint_id] at h
  exact h

end Generic

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))
local notation "Gx" => recordGenMapX P words 0

variable {Q : Type u} {instC : Category.{v} Q} {instP : Preadditive Q} {instL : Linear ℂ Q}
  {instM : MonoidalCategory Q} [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words)) {k : ℕ}
  (u : Fin k → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))))

section Points

variable {u} (horth : ∀ i j, u j ≫ d.adjoint (u i) = if i = j then 𝟙 _ else 0)

omit horth in
/-- **The left unitor diagram is unitary on points**: its adjoint inserts the unit factor. -/
theorem unitL_adjoint_point (X : Word (PLetter L.period)) (p : 𝟙_ Q ⟶ R.w X) :
    p ≫ d.adjoint (R.diag Gx (.unitL X)) = R.tensorPoint R.e₀.inv p := by
  have hu : R.diag Gx (.unitL X) ≫ d.adjoint (R.diag Gx (.unitL X)) = 𝟙 _ := by
    change ((R.e .empty X).hom ≫ (R.e₀.hom ▷ R.w X) ≫ (λ_ (R.w X)).hom) ≫
      d.adjoint ((R.e .empty X).hom ≫ (R.e₀.hom ▷ R.w X) ≫ (λ_ (R.w X)).hom) = 𝟙 _
    rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_leftUnitor, d.adjoint_whiskerRight, R.e_unitary, R.e₀_unitary]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
      Category.id_comp, Iso.hom_inv_id]
  calc p ≫ d.adjoint (R.diag Gx (.unitL X))
      = (R.tensorPoint R.e₀.inv p ≫ R.diag Gx (.unitL X)) ≫ d.adjoint (R.diag Gx (.unitL X)) := by
        rw [GeneratedReading.tensorPoint_diag_unitL]
    _ = R.tensorPoint R.e₀.inv p := by rw [Category.assoc, hu, Category.comp_id]

omit horth in
/-- **The tensor point of a sum is the sum of the tensor points.** -/
theorem tensorPoint_sum_left {X Y : Word (PLetter L.period)} {κ : Type*} (s : Finset κ) (f : κ → (𝟙_ Q ⟶ R.w X))
    (q : 𝟙_ Q ⟶ R.w Y) : R.tensorPoint (∑ i ∈ s, f i) q = ∑ i ∈ s, R.tensorPoint (f i) q := by
  unfold GeneratedReading.tensorPoint
  rw [OpenedPoints.tensorPt_sum_left, Preadditive.sum_comp]

include horth

/-- **Tensor points of orthonormal points are orthonormal.** -/
theorem tensorPoint_comp_adjoint_tensorPoint (a b a' b' : Fin k) :
    R.tensorPoint (u a) (u b) ≫ d.adjoint (R.tensorPoint (u a') (u b')) = if a' = a ∧ b' = b then 𝟙 _ else 0 := by
  rw [GeneratedReading.tensorPoint_comp_adjoint, tensorPt_comp_adjoint_point horth]

variable {c : ℂ} (hpin : R.diag (recordGenMapX P words 0) vacPinDiag = c • pointsProj d u)
include hpin

/-- **The vacuum pin scales the points.** -/
theorem vacPin_point (n : Fin k) : u n ≫ R.diag Gx vacPinDiag = c • u n := by
  rw [hpin, Linear.comp_smul, point_comp_pointsProj horth n]

/-- **The tensor square of the vacuum pin scales the tensor points.** -/
theorem vacPin₂_tensorPoint (a b : Fin k) :
    R.tensorPoint (u a) (u b) ≫ R.diag Gx (.tensor vacPinDiag vacPinDiag) = (c * c) • R.tensorPoint (u a) (u b) := by
  rw [GeneratedReading.tensorPoint_diag_tensor, vacPin_point R horth hpin, vacPin_point R horth hpin,
    GeneratedReading.tensorPoint_smul_left, GeneratedReading.tensorPoint_smul_right, smul_smul]

omit horth in
/-- **The tensor square of the vacuum pin is `c²` times the projection onto the tensor points.** -/
theorem vacPin₂_eq :
    R.diag Gx (.tensor vacPinDiag vacPinDiag) =
      (c * c) • ∑ p : Fin k × Fin k, d.adjoint (R.tensorPoint (u p.1) (u p.2)) ≫ R.tensorPoint (u p.1) (u p.2) := by
  change (R.e αA αA).hom ≫ (R.diag Gx vacPinDiag ⊗ₘ R.diag Gx vacPinDiag) ≫ (R.e αA αA).inv = _
  rw [hpin, tensorHom_smul_smul', Linear.smul_comp, Linear.comp_smul, pointsProj_tensor, Preadditive.sum_comp,
    Preadditive.comp_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [GeneratedReading.adjoint_tensorPoint_comp]

variable (Mp : Matrix (Fin k) (Fin k × Fin k) ℂ)
  (hmul : ∀ a b n, R.tensorPoint (u a) (u b) ≫ R.G (stateMulA P words) ≫ d.adjoint (u n) = Mp n (a, b) • 𝟙 _)
include hmul

/-- **The product of the neutral part on tensor points** is `c³` times the coordinates of the read product. -/
theorem mulN_tensorPoint (a b : Fin k) :
    R.tensorPoint (u a) (u b) ≫ R.diag Gx mulNDiag = (c * c * c) • coordPt u (fun n => Mp n (a, b)) := by
  have h2 : R.tensorPoint (u a) (u b) ≫ R.G (stateMulA P words) ≫ R.diag Gx vacPinDiag =
      c • coordPt u (fun n => Mp n (a, b)) := by
    rw [hpin, Linear.comp_smul, Linear.comp_smul, ← Category.assoc]
    congr 1
    exact comp_pointsProj_eq u _ _ fun n => by rw [Category.assoc]; exact hmul a b n
  change R.tensorPoint (u a) (u b) ≫ (R.diag Gx (.tensor vacPinDiag vacPinDiag) ≫
    (R.G (stateMulA P words) ≫ R.diag Gx vacPinDiag)) = _
  rw [← Category.assoc, vacPin₂_tensorPoint R horth hpin, Linear.smul_comp, h2, smul_smul]

/-- **The product of the neutral part is `c³` times the sum over the tensor points of their images.** -/
theorem mulN_eq :
    R.diag Gx mulNDiag = (c * c * c) • ∑ p : Fin k × Fin k,
      d.adjoint (R.tensorPoint (u p.1) (u p.2)) ≫ coordPt u (fun n => Mp n p) := by
  have h2 : ∀ a b, R.tensorPoint (u a) (u b) ≫ R.G (stateMulA P words) ≫ R.diag Gx vacPinDiag =
      c • coordPt u (fun n => Mp n (a, b)) := fun a b => by
    rw [hpin, Linear.comp_smul, Linear.comp_smul, ← Category.assoc]
    congr 1
    exact comp_pointsProj_eq u _ _ fun n => by rw [Category.assoc]; exact hmul a b n
  change R.diag Gx (.tensor vacPinDiag vacPinDiag) ≫ (R.G (stateMulA P words) ≫ R.diag Gx vacPinDiag) = _
  rw [vacPin₂_eq R hpin, Linear.smul_comp, Preadditive.sum_comp, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Category.assoc, h2, Linear.comp_smul, smul_smul]

variable (hc : star c = c)
include hc

/-- **The adjoint product of the neutral part on points** is `c³` times the conjugate coordinates. -/
theorem mulN_adjoint_point (m : Fin k) :
    u m ≫ d.adjoint (R.diag Gx mulNDiag) =
      (c * c * c) • ∑ p : Fin k × Fin k, star (Mp m p) • R.tensorPoint (u p.1) (u p.2) := by
  rw [mulN_eq R horth hpin Mp hmul, map_smulₛₗ, map_sum, Linear.comp_smul, Preadditive.comp_sum]
  have hc3 : (starRingEnd ℂ) (c * c * c) = c * c * c := by
    rw [starRingEnd_apply, star_mul', star_mul', hc]
  rw [hc3]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [d.adjoint_comp, d.adjoint_adjoint, ← Category.assoc, point_comp_adjoint_coordPt horth, Linear.smul_comp,
    Category.id_comp]

variable (ev : Fin k → ℂ) (hunit : ∀ n, R.e₀.inv ≫ R.G (stateUnitA P words) ≫ d.adjoint (u n) = ev n • 𝟙 _)
include hunit

/-- **The cup of the neutral part** is `c³` times the cup coordinates `C = M^* e` on the tensor points. -/
theorem cupN_unit :
    R.e₀.inv ≫ R.diag Gx cupNDiag =
      (c * c * c) • ∑ p : Fin k × Fin k, cupCoord Mp ev p.1 p.2 • R.tensorPoint (u p.1) (u p.2) := by
  change R.e₀.inv ≫ (R.G (stateUnitA P words) ≫ d.adjoint (R.diag Gx mulNDiag)) = _
  rw [mulN_eq R horth hpin Mp hmul, map_smulₛₗ, map_sum, Linear.comp_smul, Linear.comp_smul,
    Preadditive.comp_sum, Preadditive.comp_sum]
  have hc3 : (starRingEnd ℂ) (c * c * c) = c * c * c := by
    rw [starRingEnd_apply, star_mul', star_mul', hc]
  rw [hc3]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [d.adjoint_comp, d.adjoint_adjoint, coordPt_apply, map_sum, Preadditive.sum_comp]
  simp only [Preadditive.comp_sum]
  rw [cupCoord, Matrix.of_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smulₛₗ, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, ← Category.assoc, ← Category.assoc,
    Category.assoc R.e₀.inv, hunit, Linear.smul_comp, Category.id_comp, smul_smul, starRingEnd_apply, mul_comm]

/-- **The adjoint cup of the neutral part on tensor points** is `c³` times the conjugate cup coordinate. -/
theorem cupN_adjoint_tensorPoint (a m : Fin k) :
    R.tensorPoint (u a) (u m) ≫ d.adjoint (R.diag Gx cupNDiag) =
      (c * c * c * star (cupCoord Mp ev a m)) • R.e₀.inv := by
  have hcup : R.diag Gx cupNDiag = R.e₀.hom ≫ ((c * c * c) • ∑ p : Fin k × Fin k,
      cupCoord Mp ev p.1 p.2 • R.tensorPoint (u p.1) (u p.2)) := by
    rw [← cupN_unit R horth hpin Mp hmul hc ev hunit, Iso.hom_inv_id_assoc]
  have hc3 : (starRingEnd ℂ) (c * c * c) = c * c * c := by
    rw [starRingEnd_apply, star_mul', star_mul', hc]
  rw [hcup, d.adjoint_comp, R.e₀_unitary, map_smulₛₗ, hc3, map_sum, Linear.smul_comp, Linear.comp_smul,
    Preadditive.sum_comp, Preadditive.comp_sum, Finset.sum_eq_single (a, m)]
  · rw [map_smulₛₗ, Linear.smul_comp, Linear.comp_smul, ← Category.assoc,
      tensorPoint_comp_adjoint_tensorPoint R horth, ite_eq_left ⟨rfl, rfl⟩, Category.id_comp, smul_smul,
      starRingEnd_apply]
  · intro p _ hp
    rw [map_smulₛₗ, Linear.smul_comp, Linear.comp_smul, ← Category.assoc,
      tensorPoint_comp_adjoint_tensorPoint R horth, ite_eq_right (fun h => hp (Prod.ext h.1 h.2)), Limits.zero_comp,
      smul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

variable (hcross : ∀ a b, R.tensorPoint (u a) (u b) ≫
    R.G (stateLetterCross P words (some CompiledLetter.even) (some CompiledLetter.even)) =
      R.tensorPoint (u b) (u a))
include hcross

omit hmul hc hunit in
/-- **The crossing of the neutral part on tensor points** is `c⁴` times the flip. -/
theorem crossN_tensorPoint (a b : Fin k) :
    R.tensorPoint (u a) (u b) ≫ R.diag Gx crossNDiag = (c * c * (c * c)) • R.tensorPoint (u b) (u a) := by
  change R.tensorPoint (u a) (u b) ≫ (R.diag Gx (.tensor vacPinDiag vacPinDiag) ≫
    (R.G (stateLetterCross P words (some CompiledLetter.even) (some CompiledLetter.even)) ≫
      R.diag Gx (.tensor vacPinDiag vacPinDiag))) = _
  rw [← Category.assoc, vacPin₂_tensorPoint R horth hpin, Linear.smul_comp, ← Category.assoc, hcross,
    vacPin₂_tensorPoint R horth hpin, smul_smul]

/-- **One term of the curl of the neutral part**: the tensor point `(u_a ⊗ u_b) ⊗ u_m` regrouped, crossed and capped
is `c⁷` times the conjugate cup coordinate `C(a, m)` times `u_b`. -/
theorem curl_term (a b m : Fin k) :
    R.tensorPoint (R.tensorPoint (u a) (u b)) (u m) ≫ (R.diag Gx (.assoc αA αA αA) ≫
      (R.diag Gx (.tensor (.id αA) crossNDiag) ≫ (R.diag Gx (.adjoint (.assoc αA αA αA)) ≫
        (R.diag Gx (.tensor (.adjoint cupNDiag) (.id αA)) ≫ R.diag Gx (.unitL αA))))) =
      (c * c * (c * c) * (c * c * c * star (cupCoord Mp ev a m))) • u b := by
  rw [← Category.assoc, GeneratedReading.tensorPoint_diag_assoc, ← Category.assoc,
    GeneratedReading.tensorPoint_diag_tensor, crossN_tensorPoint R horth hpin hcross]
  change R.tensorPoint (u a ≫ 𝟙 _) _ ≫ _ = _
  rw [Category.comp_id, GeneratedReading.tensorPoint_smul_right, Linear.smul_comp, ← Category.assoc,
    GeneratedReading.tensorPoint_diag_assoc_adjoint, ← Category.assoc, GeneratedReading.tensorPoint_diag_tensor]
  change (c * c * (c * c)) • (R.tensorPoint (R.tensorPoint (u a) (u m) ≫ d.adjoint (R.diag Gx cupNDiag))
    (u b ≫ 𝟙 _) ≫ R.diag Gx (.unitL αA)) = _
  rw [Category.comp_id, cupN_adjoint_tensorPoint R horth hpin Mp hmul hc ev hunit,
    GeneratedReading.tensorPoint_smul_left, Linear.smul_comp, GeneratedReading.tensorPoint_diag_unitL, smul_smul]

variable (hC : (cupCoord Mp ev)ᴴ * cupCoord Mp ev = 1)
include hC

/-- **The curl of the neutral part** is `c^10` on the points when the cup coordinates are unitary. -/
theorem curlN_point (m : Fin k) : u m ≫ R.diag Gx curlNDiag = (c ^ 10) • u m := by
  change u m ≫ (d.adjoint (R.diag Gx (.unitL αA)) ≫ (R.diag Gx (.tensor cupNDiag (.id αA)) ≫
    (R.diag Gx (.assoc αA αA αA) ≫ (R.diag Gx (.tensor (.id αA) crossNDiag) ≫
      (R.diag Gx (.adjoint (.assoc αA αA αA)) ≫ (R.diag Gx (.tensor (.adjoint cupNDiag) (.id αA)) ≫
        R.diag Gx (.unitL αA))))))) = _
  rw [← Category.assoc, unitL_adjoint_point, ← Category.assoc, GeneratedReading.tensorPoint_diag_tensor,
    GeneratedReading.diag_id, Category.comp_id, cupN_unit R horth hpin Mp hmul hc ev hunit,
    GeneratedReading.tensorPoint_smul_left, Linear.smul_comp, tensorPoint_sum_left, Preadditive.sum_comp]
  have hterm : ∀ p : Fin k × Fin k, R.tensorPoint (cupCoord Mp ev p.1 p.2 • R.tensorPoint (u p.1) (u p.2)) (u m) ≫
      (R.diag Gx (.assoc αA αA αA) ≫ (R.diag Gx (.tensor (.id αA) crossNDiag) ≫
        (R.diag Gx (.adjoint (.assoc αA αA αA)) ≫ (R.diag Gx (.tensor (.adjoint cupNDiag) (.id αA)) ≫
          R.diag Gx (.unitL αA))))) =
      (cupCoord Mp ev p.1 p.2 * (c * c * (c * c) * (c * c * c * star (cupCoord Mp ev p.1 m)))) • u p.2 := by
    intro p
    rw [GeneratedReading.tensorPoint_smul_left, Linear.smul_comp,
      curl_term R horth hpin Mp hmul hc ev hunit hcross p.1 p.2 m, smul_smul]
  rw [Finset.sum_congr rfl fun p _ => hterm p, Fintype.sum_prod_type]
  have hδ : ∀ b, ∑ a, cupCoord Mp ev a b * star (cupCoord Mp ev a m) = if m = b then 1 else 0 := by
    intro b
    have h := congrFun (congrFun hC m) b
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← h]
    exact Finset.sum_congr rfl fun a _ => by rw [Matrix.conjTranspose_apply, mul_comm]
  have hsum : ∑ a, ∑ b, (cupCoord Mp ev a b * (c * c * (c * c) * (c * c * c * star (cupCoord Mp ev a m)))) • u b =
      ∑ b, ((c * c * (c * c) * (c * c * c)) * ∑ a, cupCoord Mp ev a b * star (cupCoord Mp ev a m)) • u b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    ring
  rw [hsum]
  simp_rw [hδ]
  rw [Finset.sum_eq_single m (fun b _ hb => by rw [ite_eq_right (Ne.symm hb), mul_zero, zero_smul])
    (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, mul_one, smul_smul]
  first | refine congrArg (fun t => t • _) ?_ | congr 1
  ring

/-- **The centre diagram on the points** is `c^20` times the coordinates of `M c M^*`. -/
theorem pzDiag_point (m : Fin k) :
    u m ≫ R.diag Gx pzDiag = (c ^ 20) • coordPt u (fun n =>
      (Mp * OrderedCoordinateMatrix.ofEquiv (Equiv.prodComm (Fin k) (Fin k)) * Mpᴴ) n m) := by
  change u m ≫ (d.adjoint (R.diag Gx mulNDiag) ≫ (R.diag Gx (.tensor curlNDiag (.id αA)) ≫
    (R.diag Gx crossNDiag ≫ R.diag Gx mulNDiag))) = _
  rw [← Category.assoc, mulN_adjoint_point R horth hpin Mp hmul hc, Linear.smul_comp, Preadditive.sum_comp]
  have hterm : ∀ p : Fin k × Fin k, (star (Mp m p) • R.tensorPoint (u p.1) (u p.2)) ≫
      (R.diag Gx (.tensor curlNDiag (.id αA)) ≫ (R.diag Gx crossNDiag ≫ R.diag Gx mulNDiag)) =
      coordPt u ((star (Mp m p) * c ^ 17) • fun n => Mp n (p.2, p.1)) := by
    intro p
    rw [Linear.smul_comp, ← Category.assoc, GeneratedReading.tensorPoint_diag_tensor,
      curlN_point R horth hpin Mp hmul hc ev hunit hcross hC, GeneratedReading.diag_id, Category.comp_id,
      GeneratedReading.tensorPoint_smul_left, Linear.smul_comp, ← Category.assoc,
      crossN_tensorPoint R horth hpin hcross, Linear.smul_comp, mulN_tensorPoint R horth hpin Mp hmul, map_smul,
      smul_smul, smul_smul, smul_smul]
    first | refine congrArg (fun t => t • _) ?_ | congr 1
    ring
  rw [Finset.sum_congr rfl fun p _ => hterm p, ← map_sum, ← map_smul, ← map_smul]
  refine congrArg _ ?_
  funext n
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_eq_single p.swap]
  · have hs : OrderedCoordinateMatrix.ofEquiv (Equiv.prodComm (Fin k) (Fin k)) p.swap p = 1 := by
      simp [OrderedCoordinateMatrix.ofEquiv]
    rw [hs, mul_one, show p.swap = (p.2, p.1) from rfl]
    ring
  · intro r _ hr
    have hs : OrderedCoordinateMatrix.ofEquiv (Equiv.prodComm (Fin k) (Fin k)) r p = 0 := by
      simp [OrderedCoordinateMatrix.ofEquiv, hr]
    rw [hs, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit hmul hunit hcross hC in
/-- **The centre diagram is supported on the span of the points**: it begins with the adjoint product of the neutral
part, which ends with the vacuum pin. -/
theorem pzDiag_support : pointsProj d u ≫ R.diag Gx pzDiag = R.diag Gx pzDiag := by
  have h : pointsProj d u ≫ d.adjoint (R.diag Gx mulNDiag) = d.adjoint (R.diag Gx mulNDiag) := by
    change pointsProj d u ≫ d.adjoint (R.diag Gx (.tensor vacPinDiag vacPinDiag) ≫
      (R.G (stateMulA P words) ≫ R.diag Gx vacPinDiag)) = d.adjoint (R.diag Gx (.tensor vacPinDiag vacPinDiag) ≫
      (R.G (stateMulA P words) ≫ R.diag Gx vacPinDiag))
    rw [hpin, d.adjoint_comp, d.adjoint_comp, map_smulₛₗ, pointsProj_adjoint, starRingEnd_apply, hc,
      Linear.smul_comp, Linear.smul_comp, Linear.comp_smul, ← Category.assoc, ← Category.assoc,
      pointsProj_idem horth]
  change pointsProj d u ≫ (d.adjoint (R.diag Gx mulNDiag) ≫ (R.diag Gx (.tensor curlNDiag (.id αA)) ≫
    (R.diag Gx crossNDiag ≫ R.diag Gx mulNDiag))) = d.adjoint (R.diag Gx mulNDiag) ≫
      (R.diag Gx (.tensor curlNDiag (.id αA)) ≫ (R.diag Gx crossNDiag ≫ R.diag Gx mulNDiag))
  rw [← Category.assoc, h]

end Points

/-- **The reading of the centre projection** is its normalization times the reading of the centre diagram. -/
theorem statePZ_read : R.G (statePZ P words) = pzScale P • R.diag Gx pzDiag := by
  unfold statePZ
  rw [R.G_smul]
  exact congrArg (pzScale P • ·) (GeneratedReading.G_read' R (recordGenMapX P words 0) pzDiag)


/-- **The vacuum pin reads as the pin of the grade reader at the read vacuum.** -/
theorem diag_vacPin :
    R.diag Gx vacPinDiag = pin d (R.G (stateReadA P words) ≫ (R.e (.letter none) αA).hom)
      (R.e₀.inv ≫ R.G (stateCodeVacuum P words)) := by
  change R.G (stateReadA P words) ≫ (((R.e (.letter none) αA).hom ≫
    (d.adjoint (R.G (stateCodeVacuum P words)) ⊗ₘ 𝟙 (R.w αA)) ≫ (R.e .empty αA).inv) ≫
      ((R.e .empty αA).hom ≫ (R.e₀.hom ▷ R.w αA) ≫ (λ_ (R.w αA)).hom)) = _
  rw [pin, d.adjoint_comp, R.adjoint_e₀_inv, comp_whiskerRight, tensorHom_id]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- **Maps supported on the span of orthonormal points agree when they agree on the points.** -/
theorem eq_of_points {V W : Q} {k : ℕ} {u : Fin k → (𝟙_ Q ⟶ V)} {f g : V ⟶ W}
    (hf : pointsProj d u ≫ f = f) (hg : pointsProj d u ≫ g = g) (h : ∀ m, u m ≫ f = u m ≫ g) : f = g := by
  rw [← hf, ← hg, pointsProj, Preadditive.sum_comp, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun m _ => by rw [Category.assoc, Category.assoc, h m]

section CentrePoints

open Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra

variable {Q : Type u} {instC : Category.{v} Q} {instP : Preadditive Q} {instL : Linear ℂ Q}
  {instM : MonoidalCategory Q} [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {V : Q} (A : FinSuperStarAlgebra) (hsp : A.m * A.mᴴ = 1) {u : Fin A.N → (𝟙_ Q ⟶ V)}
  (horth : ∀ i j, u j ≫ d.adjoint (u i) = if i = j then 𝟙 _ else 0) (Z : A.EvenBlocks) {Dk : ℕ}
  (hk : ∀ l, Z.k l = Dk)
include hsp horth hk

/-- **The normalized block points are orthonormal** (Lemma 17.19). -/
theorem centrePt_orth (i j : Fin Z.r) :
    centrePt u (Z.z j) Dk ≫ d.adjoint (centrePt u (Z.z i) Dk) = if i = j then 𝟙 _ else 0 := by
  have hcstar : star (((Real.sqrt Dk : ℝ) : ℂ)⁻¹) = ((Real.sqrt Dk : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hD : ∀ l : Fin Z.r, Dk ≠ 0 := fun l => by
    have := Z.k_pos hsp l
    rw [hk] at this
    exact Nat.pos_iff_ne_zero.mp this
  have hpair : ∀ (i : Fin Z.r) (x : Fin A.N → ℂ),
      star ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) • Z.z i) ⬝ᵥ x = (((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * inner (Z.z i) x :=
    fun i x => by
      rw [star_smul, smul_dotProduct, hcstar, smul_eq_mul]
      rfl
  have hinner : ∀ i j : Fin Z.r, inner (Z.z i) (Z.z j) = if i = j then (Dk : ℂ) else 0 := fun i j => by
    rw [Z.inner_z, Z.τ_z hsp, hk]
  rw [centrePt, centrePt, coordPt_comp_adjoint_coordPt horth, hpair, inner_smul_right', hinner]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_left rfl, ← mul_assoc, sqrt_inv_mul_self (hD i), one_smul]
  · rw [ite_eq_right hij, ite_eq_right hij, MulZeroClass.mul_zero, MulZeroClass.mul_zero, zero_smul]

/-- **The projections onto the normalized block points act on coordinates by the separability operator**
(Lemmas 17.19 and 15.21). -/
theorem centrePt_sum (x : Fin A.N → ℂ) :
    coordPt u x ≫ ∑ l, d.adjoint (centrePt u (Z.z l) Dk) ≫ centrePt u (Z.z l) Dk = coordPt u (A.sep *ᵥ x) := by
  have hcstar : star (((Real.sqrt Dk : ℝ) : ℂ)⁻¹) = ((Real.sqrt Dk : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hD : ∀ l : Fin Z.r, Dk ≠ 0 := fun l => by
    have := Z.k_pos hsp l
    rw [hk] at this
    exact Nat.pos_iff_ne_zero.mp this
  have hpair : ∀ (i : Fin Z.r) (x : Fin A.N → ℂ),
      star ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) • Z.z i) ⬝ᵥ x = (((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * inner (Z.z i) x :=
    fun i x => by
      rw [star_smul, smul_dotProduct, hcstar, smul_eq_mul]
      rfl
  rw [Preadditive.comp_sum]
  have e1 : ∀ l, coordPt u x ≫ d.adjoint (centrePt u (Z.z l) Dk) ≫ centrePt u (Z.z l) Dk =
      coordPt u (((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * inner (Z.z l) x) • Z.z l) :=
    fun l => by
      rw [← Category.assoc, centrePt, coordPt_comp_adjoint_coordPt horth, hpair, Linear.smul_comp,
        Category.id_comp, ← map_smul, smul_smul]
      ring_nf
  simp_rw [e1, ← map_sum]
  congr 1
  rw [Z.sep_mulVec hsp x]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hk l]
  congr 1
  have h := sqrt_inv_mul_self (hD l)
  have h0 : (Dk : ℂ) ≠ 0 := by exact_mod_cast hD l
  field_simp
  linear_combination (inner (Z.z l) x) * h

end CentrePoints

/-! ## The hypotheses on the points as properties, and the centre projection on the points -/

section Properties

open Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition

variable {Q : Type u} {instC : Category.{v} Q} {instP : Preadditive Q} {instL : Linear ℂ Q}
  {instM : MonoidalCategory Q} [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words)) {k : ℕ}
  (u : Fin k → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))))

/-- **The points of the strand are orthonormal.** -/
def PointsOrth : Prop := ∀ i j, u j ≫ d.adjoint (u i) = if i = j then 𝟙 _ else 0

/-- **The vacuum pin reads as `c` times the projection onto the points.** -/
def PinScales (c : ℂ) : Prop := R.diag Gx vacPinDiag = c • pointsProj d u

/-- **The read product has the coordinates `Mp` on the tensor points.** -/
def MulCoords (Mp : Matrix (Fin k) (Fin k × Fin k) ℂ) : Prop :=
  ∀ a b n, R.tensorPoint (u a) (u b) ≫ R.G (stateMulA P words) ≫ d.adjoint (u n) = Mp n (a, b) • 𝟙 _

/-- **The read unit has the coordinates `ev` on the points.** -/
def UnitCoords (ev : Fin k → ℂ) : Prop :=
  ∀ n, R.e₀.inv ≫ R.G (stateUnitA P words) ≫ d.adjoint (u n) = ev n • 𝟙 _

/-- **The read crossing of the strand with itself exchanges the factors of the tensor points.** -/
def CrossFlips : Prop :=
  ∀ a b, R.tensorPoint (u a) (u b) ≫
    R.G (stateLetterCross P words (some CompiledLetter.even) (some CompiledLetter.even)) = R.tensorPoint (u b) (u a)

variable {R u} (horth : PointsOrth R u) {c : ℂ} (hpin : PinScales R u c) (hc : star c = c)
  {Mp : Matrix (Fin k) (Fin k × Fin k) ℂ} (hmul : MulCoords R u Mp) {ev : Fin k → ℂ} (hunit : UnitCoords R u ev)
  (hcross : CrossFlips R u) (hC : (cupCoord Mp ev)ᴴ * cupCoord Mp ev = 1)

include horth hpin hc in
/-- **The centre projection is supported on the span of the points.** -/
theorem statePZ_support_of : pointsProj d u ≫ R.G (statePZ P words) = R.G (statePZ P words) := by
  rw [statePZ_read, Linear.comp_smul, pzDiag_support R horth hpin hc]

include horth hpin hc hmul hunit hcross hC in
/-- **The centre projection on the points** is its normalization times `c^20` times the coordinates of `M c M^*`. -/
theorem statePZ_point_of (m : Fin k) :
    u m ≫ R.G (statePZ P words) = (pzScale P * c ^ 20) • coordPt u (fun n =>
      (Mp * OrderedCoordinateMatrix.ofEquiv (Equiv.prodComm (Fin k) (Fin k)) * Mpᴴ) n m) := by
  rw [statePZ_read, Linear.comp_smul, pzDiag_point R horth hpin Mp hmul hc ev hunit hcross hC m, smul_smul]

/-- A matrix scaled on both sides of the flip. -/
theorem smul_mul_swap_mul_adj {k' : ℕ} (s : ℂ) (X : Matrix (Fin k') (Fin k' × Fin k') ℂ) :
    (s • X) * OrderedCoordinateMatrix.ofEquiv (Equiv.prodComm (Fin k') (Fin k')) * (s • X)ᴴ =
      (s * star s) • (X * OrderedCoordinateMatrix.ofEquiv (Equiv.prodComm (Fin k') (Fin k')) * Xᴴ) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

variable {sN : ℂ} (laws : SpecialDaggerFrobeniusMatrix (sN • Mp) (colOf (sN⁻¹ • ev)) 1)
  (hn : star (sN⁻¹ • ev) ⬝ᵥ (sN⁻¹ • ev) = k) (Zb : (coordAlgebra laws hn).EvenBlocks) {Dk : ℕ}
  (hk : ∀ l, Zb.k l = Dk) (hscale : pzScale P * c ^ 20 = sN * star sN)

include horth hpin hc hmul hunit hcross hC hk hscale in
/-- **The centre projection is the sum of the projections onto the normalized block points** of the coordinate
algebra Lemma 17.19: both are supported on the points, and on the points both act by the separability operator
`m c m^*` of the coordinate algebra. -/
theorem statePZ_eq_centreSum :
    ∑ l, d.adjoint (centrePt u (Zb.z l) Dk) ≫ centrePt u (Zb.z l) Dk = R.G (statePZ P words) := by
  have hsp := coordAlgebra_special laws hn
  refine eq_of_points (u := u) ?_ (statePZ_support_of horth hpin hc) fun m => ?_
  · rw [Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Category.assoc]
    congr 1
    have h2 := congrArg d.adjoint (coordPt_comp_pointsProj horth ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) • Zb.z l))
    rw [d.adjoint_comp, pointsProj_adjoint] at h2
    exact h2
  · have hL : u m ≫ ∑ l, d.adjoint (centrePt u (Zb.z l) Dk) ≫ centrePt u (Zb.z l) Dk =
        coordPt u ((coordAlgebra laws hn).sep *ᵥ Pi.single m 1) := by
      have h := centrePt_sum (coordAlgebra laws hn) hsp horth Zb hk (Pi.single m 1)
      exact (congrArg (· ≫ ∑ l, d.adjoint (centrePt u (Zb.z l) Dk) ≫ centrePt u (Zb.z l) Dk)
        (coordPt_single u m)).symm.trans h
    refine hL.trans ((?_ : coordPt u ((coordAlgebra laws hn).sep *ᵥ Pi.single m 1) = _).trans
      (statePZ_point_of horth hpin hc hmul hunit hcross hC m).symm)
    rw [← map_smul]
    refine congrArg _ ?_
    rw [← FinSuperStarAlgebra.m_swap_mH_eq_sep (A := coordAlgebra laws hn) rfl]
    change ((sN • Mp) * OrderedCoordinateMatrix.ofEquiv (Equiv.prodComm (Fin k) (Fin k)) * (sN • Mp)ᴴ) *ᵥ
      Pi.single m 1 = _
    rw [smul_mul_swap_mul_adj, hscale]
    funext e
    simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, MulZeroClass.mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.smul_apply]

include horth hpin hc hmul hunit hcross hC hk hscale in
/-- **The centre projection fixes the normalized block points.** -/
theorem statePZ_fix_centre (i : Fin Zb.r) :
    centrePt u (Zb.z i) Dk ≫ R.G (statePZ P words) = centrePt u (Zb.z i) Dk := by
  have ho := centrePt_orth (coordAlgebra laws hn) (coordAlgebra_special laws hn) horth Zb hk
  calc centrePt u (Zb.z i) Dk ≫ R.G (statePZ P words)
      = ∑ l, (centrePt u (Zb.z i) Dk ≫ d.adjoint (centrePt u (Zb.z l) Dk)) ≫ centrePt u (Zb.z l) Dk := by
        rw [← statePZ_eq_centreSum horth hpin hc hmul hunit hcross hC laws hn Zb hk hscale, Preadditive.comp_sum]
        simp only [Category.assoc]
    _ = ∑ l, (if l = i then 𝟙 _ else 0) ≫ centrePt u (Zb.z l) Dk :=
        Finset.sum_congr rfl fun l _ => congrArg (· ≫ centrePt u (Zb.z l) Dk) (ho l i)
    _ = centrePt u (Zb.z i) Dk := by
        rw [Finset.sum_eq_single i (fun l _ hl => by rw [ite_eq_right hl, Limits.zero_comp])
          (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, Category.id_comp]

end Properties

end SymPlGH.Evaluation.Ordinary.Palette
