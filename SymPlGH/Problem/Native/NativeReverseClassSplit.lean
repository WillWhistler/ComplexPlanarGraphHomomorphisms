module

public import SymPlGH.Problem.Native.NativeGradedRightCarryBalancedPassage
public import SymPlGH.Problem.Marked.MarkedSplitInput
public import SymPlGH.Problem.Field.FieldClassInclusion

/-!
# The reverse diagonal split on a marked class chart

The two projected legs are the conjugate carrier and the
original carrier, in that order. The neutral common port has
the unphased class basis.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeCarryChart

open SymPlGH.Envelope SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Matrix Classical Kronecker

variable {I C : Type} [Fintype C] [DecidableEq C]

private theorem phasePairedSplit_entries (label : I → C) (width : ℕ) (positive : 0 < width)
    (phase : I → ℂ) (unit : ∀ x, phase x * star (phase x) = 1) (x y z : I) :
    let W := phasedClassChart label width phase
    let V := phasedClassChart label width (star ∘ phase)
    let D := phasedClassChart label width (fun _ => 1)
    ((W * Wᴴ) x z) * ((V * Vᴴ) y z) =
      (balancedCopyScale width)⁻¹ * ((W ⊗ₖ V) * (coordinateCopy (C := C)) * Dᴴ) (x,y) z := by
  intro W V D
  let root := balancedCopyScale width
  have live : (width : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
  have rootLive : root ≠ 0 := balancedCopyScale_ne_zero width positive
  have read (f : I → ℂ) (a b : I) :
      let U := phasedClassChart label width f
      (U * Uᴴ) a b = (width : ℂ)⁻¹ * (if label a = label b then f a * star (f b) else 0) := by
    intro U
    have h := normalizedClassDecoder_width_smul_gram label f width positive a b
    change ((width : ℂ) • (U * Uᴴ)) a b = _ at h
    rw [Matrix.smul_apply, smul_eq_mul] at h
    rw [← h, ← mul_assoc, inv_mul_cancel₀ live, one_mul]
  have pair (j : C) : ((W ⊗ₖ V) * (coordinateCopy (C := C))) (x,y) j = W x j * V y j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (j,j)]
    · simp [coordinateCopy]
    · intro p _ off
      simp [coordinateCopy, off]
    · simp
  have f := read phase x z
  have g := read (star ∘ phase) y z
  change (W * Wᴴ) x z = _ at f
  change (V * Vᴴ) y z = _ at g
  rw [f, g]
  simp only [Function.comp_apply, star_star]
  rw [Matrix.mul_apply, Finset.sum_eq_single (label z)]
  · rw [pair]
    by_cases xSame : label x = label z <;> by_cases ySame : label y = label z
    · simp only [W,V,D,phasedClassChart, Matrix.of_apply, xSame,ySame,ite_true,
        Matrix.conjTranspose_apply, Function.comp_apply, mul_one, star_inv₀, balancedCopyScale_star]
      rw [← balancedCopyScale_sq width]
      change ((root * root)⁻¹ * (phase x * star (phase z))) *
        ((root * root)⁻¹ * (star (phase y) * phase z)) =
        root⁻¹ * ((root⁻¹ * phase x * (root⁻¹ * star (phase y))) * root⁻¹)
      calc
        _ = ((root * root)⁻¹)^2 * (phase x * star (phase y)) * (phase z * star (phase z)) := by ring
        _ = _ := by rw [unit, mul_one, mul_inv]; ring
    · simp [V, phasedClassChart, xSame, ySame]
    · simp [W, phasedClassChart, xSame, ySame]
    · simp [W, phasedClassChart, xSame, ySame]
  · intro j _ off
    simp [D, phasedClassChart, Ne.symm off]
  · simp

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ} {d : R.PortCurrent}
  (T : NativeCarryChart side R colour embed d J C)

local notation "p[" x "]" => (fun _ : Fin 1 => x)
local notation "site" => (fun _ : Fin 1 => side)
local notation "pins" => singleHostNumbering colour
local notation "H" => physicalPinChart pins
local notation "U" => H * T.coarseChart
local notation "D" => T.neutralCoarseChart
local notation "Δ" => coordinateCopy (C := C)

omit [Fintype I] [DecidableEq I] in
private theorem pinChart_map_star : (H).map (starRingEnd ℂ) = H := by
  ext x i
  by_cases same : x = pins i <;> simp [physicalPinChart, same]

omit [DecidableEq I] in
/-- Conjugating the physical charge conjugates every original
class phase and preserves the physical pin. -/
theorem coarseChart_map_star :
    (U).map (starRingEnd ℂ) = H *
      phasedClassChart (T.parent ∘ T.fine) T.coarseWidth (star ∘ embed ∘ T.coarsePhase) := by
  rw [Matrix.map_mul, pinChart_map_star]
  congr 1
  ext x c
  by_cases same : T.parent (T.fine x) = c
  · simp only [Matrix.map_apply, starRingEnd_apply, coarseChart, phasedClassChart, Matrix.of_apply,
      Function.comp_apply, same, ite_true, star_mul, star_inv₀, balancedCopyScale_star]
    exact mul_comm _ _
  · simp [coarseChart, phasedClassChart, same]

/-- Split the common neutral input into the genuine dual and
original charged projectors, in reverse endomorphism order. -/
def placedReverseClassSplit (mirror : MarkedMirrorPlacement R) :
    MarkedRectangularOperator R site (Fin.append site site) p[0] (Fin.append p[-d] p[d]) :=
  ((T.coarseProj.conjugate mirror).splitMarkedInput T.coarseProj).castWordsAndCurrents
    rfl rfl (funext fun _ => neg_add_cancel _) rfl

variable (mirror : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
  (compatible : ∀ z, embed (conj z) = star (embed z))
  (edge : ∀ x y, P.block x y ^ (mirror.period-1) = conj (P.block x y))
  (left : ∀ m x, P.leftFields.get (mirror.leftLabel m) x = conj (P.leftFields.get m x))
  (right : ∀ m y, P.rightFields.get (mirror.rightLabel m) y = conj (P.rightFields.get m y))

include compatible edge left right in
omit [DecidableEq I] in
/-- The conjugate projection is in the same exact field. -/
theorem conjugateCoarseProjector_table :
    let V := (U).map (starRingEnd ℂ)
    (T.coarseProj.conjugate mirror).table.map embed = embed (conj T.coarseScale) • (V * Vᴴ) := by
  intro V
  have image : (T.coarseProj.conjugate mirror).table.map embed =
      (T.coarseProj.table.map embed).map (starRingEnd ℂ) := by
    ext y x
    simp only [T.coarseProj.table_conjugate mirror conj edge left right, Matrix.map_apply,
      compatible, starRingEnd_apply]
  rw [image, T.coarseRead, Matrix.map_smul' _ _ _ (map_mul _), starRingEnd_apply, ← compatible,
    Matrix.map_mul, Matrix.conjTranspose_map (starRingEnd ℂ) (fun _ => rfl)]

include compatible edge left right in
/-- The two charges split into the actual diagonal of
`U_d^∨ ⊗ U_d`. The square root is a chart coefficient only. -/
theorem placedReverseClassSplit_table
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour) :
    let V := (U).map (starRingEnd ℂ)
    (T.placedReverseClassSplit mirror).table.map embed =
      embed (conj T.coarseScale * T.coarseScale) •
        (orderedProductChart V U * ((balancedCopyScale T.coarseWidth)⁻¹ • Δ) * (D)ᴴ) := by
  intro V
  let label := T.parent ∘ T.fine
  let phase := embed ∘ T.coarsePhase
  let A := T.coarseChart
  let B := phasedClassChart label T.coarseWidth (star ∘ phase)
  let E := phasedClassChart label T.coarseWidth (fun _ => 1)
  let g := T.coarseScale
  let s := T.placedReverseClassSplit mirror
  have numbering := singleHostNumbering_complete colour complete
  have Vread : V = H * B := T.coarseChart_map_star
  have conjugated := T.conjugateCoarseProjector_table mirror conj compatible edge left right
  have sandwich (F : Matrix I I ℂ) (y x : I) :
      (H * F * Hᴴ) (pins y) (pins x) = F y x := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, physicalPinChart, (pins).injective.eq_iff,
      ite_mul, mul_ite]
  have projected (Z : Matrix I C ℂ) (y x : I) :
      ((H * Z) * (H * Z)ᴴ) (pins y) (pins x) = (Z * Zᴴ) y x := by
    rw [show (H * Z) * (H * Z)ᴴ = H * (Z * Zᴴ) * Hᴴ by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc], sandwich]
  have point (y x : I) :
      embed (T.coarseProj.table (pins y) (pins x)) = embed g * (A * Aᴴ) y x := by
    have h := congrFun (congrFun T.coarseRead (pins y)) (pins x)
    change embed (T.coarseProj.table (pins y) (pins x)) =
      embed g * ((H * A) * (H * A)ᴴ) (pins y) (pins x) at h
    rwa [projected] at h
  have flipped (y x : I) : embed ((T.coarseProj.conjugate mirror).table (pins y) (pins x)) =
      embed (conj g) * (B * Bᴴ) y x := by
    have h := congrFun (congrFun conjugated (pins y)) (pins x)
    change _ = embed (conj g) * (V * Vᴴ) (pins y) (pins x) at h
    rwa [Vread, projected] at h
  have read : (s.table.submatrix (returnAppendPins pins pins) pins).map embed =
      embed (conj g * g) •
        ((B ⊗ₖ A) * ((balancedCopyScale T.coarseWidth)⁻¹ • Δ) * Eᴴ) := by
    ext ⟨x,y⟩ z
    change embed (s.table (Fin.append (pins x) (pins y)) (pins z)) = _
    rw [show s = T.placedReverseClassSplit mirror from rfl, placedReverseClassSplit,
      table_castWordsAndCurrents, table_splitMarkedInput, map_mul, flipped, point,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul, map_mul embed (conj g) g, mul_mul_mul_comm]
    congr 1
    have unit (i : I) : (star ∘ phase) i * star ((star ∘ phase) i) = 1 := by
      simpa only [Function.comp_apply, star_star, phase] using T.coarseUnit i
    have h := phasePairedSplit_entries label T.coarseWidth T.coarsePositive (star ∘ phase)
      unit x y z
    have again : star ∘ (star ∘ phase) = phase := funext fun i => star_star (phase i)
    rwa [again] at h
  rw [Vread, orderedProductChart_numbered pins pins B A]
  exact s.table_map_numberedCode pins (returnAppendPins pins pins) numbering
    (returnAppendPins_complete pins pins numbering numbering) embed E (B ⊗ₖ A)
    ((balancedCopyScale T.coarseWidth)⁻¹ • Δ) (conj g * g) read

end SymPlGH.TwoSorted.NativeCarryChart
