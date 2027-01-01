module

public import SymPlGH.Problem.Native.NativePoweredRangePair
public import SymPlGH.Problem.NativeRight.NativeRightPowerLeftPassage
public import SymPlGH.Problem.NativeRight.NativeRightPowerRightPassage
public import SymPlGH.Core.PoweredSourceCubeMatched
public import SymPlGH.Core.BalancedCarrierMultiplication

/-!
# Read the matched powered column in its named class

The verification column of the literally placed right crossing
is a nonzero multiple of a single original class coordinate.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope SymPlGH.CopyPartition Matrix
open scoped Matrix Classical

variable {q period copies : ℕ} {P : Presentation q q}
  (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
  (chart : FieldReaderClassChart conj (rightPowerConjugateRows (P := P) conj copies) q)
  [Fintype (FieldReaderClass (rightPowerConjugateRows (P := P) conj copies))]

local notation "Class" => FieldReaderClass (rightPowerConjugateRows (P := P) conj copies)
local notation "label" => fieldReaderClass (rightPowerConjugateRows (P := P) conj copies)
local notation "Power[" k "]" => leftPowerSourceMatrix embed k

/-- The actual right powered matrix fixes the named coarse
class of every physical right colour. -/
theorem rightPowerRightMatrix_at_class
    (a b : Fin period) (source : a.val ≡ copies + b.val [MOD period])
    (positive : 0 < q) (torsion : ∀ i j, P.block i j ^ period = 1)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (unit : ∀ i j, star (embed (P.block i j)) * embed (P.block i j) = 1)
    (bHadamard : (Power[b.val]).IsHadamard)
    (left : CheckerboardBlockProjections (rightPowerLeftMatrix embed conj chart a b))
    (right : CheckerboardBlockProjections (rightPowerRightMatrix embed conj chart a b))
    (c : Fin q) :
    rightPowerRightMatrix embed conj chart a b *ᵥ Pi.single (c,label c) 1 = Pi.single (label c,c) 1 := by
  let J := fieldClassInclusion chart embed
  let D := Power[copies]
  let L := rightPowerLeftMatrix embed conj chart a b
  let Q := rightPowerRightMatrix embed conj chart a b
  let u := poweredRightVerification J c
  have qLive : (Fintype.card (Fin q) : ℂ) ≠ 0 := by
    simpa only [Fintype.card_fin] using (Nat.cast_ne_zero.mpr positive.ne' : (q : ℂ) ≠ 0)
  have wLive : (chart.width : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr chart.width_pos.ne'
  have quotient (i j : Fin q) : Power[a.val] i j = D i j * Power[b.val] i j := by
    change embed (P.block i j ^ a.val) =
      embed (P.block i j ^ copies) * embed (P.block i j ^ b.val)
    rw [← map_mul, ← pow_add, pow_eq_pow_of_modEq source (torsion i j)]
  have dUnit (i j : Fin q) : star (D i j) * D i j = 1 := by
    change star (embed (P.block i j ^ copies)) * embed (P.block i j ^ copies) = _
    rw [map_pow, star_pow, ← mul_pow, unit, one_pow]
  have read : PoweredRangePassageReads (Power[a.val]) (Power[b.val]) D J chart.width L Q :=
    ⟨fun k z => by simpa only [Fintype.card_fin] using rightPowerLeftMatrix_block embed conj chart a b k z,
      fun l w => by simpa only [Fintype.card_fin] using rightPowerRightMatrix_block embed conj chart a b l w⟩
  obtain ⟨iso,_,support,_,gram,_⟩ := rightPowerSourceMatrix_rangePair embed conj chart compatible positive
  let eqClassical : DecidableEq (Fin q) := fun i j => Classical.propDecidable (i=j)
  have decEq : instDecidableEqFin q = eqClassical := Subsingleton.elim _ _
  have has : @Matrix.IsHadamard (Fin q) ℂ _ eqClassical _ _ (Power[b.val]) :=
    Eq.mp (congrArg (fun eq => @Matrix.IsHadamard (Fin q) ℂ _ eq _ _ (Power[b.val])) decEq) bHadamard
  have block (M : Matrix (Class × Fin q) (Fin q × Class) ℂ)
      (h : @CheckerboardBlockProjections (Fin q) Class _ (instDecidableEqFin q) _ _ M) :
      @CheckerboardBlockProjections (Fin q) Class _ eqClassical _ _ M :=
    Eq.mp (congrArg (fun eq => @CheckerboardBlockProjections (Fin q) Class _ eq _ _ M) decEq) h
  have matched := (poweredRangeVerification_matched (Power[a.val]) (Power[b.val]) D J chart.width L Q
    qLive wLive has quotient dUnit iso support (by simpa only [Fintype.card_fin] using gram)
    read (block L left) (block Q right)).2
  let phase := embed (fieldReaderPhase conj (rightPowerConjugateRows (P := P) conj copies) q c)
  let scale := star ((balancedCopyScale chart.width)⁻¹ * phase)
  have live : scale ≠ 0 := by
    have physical : phase * star phase = 1 := by
      simpa only [phase, map_mul, compatible, map_one] using congrArg embed (chart.unit c)
    have pLive : phase ≠ 0 := fun z => zero_ne_one (by simpa only [z, zero_mul] using physical)
    exact star_ne_zero.mpr (mul_ne_zero
      (inv_ne_zero (balancedCopyScale_ne_zero _ chart.width_pos)) pLive)
  have single : u = scale • Pi.single (label c) 1 := by
    unfold u poweredRightVerification
    let _ : DecidableEq (Fin q) := eqClassical
    rw [Matrix.mulVec_single_one]
    funext j
    simp only [Matrix.col_apply, Matrix.conjTranspose_apply]
    by_cases h : label c = j
    · subst j
      simp [J, fieldClassInclusion, classDecoder, scale, phase, balancedCopyScale]
    · simp [J, fieldClassInclusion, classDecoder, h, Ne.symm h, scale]
  have matchBlock (z : Fin q) :
      passageBlock Q z c *ᵥ Pi.single (label c) 1 =
        if z = c then Pi.single (label c) 1 else 0 := by
    have row := matched c z
    rw [show poweredRightVerification J c = _ from single, Matrix.mulVec_smul] at row
    apply smul_right_injective _ live
    by_cases equal : z = c <;> simpa only [equal, ite_true, ite_false, smul_zero] using row
  let _ : DecidableEq (Fin q) := instDecidableEqFin q
  rw [Matrix.mulVec_single_one]
  funext ⟨j,z⟩
  have row := congrFun (matchBlock z) j
  by_cases equal : z = c <;>
    simpa [Matrix.mulVec_single_one, Matrix.col_apply, passageBlock, Pi.single_apply, equal] using row

end SymPlGH.TwoSorted.FieldReaderCycle
