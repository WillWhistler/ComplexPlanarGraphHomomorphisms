module

public import SymPlGH.Problem.Native.NativeLeftPowerGram
public import SymPlGH.Problem.Native.NativeNeutralIdentity
public import SymPlGH.Core.GradedRightCarryChart

/-!
# The neutral class projection on the left source site

Join the power return to its marked complex conjugate at both
endpoints. The grade cancels and the row phases cancel on
each coarse class, retaining the original colour numbering.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.ResidueBoundaryGadget Matrix
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

local notation "one[" x "]" => (fun _ : Fin 1 => x)
local notation "site" => one[false]
local notation "pins" => leftColourEmbedding l r

theorem NativeLeftNeutralPowerGram.leftPort (i : Fin 2) : operatorContour site site i = false := by
  fin_cases i <;> rfl
open NativeLeftNeutralPowerGram

/-- The left return times its conjugate, on one original neutral
input and output. -/
def neutralLeftPowerGram (R : ResiduePalette P) (copies : ℕ) (mirror : MarkedMirrorPlacement R) :
    MarkedRectangularOperator R site site one[0] one[0] where
  gadget := let A := (leftPowerGram R copies mirror).gadget
    A.joinParallel (A.conjugateMarked mirror)
  entry i := by
    change (((leftPowerGram R copies mirror).gadget.joinParallel
      ((leftPowerGram R copies mirror).gadget.conjugateMarked mirror)).portCurrent (Fin.castAdd 1 i.rev)).1 +
        0 = 0
    rw [add_zero, joinParallel_leftCurrent _ _ _ (leftPort _), conjugateMarked_current, Prod.fst_neg,
      add_neg_cancel]
  exit i := by
    change (((leftPowerGram R copies mirror).gadget.joinParallel
      ((leftPowerGram R copies mirror).gadget.conjugateMarked mirror)).portCurrent (Fin.natAdd 1 i)).1 -
        0 = 0
    rw [sub_zero, joinParallel_leftCurrent _ _ _ (leftPort _), conjugateMarked_current, Prod.fst_neg,
      add_neg_cancel]

variable (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
  (compatible : ∀ z, embed (conj z) = star (embed z)) (mirror : MarkedMirrorPlacement R)
  (edge : ∀ x y, P.block x y ^ (mirror.period-1) = conj (P.block x y))
  (left : ∀ m x, P.leftFields.get (mirror.leftLabel m) x = conj (P.leftFields.get m x))
  (right : ∀ m y, P.rightFields.get (mirror.rightLabel m) y = conj (P.rightFields.get m y))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 400000 in
include edge left right in
private theorem neutralLeftPowerGram_table_apply (copies : ℕ) (x y : Fin 1 → Fin l ⊕ Fin r) :
    (neutralLeftPowerGram R copies mirror).table y x =
      (leftPowerGram R copies mirror).table y x * conj ((leftPowerGram R copies mirror).table y x) := by
  let A := leftPowerGram R copies mirror
  have pair := A.gadget.joinParallel_tensor (A.gadget.conjugateMarked mirror) (operatorContour x y)
  have first : (neutralLeftPowerGram R copies mirror).table y x =
      (A.gadget.joinParallel (A.gadget.conjugateMarked mirror)).tensor (operatorContour x y) := rfl
  rw [first, pair]
  change A.table y x * (A.conjugate mirror).table y x = _
  rw [A.table_conjugate mirror conj edge left right]
  rfl

include compatible edge left right in
/-- Both neutral caps retain exactly the unphased class coordinates
with the field multiplier of the squared return. -/
theorem neutralLeftPowerGram_fullTable (copies : ℕ)
    (chart : FieldReaderClassChart conj (leftPowerRows P copies) r)
    [Fintype (FieldReaderClass (leftPowerRows P copies))] :
    let J := phasedClassChart (fieldReaderClass (leftPowerRows P copies)) chart.width
      (fun _ => (1 : ℂ))
    let U := physicalPinChart pins * J
    (neutralLeftPowerGram R copies mirror).table.map embed =
      embed ((r : P.field.K)^2 * (chart.width : P.field.K)) • (U * Uᴴ) := by
  dsimp only
  let label := fieldReaderClass (leftPowerRows P copies)
  let J := phasedClassChart label chart.width (fun _ => (1 : ℂ))
  let A := leftPowerGram R copies mirror
  let powerRead := leftPowerGram_table embed conj compatible mirror edge left right copies
  have entry (y x : Fin l) :
      A.table (pins y) (pins x) = fieldReaderGram conj (leftPowerRows P copies) y x :=
    embed.injective (congrFun (congrFun powerRead y) x)
  have raw : ((neutralLeftPowerGram R copies mirror).table.submatrix pins pins).map embed =
      embed ((r : P.field.K)^2 * (chart.width : P.field.K)) •
          (J * (1 : Matrix (FieldReaderClass (leftPowerRows P copies)) (FieldReaderClass (leftPowerRows P copies)) ℂ) *
          Jᴴ) := by
    rw [Matrix.mul_one, map_mul, map_pow, map_natCast, map_natCast, ← smul_smul]
    ext y x
    have chartRead := normalizedClassDecoder_width_smul_gram label (fun _ => 1) chart.width chart.width_pos y x
    change ((chart.width : ℂ) • (J * Jᴴ)) y x =
      (if label y = label x then (1 : ℂ) * star 1 else 0) at chartRead
    rw [Matrix.map_apply, Matrix.submatrix_apply, neutralLeftPowerGram_table_apply conj mirror edge left right,
        entry y x, map_mul, compatible,
      Matrix.smul_apply, smul_eq_mul, chartRead, star_one, mul_one, chart.gram]
    by_cases same : label y = label x
    · have yUnit := congrArg embed (chart.unit y)
      have xUnit := congrArg embed (chart.unit x)
      simp only [map_mul, compatible, map_one] at yUnit xUnit
      simp only [show fieldReaderClass (leftPowerRows P copies) y = fieldReaderClass (leftPowerRows P copies) x
        from same, ite_true, map_mul, map_natCast, compatible, star_mul, star_star, star_natCast]
      rw [ite_eq_left same, pow_two]
      calc
        _ = ((r : ℂ) * r) * ((embed (fieldReaderPhase conj (leftPowerRows P copies) r y) *
          star (embed (fieldReaderPhase conj (leftPowerRows P copies) r y))) *
          (embed (fieldReaderPhase conj (leftPowerRows P copies) r x) *
          star (embed (fieldReaderPhase conj (leftPowerRows P copies) r x)))) := by ring
        _ = _ := by rw [yUnit, xUnit, one_mul, mul_one]
    · simp [label, same]
  simpa only [Matrix.mul_one] using
    (neutralLeftPowerGram R copies mirror).table_map_numberedCode pins pins
      leftColourEmbedding_complete leftColourEmbedding_complete embed J J 1 _ raw

end SymPlGH.TwoSorted.FieldReaderCycle
