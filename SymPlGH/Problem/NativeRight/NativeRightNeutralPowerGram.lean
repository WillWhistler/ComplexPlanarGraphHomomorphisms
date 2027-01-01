module

public import SymPlGH.Problem.NativeRight.NativeRightPowerGram
public import SymPlGH.Problem.Marked.MarkedRightParallelCurrent
public import SymPlGH.Core.GradedRightCarryChart

/-!
# The neutral class projection on the right source site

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
local notation "site" => one[true]
local notation "pins" => controlEmbedding l r

theorem NativeRightNeutralPowerGram.rightPort (i : Fin 2) : operatorContour site site i = true := by
  fin_cases i <;> rfl
open NativeRightNeutralPowerGram

/-- The right return times its conjugate, on one original neutral
input and output. -/
def neutralRightPowerGram (R : ResiduePalette P) (copies : ℕ) (mirror : MarkedMirrorPlacement R) :
    MarkedRectangularOperator R site site one[0] one[0] where
  gadget := let A := (rightPowerGram R copies mirror).gadget
    A.joinParallel (A.conjugateMarked mirror)
  entry i := by
    change (((rightPowerGram R copies mirror).gadget.joinParallel
      ((rightPowerGram R copies mirror).gadget.conjugateMarked mirror)).portCurrent (Fin.castAdd 1 i.rev)).2 +
        0 = 0
    rw [add_zero, joinParallel_conjugate_rightCurrent _ mirror _ (rightPort _)]
  exit i := by
    change (((rightPowerGram R copies mirror).gadget.joinParallel
      ((rightPowerGram R copies mirror).gadget.conjugateMarked mirror)).portCurrent (Fin.natAdd 1 i)).2 -
        0 = 0
    rw [sub_zero, joinParallel_conjugate_rightCurrent _ mirror _ (rightPort _)]

variable (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
  (compatible : ∀ z, embed (conj z) = star (embed z)) (mirror : MarkedMirrorPlacement R)
  (edge : ∀ x y, P.block x y ^ (mirror.period-1) = conj (P.block x y))
  (left : ∀ m x, P.leftFields.get (mirror.leftLabel m) x = conj (P.leftFields.get m x))
  (right : ∀ m y, P.rightFields.get (mirror.rightLabel m) y = conj (P.rightFields.get m y))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 400000 in
include edge left right in
private theorem neutralRightPowerGram_table_apply (copies : ℕ) (x y : Fin 1 → Fin l ⊕ Fin r) :
    (neutralRightPowerGram R copies mirror).table y x =
      (rightPowerGram R copies mirror).table y x * conj ((rightPowerGram R copies mirror).table y x) := by
  let A := rightPowerGram R copies mirror
  have pair := A.gadget.joinParallel_tensor (A.gadget.conjugateMarked mirror) (operatorContour x y)
  have first : (neutralRightPowerGram R copies mirror).table y x =
      (A.gadget.joinParallel (A.gadget.conjugateMarked mirror)).tensor (operatorContour x y) := rfl
  rw [first, pair]
  change A.table y x * (A.conjugate mirror).table y x = _
  rw [A.table_conjugate mirror conj edge left right]
  rfl

include compatible edge left right in
/-- Both neutral caps retain exactly the unphased class coordinates
with the field multiplier of the squared return. -/
theorem neutralRightPowerGram_fullTable (copies : ℕ)
    (chart : FieldReaderClassChart conj (rightPowerConjugateRows (P := P) conj copies) l)
    [Fintype (FieldReaderClass (rightPowerConjugateRows (P := P) conj copies))] :
    let J := phasedClassChart (fieldReaderClass (rightPowerConjugateRows (P := P) conj copies)) chart.width
      (fun _ => (1 : ℂ))
    let U := physicalPinChart pins * J
    (neutralRightPowerGram R copies mirror).table.map embed =
      embed ((l : P.field.K)^2 * (chart.width : P.field.K)) • (U * Uᴴ) := by
  dsimp only
  let label := fieldReaderClass (rightPowerConjugateRows (P := P) conj copies)
  let J := phasedClassChart label chart.width (fun _ => (1 : ℂ))
  let A := rightPowerGram R copies mirror
  let powerRead := rightPowerGram_table embed conj compatible mirror edge left right copies
  have entry (y x : Fin r) :
      A.table (pins y) (pins x) = fieldReaderGram conj (rightPowerConjugateRows (P := P) conj copies) y x :=
    congrFun (congrFun powerRead y) x
  have raw : ((neutralRightPowerGram R copies mirror).table.submatrix pins pins).map embed =
      embed ((l : P.field.K)^2 * (chart.width : P.field.K)) •
          (J * (1 : Matrix (FieldReaderClass (rightPowerConjugateRows (P := P) conj copies))
          (FieldReaderClass (rightPowerConjugateRows (P := P) conj copies)) ℂ) * Jᴴ) := by
    rw [Matrix.mul_one, map_mul, map_pow, map_natCast, map_natCast, ← smul_smul]
    ext y x
    have chartRead := normalizedClassDecoder_width_smul_gram label (fun _ => 1) chart.width chart.width_pos y x
    change ((chart.width : ℂ) • (J * Jᴴ)) y x =
      (if label y = label x then (1 : ℂ) * star 1 else 0) at chartRead
    rw [Matrix.map_apply, Matrix.submatrix_apply, neutralRightPowerGram_table_apply conj mirror edge left right,
        entry y x, map_mul, compatible,
      Matrix.smul_apply, smul_eq_mul, chartRead, star_one, mul_one, chart.gram]
    by_cases same : label y = label x
    · have yUnit := congrArg embed (chart.unit y)
      have xUnit := congrArg embed (chart.unit x)
      simp only [map_mul, compatible, map_one] at yUnit xUnit
      simp only [show fieldReaderClass (rightPowerConjugateRows (P := P) conj copies) y =
          fieldReaderClass (rightPowerConjugateRows (P := P) conj copies) x
        from same, ite_true, map_mul, map_natCast, compatible, star_mul, star_star, star_natCast]
      rw [ite_eq_left same, pow_two]
      calc
        _ = ((l : ℂ) * l) * ((embed (fieldReaderPhase conj (rightPowerConjugateRows (P := P) conj copies) l y) *
          star (embed (fieldReaderPhase conj (rightPowerConjugateRows (P := P) conj copies) l y))) *
          (embed (fieldReaderPhase conj (rightPowerConjugateRows (P := P) conj copies) l x) *
          star (embed (fieldReaderPhase conj (rightPowerConjugateRows (P := P) conj copies) l x)))) := by ring
        _ = _ := by rw [yUnit, xUnit, one_mul, mul_one]
    · simp [label, same]
  simpa only [Matrix.mul_one] using
    (neutralRightPowerGram R copies mirror).table_map_numberedCode pins pins
      controlEmbedding_complete controlEmbedding_complete embed J J 1 _ raw

end SymPlGH.TwoSorted.FieldReaderCycle
