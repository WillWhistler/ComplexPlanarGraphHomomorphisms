module

public import SymPlGH.Problem.Native.NativeGradedRightCarryReader

/-!
# The class reader of an already placed carry

The literal class projector and the original charged projector
restrict a placed own passage. Its matched physical colours
then give the matched column in the two class charts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeCarryChart

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {I J C : Type} [Fintype I] [Fintype J] [Fintype C] [DecidableEq I] [DecidableEq J] [DecidableEq C]
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ} {d : R.PortCurrent}
  (T : NativeCarryChart side R colour embed d J C)

local notation "site" => (fun _ : Fin 1 => side)
local notation "p[" z "]" => (fun _ : Fin 1 => z)
local notation "two" => Fin.append site site
local notation "H" => physicalPinChart (singleHostNumbering colour)
local notation "D" => (H * T.neutralChart)
local notation "W" => (H * T.carryChart)

/-- The placed class reader keeps the original occupied charts
and returns their matched column at the displayed field factor. -/
theorem nativeClassReader_at_matched_of_placedOwn
    (G : MarkedRectangularOperator R two two (Fin.append p[0] p[d]) (Fin.append p[d] p[0]))
    (mirror : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, embed (P.block x y ^ (mirror.period - 1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (mirror.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m x, embed (P.rightFields.get (mirror.rightLabel m) x) = star (embed (P.rightFields.get m x)))
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (A : Matrix (J × I) (I × J) ℂ) (s : P.field.K) (sLive : s ≠ 0)
    (read : G.table.map embed = embed s • (orderedProductChart W H * A * (orderedProductChart H W)ᴴ))
    (matched : ∀ y, A *ᵥ Pi.single (y,T.fine y) 1 = Pi.single (T.fine y,y) 1) :
    let F := T.placedClassPassage G mirror
    let scale := T.classPassageScale conj s
    scale ≠ 0 ∧ ∀ j,
      ((orderedProductChart W D)ᴴ * F.table.map embed * orderedProductChart D W) *ᵥ Pi.single (j,j) 1 =
        embed scale • Pi.single (j,j) 1 := by
  intro F scale
  refine ⟨T.classPassageScale_ne_zero conj sLive, ?_⟩
  intro j
  have table := T.placedClassPassage_table G mirror conj compatible edge left right complete A s read
  have dIso := physicalChart_isometry (colour := colour) T.neutralChart T.neutralChart_isometry
  have wIso := physicalChart_isometry (colour := colour) T.carryChart T.carryChart_isometry
  let source := orderedProductChart D W
  let target := orderedProductChart W D
  have iSource : sourceᴴ * source = 1 := orderedProductChart_isometry D W dIso wIso
  have iTarget : targetᴴ * target = 1 := orderedProductChart_isometry W D wIso dIso
  change (targetᴴ * (T.placedClassPassage G mirror).table.map embed * source) *ᵥ Pi.single (j,j) 1 = _
  rw [table]
  change (targetᴴ * (embed scale • (target * _ * sourceᴴ)) * source) *ᵥ Pi.single (j,j) 1 = _
  rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc targetᴴ, ← Matrix.mul_assoc targetᴴ,
    iTarget, Matrix.one_mul, Matrix.mul_assoc _ sourceᴴ source, iSource, Matrix.mul_one, Matrix.smul_mulVec,
    T.classPassage_at_matched A matched j]

end SymPlGH.TwoSorted.NativeCarryChart
