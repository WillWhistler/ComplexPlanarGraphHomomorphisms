module

public import SymPlGH.Problem.Native.NativeGradedRightCarryFusion
public import SymPlGH.Problem.Marked.MarkedSuccessiveCarrierChart
public import SymPlGH.Problem.Marked.MarkedCutProjection
public import SymPlGH.Problem.Marked.MarkedChartSupport

/-!
# The marked passage through the balanced carry

The base colour crosses the coarse range first and the neutral
fine code second. The fusion and its genuine adjoint attach the
original graded letter on both sides. Their two real normalizing
factors combine into a single integer denominator in the field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeCarryChart

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Matrix Classical Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {I J C : Type} [Fintype I] [Fintype J] [Fintype C] [DecidableEq I] [DecidableEq J] [DecidableEq C]
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ} {d : R.PortCurrent}
  (T : NativeCarryChart side R colour embed d J C)

local notation "site[" s "]" => (fun _ : Fin 1 => s)
local notation "p[" d "]" => (fun _ : Fin 1 => d)
local notation "H" => physicalPinChart (singleHostNumbering colour)
local notation "U" => (H * T.coarseChart)
local notation "D" => (H * T.neutralChart)
local notation "W" => (H * T.carryChart)
local notation "pair" => orderedProductChart U D
local notation "root" => balancedCopyScale T.coarseWidth

variable (wire : MarkedRectangularOperator R site[side] site[side] p[0] p[0])
  (first : MarkedRectangularOperator R (Fin.append site[side] site[side]) (Fin.append site[side] site[side])
    (Fin.append p[0] p[d]) (Fin.append p[d] p[0]))
  (last : MarkedRectangularOperator R (Fin.append site[side] site[side]) (Fin.append site[side] site[side])
    (Fin.append p[0] p[0]) (Fin.append p[0] p[0]))

/-- The sequential passage uses the original neutral wire and
the two occupied ranges, with their port currents retained. -/
def placedSequential :
    MarkedRectangularOperator R (Fin.append site[side] (Fin.append site[side] site[side]))
      (Fin.append (Fin.append site[side] site[side]) site[side])
      (Fin.append p[0] (Fin.append p[d] p[0])) (Fin.append (Fin.append p[d] p[0]) p[0]) :=
  (wire.parallel (T.coarseProj.parallel T.fineProj)).series
    (placedLabelThroughTwoCarriers T.coarseProj T.fineProj first last)

/-- The scale of the sequential passage. -/
abbrev sequentialScale (w s t : P.field.K) : P.field.K :=
  (w * (T.coarseScale * T.fineScale)) * ((T.coarseScale * t) * (s * T.fineScale))

/-- The complete original three-port reads preserve the order of
the two carrier charts and pay both incident and spectator scales. -/
theorem placedSequential_table
    (L : Matrix (C × I) (I × C) ℂ) (M : Matrix (J × I) (I × J) ℂ)
    (w s t : P.field.K)
    (readWire : wire.table.map embed = embed w • (H * Hᴴ))
    (readFirst : first.table.map embed = embed s •
      (orderedProductChart U H * L * (orderedProductChart H U)ᴴ))
    (readLast : last.table.map embed = embed t •
      (orderedProductChart D H * M * (orderedProductChart H D)ᴴ)) :
    (T.placedSequential wire first last).table.map embed =
      embed (T.sequentialScale w s t) •
        (orderedProductChart pair H * successiveCarrierPassage L M * (orderedProductChart H pair)ᴴ) := by
  have hIso := physicalPinChart_isometry (singleHostNumbering colour)
  have uIso := physicalChart_isometry (colour := colour) T.coarseChart T.coarseChart_isometry
  have dIso := physicalChart_isometry (colour := colour) T.neutralChart T.neutralChart_isometry
  have up := table_map_onChart_of_supported T.coarseProj embed U U 1 T.coarseScale uIso
    (by simpa only [Matrix.mul_one] using T.coarseRead)
  have dp := table_map_onChart_of_supported T.fineProj embed D D 1 T.fineScale dIso
    (by simpa only [Matrix.mul_one] using T.fineRead)
  have atL := table_map_onChart_of_supported first embed (orderedProductChart H U) (orderedProductChart U H)
    L s (orderedProductChart_isometry H U hIso uIso) readFirst
  have atM := table_map_onChart_of_supported last embed (orderedProductChart H D) (orderedProductChart D H)
    M t (orderedProductChart_isometry H D hIso dIso) readLast
  have before := table_map_parallel_projection wire (T.coarseProj.parallel T.fineProj)
    embed H pair w (T.coarseScale * T.fineScale) readWire
    (table_map_parallel_projection T.coarseProj T.fineProj embed U D T.coarseScale T.fineScale
      T.coarseRead T.fineRead)
  have body := table_map_placedLabelThroughTwoCarriers_onChart T.coarseProj T.fineProj first last
    embed H U D L M T.coarseScale T.fineScale s t up dp atL atM
  exact table_map_inputProjection _ _ embed (orderedProductChart H pair) (orderedProductChart pair H)
    _ _ _ before body

variable (mirror : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
  (compatible : ∀ z, embed (conj z) = star (embed z))
  (edge : ∀ x y, embed (P.block x y ^ (mirror.period - 1)) = star (embed (P.block x y)))
  (left : ∀ m x, embed (P.leftFields.get (mirror.leftLabel m) x) = star (embed (P.leftFields.get m x)))
  (right : ∀ m x, embed (P.rightFields.get (mirror.rightLabel m) x) = star (embed (P.rightFields.get m x)))

/-- Put the genuine fusion adjoint at the incoming charge and the
forward fusion at the outgoing charge of the letter. -/
def placedPassage :
    MarkedRectangularOperator R (Fin.append site[side] site[side]) (Fin.append site[side] site[side]) (Fin.append p[0] p[d])
      (Fin.append p[d] p[0]) :=
  (((wire.parallel (T.placedFusion.adjoint mirror)).series (T.placedSequential wire first last)).series
    (T.placedFusion.parallel wire))

/-- The scale of the passage. -/
abbrev passageScale (w s t : P.field.K) : P.field.K :=
  ((T.fusionScale * w) * (T.sequentialScale w s t * (w * conj T.fusionScale))) / (T.coarseWidth : P.field.K)

omit [DecidableEq I] in
private theorem mass_live : (T.coarseWidth : P.field.K) ≠ 0 := by
  apply (map_ne_zero embed).mp
  rw [map_natCast]
  exact Nat.cast_ne_zero.mpr T.coarsePositive.ne'

omit [DecidableEq I] in
/-- The passage scale is nonzero when its three scalar inputs are nonzero. -/
theorem passageScale_ne_zero {w s t : P.field.K} (hw : w ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) :
    T.passageScale conj w s t ≠ 0 := by
  apply div_ne_zero _ T.mass_live
  exact mul_ne_zero (mul_ne_zero T.fusionScale_ne_zero hw)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hw (mul_ne_zero T.coarseLive T.fineLive))
      (mul_ne_zero (mul_ne_zero T.coarseLive ht) (mul_ne_zero hs T.fineLive)))
      (mul_ne_zero hw ((map_ne_zero conj).mpr T.fusionScale_ne_zero)))

include compatible edge left right in
private theorem adjoint_fusion_read
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour) :
    (T.placedFusion.adjoint mirror).table.map embed =
      embed (conj T.fusionScale) • (pair * (root⁻¹ • T.fusionᴴ) * Wᴴ) := by
  rw [T.placedFusion.table_map_adjoint mirror embed edge left right, T.placedFusion_table complete]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    compatible, star_inv₀, balancedCopyScale_star, Matrix.mul_assoc]

include compatible edge left right in
/-- The entire marked passage reads its balanced restriction at
the original grade, with an exact nonzero field multiplier whenever
the two source passages and the neutral wire are nonzero. -/
theorem placedPassage_table
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (L : Matrix (C × I) (I × C) ℂ) (M : Matrix (J × I) (I × J) ℂ)
    (w s t : P.field.K)
    (readWire : wire.table.map embed = embed w • (H * Hᴴ))
    (readFirst : first.table.map embed = embed s •
      (orderedProductChart U H * L * (orderedProductChart H U)ᴴ))
    (readLast : last.table.map embed = embed t •
      (orderedProductChart D H * M * (orderedProductChart H D)ᴴ)) :
    (T.placedPassage wire first last mirror).table.map embed = embed (T.passageScale conj w s t) •
      (orderedProductChart W H * rightCarryPassage T.parent (embed ∘ T.transition) (successiveCarrierPassage L M) *
        (orderedProductChart H W)ᴴ) := by
  let F := T.fusion
  let Q := successiveCarrierPassage L M
  let G₀ := wire.parallel (T.placedFusion.adjoint mirror)
  let G₁ := T.placedSequential wire first last
  let G₂ := T.placedFusion.parallel wire
  let X := (1 : Matrix I I ℂ) ⊗ₖ Fᴴ
  let Y := F ⊗ₖ (1 : Matrix I I ℂ)
  have fullWire : wire.table.map embed = embed w • (H * (1 : Matrix I I ℂ) * Hᴴ) := by
    simpa only [Matrix.mul_one] using readWire
  have start := table_map_parallel_supported wire (T.placedFusion.adjoint mirror)
    embed H H W pair (1 : Matrix I I ℂ) (root⁻¹ • Fᴴ) w (conj T.fusionScale) fullWire
    (T.adjoint_fusion_read mirror conj compatible edge left right complete)
  have finish := table_map_parallel_supported T.placedFusion wire
    embed pair W H H (root⁻¹ • F) (1 : Matrix I I ℂ) T.fusionScale w
    (T.placedFusion_table complete) fullWire
  have base := physicalPinChart_isometry (singleHostNumbering colour)
  have two := orderedProductChart_isometry U D
    (physicalChart_isometry (colour := colour) T.coarseChart T.coarseChart_isometry)
    (physicalChart_isometry (colour := colour) T.neutralChart T.neutralChart_isometry)
  have one := table_map_series_supported G₀ G₁ embed (orderedProductChart H W)
    (orderedProductChart H pair) (orderedProductChart pair H)
    ((1 : Matrix I I ℂ) ⊗ₖ (root⁻¹ • Fᴴ)) Q (w * conj T.fusionScale) (T.sequentialScale w s t)
    (orderedProductChart_isometry H pair base two) start
    (T.placedSequential_table wire first last L M w s t readWire readFirst readLast)
  have full := table_map_series_supported (G₀.series G₁) G₂ embed
    (orderedProductChart H W) (orderedProductChart pair H) (orderedProductChart W H)
    (Q * ((1 : Matrix I I ℂ) ⊗ₖ (root⁻¹ • Fᴴ))) ((root⁻¹ • F) ⊗ₖ (1 : Matrix I I ℂ))
    (T.sequentialScale w s t * (w * conj T.fusionScale)) (T.fusionScale * w)
    (orderedProductChart_isometry pair H two base) one finish
  have fraction : root⁻¹ * root⁻¹ = (embed (T.coarseWidth : P.field.K))⁻¹ := by
    rw [← mul_inv, balancedCopyScale_sq, map_natCast]
  have restrictRead : rightCarryPassage T.parent (embed ∘ T.transition) Q = Y * (Q * X) := by
    change restrictProbePassage Fᴴ Q = _
    rw [restrictProbePassage_eq_compression, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one, Matrix.mul_assoc]
  rw [show T.placedPassage wire first last mirror = (G₀.series G₁).series G₂ from rfl, full, restrictRead]
  simp only [Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    mul_assoc, fraction, X, Y, F]
  rw [passageScale, map_div₀, div_eq_mul_inv]
  simp only [mul_assoc]

/-- A genuine fusion return gives the original charged projection
onto the fine \(W\) chart. -/
def placedCarryIdentity : MarkedRectangularOperator R site[side] site[side] p[d] p[d] :=
  (T.placedFusion.adjoint mirror).series T.placedFusion

/-- The scale of the carry identity. -/
abbrev carryIdentityScale : P.field.K :=
  (T.fusionScale * conj T.fusionScale) / (T.coarseWidth : P.field.K)

omit [DecidableEq I] in
/-- The carry identity scale is nonzero. -/
theorem carryIdentityScale_ne_zero : T.carryIdentityScale conj ≠ 0 :=
  div_ne_zero (mul_ne_zero T.fusionScale_ne_zero ((map_ne_zero conj).mpr T.fusionScale_ne_zero)) T.mass_live

include compatible edge left right in
/-- When the colour embedding covers the side, the embedded table of the placed carry identity is
    the carry identity scale times `W W*`. -/
theorem placedCarryIdentity_table
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour) :
    (T.placedCarryIdentity mirror).table.map embed = embed (T.carryIdentityScale conj) • (W * Wᴴ) := by
  have two := orderedProductChart_isometry U D
    (physicalChart_isometry (colour := colour) T.coarseChart T.coarseChart_isometry)
    (physicalChart_isometry (colour := colour) T.neutralChart T.neutralChart_isometry)
  have full := table_map_series_supported (T.placedFusion.adjoint mirror) T.placedFusion embed W pair W
    (root⁻¹ • T.fusionᴴ) (root⁻¹ • T.fusion) (conj T.fusionScale) T.fusionScale two
    (T.adjoint_fusion_read mirror conj compatible edge left right complete) (T.placedFusion_table complete)
  have fraction : root⁻¹ * root⁻¹ = (embed (T.coarseWidth : P.field.K))⁻¹ := by
    rw [← mul_inv, balancedCopyScale_sq, map_natCast]
  rw [placedCarryIdentity, full]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, T.fusion_coisometry, Matrix.mul_one,
    fraction]
  rw [carryIdentityScale, map_div₀, div_eq_mul_inv]

end SymPlGH.TwoSorted.NativeCarryChart
