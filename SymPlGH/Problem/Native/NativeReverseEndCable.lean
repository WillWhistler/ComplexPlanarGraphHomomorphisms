module

public import SymPlGH.Core.Checkerboard.CheckerboardReverseEndDiagonal
public import SymPlGH.Problem.Marked.MarkedOneSiteMate
public import SymPlGH.Problem.Native.NativeReverseClassSplit
public import SymPlGH.Problem.Marked.MarkedSuccessiveCarrierChart
public import SymPlGH.Problem.Marked.MarkedChartSewing

/-!
# Place the reverse endomorphism cable on the original marked cut

The base crosses the genuine mate and then the original
passage. The two original charged support projections are
retained on the input, with their field scalars. The physical
coarse diagonal gives both a charged host test and a neutral
restriction of the passage.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeCarryChart

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Matrix Classical Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {I J C : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ} {d : R.PortCurrent}
  (T : NativeCarryChart side R colour embed d J C)

local notation "site" => (fun _ : Fin 1 => side)
local notation "p[" x "]" => (fun _ : Fin 1 => x)
local notation "two" => Fin.append site site
local notation "neutral" => Fin.append p[0] p[0]
local notation "charged" => Fin.append p[-d] p[d]
local notation "H" => physicalPinChart (singleHostNumbering colour)
local notation "U" => H * T.coarseChart
local notation "V" => Matrix.map U (starRingEnd ℂ)
local notation "D" => T.neutralCoarseChart
local notation "K" => orderedProductChart V U
local notation "Δ" => coordinateCopy (C := C)

variable (wire : MarkedRectangularOperator R (fun _ : Fin 1 => side) (fun _ : Fin 1 => side) p[0] p[0])
  (G : MarkedRectangularOperator R (Fin.append (fun _ : Fin 1 => side) (fun _ : Fin 1 => side))
    (Fin.append (fun _ : Fin 1 => side) (fun _ : Fin 1 => side))
    (Fin.append p[0] p[d]) (Fin.append p[d] p[0]))
  (mirror : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)

/-- The literal two-stage passage at currents `(-d,d)`. -/
def placedReverseEndCable :
    MarkedRectangularOperator R (Fin.append site two) (Fin.append two site)
      (Fin.append p[0] charged) (Fin.append charged p[0]) :=
  let A := T.coarseProj
  let B := A.conjugate mirror
  (wire.parallel (B.parallel A)).series (placedLabelThroughTwoCarriers B A (placedOneSiteMate G) G)

/-- The scale of the reverse endomorphism cable. -/
abbrev reverseEndCableScale (w s : P.field.K) : P.field.K :=
  ((conj T.coarseScale * s) * (s * T.coarseScale)) * (w * (conj T.coarseScale * T.coarseScale))

/-- The placed reverse diagonal. -/
def placedReverseDiagonal :
    MarkedRectangularOperator R two two charged charged :=
  let split := T.placedReverseClassSplit mirror
  (split.adjoint mirror).series split

/-- The scale of the reverse diagonal. -/
abbrev reverseDiagonalScale : P.field.K :=
  let t := conj T.coarseScale * T.coarseScale
  (t * conj t) / (T.coarseWidth : P.field.K)

/-- Restrict the charged cable using the same actual split and cap. -/
def placedReverseCoarsePassage :
    MarkedRectangularOperator R two two neutral neutral :=
  let split := T.placedReverseClassSplit mirror
  ((wire.parallel split).series (T.placedReverseEndCable wire G mirror)).series
    ((split.adjoint mirror).parallel wire)

/-- The scale of the reverse coarse passage. -/
abbrev reverseCoarsePassageScale (w s : P.field.K) : P.field.K :=
  let t := conj T.coarseScale * T.coarseScale
  ((conj t * w) * (T.reverseEndCableScale conj w s * (w * t))) / (T.coarseWidth : P.field.K)

/-- The physical coarse chart is an isometry. -/
theorem physicalCoarseChart_isometry : (U)ᴴ * U = 1 :=
  physicalChart_isometry (colour := colour) _ T.coarseChart_isometry

/-- The dual coarse chart is an isometry. -/
theorem dualCoarseChart_isometry : (V)ᴴ * V = 1 := by
  rw [← Matrix.conjTranspose_map (starRingEnd ℂ) (fun _ => rfl), ← Matrix.map_mul,
    T.physicalCoarseChart_isometry]
  exact Matrix.map_one _ (map_zero _) (map_one _)

/-- The physical neutral coarse chart is an isometry. -/
theorem physicalNeutralCoarseChart_isometry : (D)ᴴ * D = 1 :=
  physicalChart_isometry (colour := colour) _
    (phasedClassChart_isometry _ _ T.coarsePositive T.coarseCount _ (by simp))

variable (compatible : ∀ z, embed (conj z) = star (embed z))
  (edge : ∀ x y, P.block x y ^ (mirror.period - 1) = conj (P.block x y))
  (left : ∀ m x, P.leftFields.get (mirror.leftLabel m) x = conj (P.leftFields.get m x))
  (right : ∀ m x, P.rightFields.get (mirror.rightLabel m) x = conj (P.rightFields.get m x))

include compatible edge left right in
/-- If the wire and the operator have the given chart forms, the embedded table of the placed
    reverse end cable is a scalar multiple of the reverse end passage between the product charts. -/
theorem placedReverseEndCable_table (L : Matrix (C × I) (I × C) ℂ) (w s : P.field.K)
    (readWire : wire.table.map embed = embed w • (H * Hᴴ))
    (readG : G.table.map embed = embed s •
      (orderedProductChart U H * L * (orderedProductChart H U)ᴴ)) :
    (T.placedReverseEndCable wire G mirror).table.map embed =
      embed (T.reverseEndCableScale conj w s) •
        (orderedProductChart K H * reverseEndPassage L * (orderedProductChart H K)ᴴ) := by
  let A := T.coarseProj
  let B := A.conjugate mirror
  let g := T.coarseScale
  have uIso := T.physicalCoarseChart_isometry
  have vIso := T.dualCoarseChart_isometry
  have hIso := physicalPinChart_isometry (singleHostNumbering colour)
  have aRead : A.table.map embed = embed g • (U * Uᴴ) := T.coarseRead
  have bRead : B.table.map embed = embed (conj g) • (V * (V)ᴴ) :=
    T.conjugateCoarseProjector_table mirror conj compatible edge left right
  have mate := placedOneSiteMate_table colour G embed U L s readG
  have useA := table_map_onChart_of_supported A embed U U 1 g uIso
    (by simpa only [Matrix.mul_one] using aRead)
  have useB := table_map_onChart_of_supported B embed V V 1 (conj g) vIso
    (by simpa only [Matrix.mul_one] using bRead)
  have useG := table_map_onChart_of_supported G embed (orderedProductChart H U)
    (orderedProductChart U H) L s (orderedProductChart_isometry H U hIso uIso) readG
  have useMate := table_map_onChart_of_supported (placedOneSiteMate G) embed (orderedProductChart H V)
    (orderedProductChart V H) (checkerboardMatePassage L) s
    (orderedProductChart_isometry H V hIso vIso) mate
  have body := table_map_placedLabelThroughTwoCarriers_onChart B A (placedOneSiteMate G) G embed
    H V U (checkerboardMatePassage L) L (conj g) g s s useB useA useMate useG
  have before := table_map_parallel_projection wire (B.parallel A) embed H K w (conj g * g) readWire
    (table_map_parallel_projection B A embed V U (conj g) g bRead aRead)
  rw [placedReverseEndCable, table_map_series, before, Matrix.mul_smul, ← Matrix.mul_assoc, body,
    Matrix.smul_mul, smul_smul, ← map_mul, Matrix.mul_assoc, reverseEndCableScale,
    mul_comm (w * (conj g * g))]
  simp only [reverseEndPassage, Matrix.mul_assoc]
  rfl

include compatible edge left right in
/-- If the colour map covers the side, the embedded table of the adjoint of the placed reverse
    class split is a scalar multiple of the neutral coarse chart, the scaled diagonal adjoint and
    the adjoint dual chart. -/
theorem placedReverseClassCap_table
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour) :
    let s := conj T.coarseScale * T.coarseScale
    ((T.placedReverseClassSplit mirror).adjoint mirror).table.map embed =
      embed (conj s) •
        (D * ((balancedCopyScale T.coarseWidth)⁻¹ • (Δ)ᴴ) * (K)ᴴ) := by
  intro s
  rw [table_map_adjoint _ _ _
    (fun x y => (congrArg embed (edge x y)).trans (compatible _))
    (fun m x => (congrArg embed (left m x)).trans (compatible _))
    (fun m x => (congrArg embed (right m x)).trans (compatible _)),
    T.placedReverseClassSplit_table mirror conj compatible edge left right complete]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    compatible, Matrix.mul_assoc, star_inv₀, balancedCopyScale_star]
  rfl

omit [DecidableEq I] in
private theorem reverseEndWidth_payment :
    (balancedCopyScale T.coarseWidth)⁻¹ * (balancedCopyScale T.coarseWidth)⁻¹ =
      (embed (T.coarseWidth : P.field.K))⁻¹ := by
  rw [← mul_inv, balancedCopyScale_sq, map_natCast]

include compatible edge left right in
/-- Both diagonal halves pay the chart width in the original
field and preserve the two nonneutral host currents. -/
theorem placedReverseDiagonal_table
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour) :
    (T.placedReverseDiagonal mirror).table.map embed =
      embed (T.reverseDiagonalScale conj) • (K * (Δ * (Δ)ᴴ) * (K)ᴴ) := by
  let s := conj T.coarseScale * T.coarseScale
  let root := balancedCopyScale T.coarseWidth
  have cap := T.placedReverseClassCap_table mirror conj compatible edge left right complete
  have split := T.placedReverseClassSplit_table mirror conj compatible edge left right complete
  have read := table_map_series_supported ((T.placedReverseClassSplit mirror).adjoint mirror)
    (T.placedReverseClassSplit mirror) embed K D K (root⁻¹ • (Δ)ᴴ) (root⁻¹ • Δ)
    (conj s) s T.physicalNeutralCoarseChart_isometry cap split
  have pay : root⁻¹ * root⁻¹ = (embed (T.coarseWidth : P.field.K))⁻¹ := T.reverseEndWidth_payment
  rw [placedReverseDiagonal, read]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pay]
  rw [reverseDiagonalScale, map_div₀, div_eq_mul_inv]

include compatible edge left right in
/-- The neutral restriction is read in the same unphased coarse
class chart, with all marked payments included. -/
theorem placedReverseCoarsePassage_table
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (L : Matrix (C × I) (I × C) ℂ) (w s : P.field.K)
    (readWire : wire.table.map embed = embed w • (H * Hᴴ))
    (readG : G.table.map embed = embed s •
      (orderedProductChart U H * L * (orderedProductChart H U)ᴴ)) :
    (T.placedReverseCoarsePassage wire G mirror).table.map embed =
      embed (T.reverseCoarsePassageScale conj w s) •
        (orderedProductChart D H * reverseEndCoarsePassage L * (orderedProductChart H D)ᴴ) := by
  let t := conj T.coarseScale * T.coarseScale
  let e := T.reverseEndCableScale conj w s
  let root := balancedCopyScale T.coarseWidth
  let idI := (1 : Matrix I I ℂ)
  let split := T.placedReverseClassSplit mirror
  let cable := T.placedReverseEndCable wire G mirror
  have wireFull : wire.table.map embed = embed w • (H * idI * Hᴴ) := by
    simpa only [idI, Matrix.mul_one] using readWire
  have cooked := T.placedReverseEndCable_table wire G mirror conj compatible edge left right L w s readWire readG
  have cap := T.placedReverseClassCap_table mirror conj compatible edge left right complete
  have opened := T.placedReverseClassSplit_table mirror conj compatible edge left right complete
  have begin := table_map_parallel_supported wire split embed H H D K idI (root⁻¹ • Δ) w t wireFull opened
  have finish := table_map_parallel_supported (split.adjoint mirror) wire embed K D H H (root⁻¹ • (Δ)ᴴ) idI
    (conj t) w cap wireFull
  have kIso := orderedProductChart_isometry V U T.dualCoarseChart_isometry T.physicalCoarseChart_isometry
  have hIso := physicalPinChart_isometry (singleHostNumbering colour)
  have first := table_map_series_supported (wire.parallel split) cable embed
    (orderedProductChart H D) (orderedProductChart H K) (orderedProductChart K H)
    (idI ⊗ₖ (root⁻¹ • Δ)) (reverseEndPassage L) (w*t) e
    (orderedProductChart_isometry H K hIso kIso) begin cooked
  have whole := table_map_series_supported ((wire.parallel split).series cable) ((split.adjoint mirror).parallel wire)
    embed (orderedProductChart H D) (orderedProductChart K H) (orderedProductChart D H)
    (reverseEndPassage L * (idI ⊗ₖ (root⁻¹ • Δ))) ((root⁻¹ • (Δ)ᴴ) ⊗ₖ idI)
    (e*(w*t)) (conj t*w) (orderedProductChart_isometry K H kIso hIso) first finish
  rw [placedReverseCoarsePassage, whole, reverseEndCoarsePassage, restrictProbePassage_eq_compression,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  have pay : root⁻¹ * root⁻¹ = (embed (T.coarseWidth : P.field.K))⁻¹ := T.reverseEndWidth_payment
  simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, pay, Matrix.mul_assoc]
  rw [reverseCoarsePassageScale, map_div₀, div_eq_mul_inv]

end SymPlGH.TwoSorted.NativeCarryChart
