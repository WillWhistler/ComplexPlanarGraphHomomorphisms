module

public import SymPlGH.Core.Checkerboard.CheckerboardClassReaderLaws
public import SymPlGH.Problem.Marked.MarkedClassProbeRestriction
public import SymPlGH.Problem.Marked.MarkedNeutralClassProduct
public import SymPlGH.Problem.Native.NativeLeftNeutralPowerGram
public import SymPlGH.Problem.NativeRight.NativeRightCarryChart
public import SymPlGH.Problem.Native.NativeGradedRightCarryPassage

/-!
# The marked left fine-class probe through the original right carry

The left class projector and right charged identity restrict the
original opposite passage. The left class product is the merge of
two copies of its projector. The genuine adjoint gives its COPY.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.CopyPartition SymPlGH.Envelope SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ} {d : R.PortCurrent}
  {J C : Type} [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  (T : NativeCarryChart true R (rightCarryColour q q) embed d J C)
  (conj : P.field.K →+* P.field.K)
  (leftFine : FieldReaderClassChart conj (leftPowerRows P 2) q)
  [Fintype (FieldReaderClass (leftPowerRows P 2))]

local notation "Left" => FieldReaderClass (leftPowerRows P 2)
local notation "label" => fieldReaderClass (leftPowerRows P 2)
local notation "leftSite" => (fun _ : Fin 1 => false)
local notation "rightSite" => (fun _ : Fin 1 => true)
local notation "p[" z "]" => (fun _ : Fin 1 => z)
local notation "H" => physicalPinChart (leftColourEmbedding q q)
local notation "K" => physicalPinChart (controlEmbedding q q)

/-- The complete table and the COPY laws of the left class
restriction, all on the cuts of the original graded passage. -/
def LeftFineClassCarryReader
    (A : Matrix (J × Fin q) (Fin q × J) ℂ)
    (G : MarkedRectangularOperator R (Fin.append leftSite rightSite) (Fin.append rightSite leftSite)
      (Fin.append p[0] p[d]) (Fin.append p[d] p[0]))
    (s : P.field.K) (mirror : MarkedMirrorPlacement R) : Prop :=
  let V := phasedClassChart label leftFine.width (fun _ => (1 : ℂ))
  let D := H * V
  let W := K * T.carryChart
  let B := rightCarryClassPassage V A
  let Q := neutralLeftPowerGram R 2 mirror
  let E := T.placedCarryIdentity mirror
  let t := (q : P.field.K)^2 * (leftFine.width : P.field.K)
  let w := T.carryIdentityScale conj
  let payment := (w * t) * (s * (t * w))
  let product := (balancedCopyScale leftFine.width)⁻¹ • (coordinateCopy (C := Left))ᴴ
  let copy := (balancedCopyScale leftFine.width)⁻¹ • coordinateCopy (C := Left)
  payment ≠ 0 ∧
  (placedClassProbeRestriction Q E G).table.map embed = embed payment •
    (orderedProductChart W D * B * (orderedProductChart D W)ᴴ) ∧
  CheckerboardBlockProjections B ∧
  t ≠ 0 ∧
  (Q.decoderProduct Q).table.map embed = embed (t*t) • (D * product * (orderedProductChart D D)ᴴ) ∧
  ((Q.decoderProduct Q).adjoint mirror).table.map embed = embed (conj (t*t)) •
    (orderedProductChart D D * copy * Dᴴ) ∧
  MatrixPassNatural (successiveCablePassage B B) B product ∧
  MatrixPassNatural B (successiveCablePassage B B) copy

/-- The preserved left class range gives its actual COPY reader
with the original field multipliers and distinct carry index. -/
theorem leftFineClassCarryReader_of_placed
    (positive : 0 < q)
    (A : Matrix (J × Fin q) (Fin q × J) ℂ) (laws : CheckerboardBlockProjections A)
    (G : MarkedRectangularOperator R (Fin.append leftSite rightSite) (Fin.append rightSite leftSite)
      (Fin.append p[0] p[d]) (Fin.append p[d] p[0]))
    (s : P.field.K) (sLive : s ≠ 0)
    (read : G.table.map embed = embed s • (orderedProductChart (K * T.carryChart) H * A *
      (orderedProductChart H (K * T.carryChart))ᴴ))
    (mirror : MarkedMirrorPlacement R) (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, P.block x y ^ (mirror.period - 1) = conj (P.block x y))
    (left : ∀ m x, P.leftFields.get (mirror.leftLabel m) x = conj (P.leftFields.get m x))
    (right : ∀ m x, P.rightFields.get (mirror.rightLabel m) x = conj (P.rightFields.get m x))
    (invariant :
      let V := phasedClassChart label leftFine.width (fun _ => (1 : ℂ))
      let Q := V * Vᴴ
      A * (Q ⊗ₖ (1 : Matrix J J ℂ)) = ((1 : Matrix J J ℂ) ⊗ₖ Q) * A) :
    LeftFineClassCarryReader T conj leftFine A G s mirror := by
  unfold LeftFineClassCarryReader
  dsimp only
  let V := phasedClassChart label leftFine.width (fun _ => (1 : ℂ))
  let D := H * V
  let W := K * T.carryChart
  let B := rightCarryClassPassage V A
  let Q := neutralLeftPowerGram R 2 mirror
  let E := T.placedCarryIdentity mirror
  let t := (q : P.field.K)^2 * (leftFine.width : P.field.K)
  let w := T.carryIdentityScale conj
  let μ := (balancedCopyScale leftFine.width)⁻¹ • (coordinateCopy (C := Left))ᴴ
  let δ := (balancedCopyScale leftFine.width)⁻¹ • coordinateCopy (C := Left)
  have count (j : Left) : (Finset.univ.filter fun x => label x = j).card = leftFine.width := by
    rw [← fieldReaderClass_representative (leftPowerRows P 2) j]
    exact leftFine.size (fieldReaderRepresentative (leftPowerRows P 2) j)
  have onto : Function.Surjective label := fun j =>
    ⟨fieldReaderRepresentative (leftPowerRows P 2) j,fieldReaderClass_representative (leftPowerRows P 2) j⟩
  have blocks : CheckerboardBlockProjections B :=
    rightCarryClassPassage_blocks A laws label onto _ leftFine.width_pos count invariant
  have edgeRead (x y) := (congrArg embed (edge x y)).trans (compatible _)
  have leftRead (m x) := (congrArg embed (left m x)).trans (compatible _)
  have rightRead (m x) := (congrArg embed (right m x)).trans (compatible _)
  have qRead : Q.table.map embed = embed t • (D * Dᴴ) :=
    neutralLeftPowerGram_fullTable embed conj compatible mirror edge left right 2 leftFine
  have eRead : E.table.map embed = embed w • (W * Wᴴ) :=
    T.placedCarryIdentity_table mirror conj compatible edgeRead leftRead rightRead (rightCarryColour_complete q q)
  have hIso := physicalPinChart_isometry (leftColourEmbedding q q)
  have wIso : Wᴴ * W = 1 := NativeCarryChart.physicalChart_isometry (colour := rightCarryColour q q)
    T.carryChart T.carryChart_isometry
  have placed := table_map_placedClassProbeRestriction Q E G embed H V W hIso wIso A t w s qRead eRead read
  have fieldLive {n : ℕ} (hn : 0 < n) : (n : P.field.K) ≠ 0 :=
    (map_ne_zero embed).mp (by rw [map_natCast]; exact Nat.cast_ne_zero.mpr hn.ne')
  have tLive : t ≠ 0 := mul_ne_zero (pow_ne_zero _ (fieldLive positive)) (fieldLive leftFine.width_pos)
  have wLive : w ≠ 0 := T.carryIdentityScale_ne_zero conj
  have paymentLive : (w*t) * (s*(t*w)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero wLive tLive) (mul_ne_zero sLive (mul_ne_zero tLive wLive))
  have productRead : (Q.decoderProduct Q).table.map embed = embed (t*t) •
      (D * μ * (orderedProductChart D D)ᴴ) :=
    table_map_neutralClassProduct Q (leftColourEmbedding q q) leftColourEmbedding_complete
      embed t label leftFine.width qRead
  have adjoint : μᴴ = δ := by
    simp only [μ,δ,Matrix.conjTranspose_smul,Matrix.conjTranspose_conjTranspose,
      star_inv₀,balancedCopyScale_star]
  have copyRead : ((Q.decoderProduct Q).adjoint mirror).table.map embed = embed (conj (t*t)) •
      (orderedProductChart D D * δ * Dᴴ) := by
    rw [(Q.decoderProduct Q).table_map_adjoint mirror embed edgeRead leftRead rightRead,productRead,
      Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,adjoint,← compatible,Matrix.mul_assoc]
  have productNatural : MatrixPassNatural (successiveCablePassage B B) B μ :=
    ((matrixPassNatural_copyProduct_iff B).mpr blocks.rowProduct).smul _
  have cable := successiveCablePassage_unitary B B
    blocks.unitary.1 blocks.unitary.2 blocks.unitary.1 blocks.unitary.2
  have copyNatural : MatrixPassNatural B (successiveCablePassage B B) δ := by
    rw [← adjoint]
    exact productNatural.adjoint cable.2 blocks.unitary.1
  exact ⟨paymentLive,placed,blocks,tLive,productRead,copyRead,productNatural,copyNatural⟩

end SymPlGH.TwoSorted.FieldReaderCycle
