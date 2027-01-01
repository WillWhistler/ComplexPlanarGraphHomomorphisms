module

public import SymPlGH.Problem.Field.FieldWeightedAnchorIntertwining
public import SymPlGH.Problem.Native.NativeIndividualSpatialCode
public import SymPlGH.Problem.NativeField.NativeFieldExpectation

/-!
# Weighted-anchor witnesses from the native marked field

The original field and its marked mate give an individual
spatial split on the two neutral left rails. Reading its actual
vacuum certifies both the projection and the original class size
used by the weighted-anchor block equations.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical ComplexOrder

variable {q mass : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {p : Fin 1 → R.PortCurrent}
  (conj : P.field.K →+* P.field.K)
  (A B : Matrix (Fin q) (Fin q) P.field.K) (f : Fin q → P.field.K)

local notation "embed" => P.field.complexEmbedding
local notation "rows" => fieldCurrentHost conj A B f
local notation "Phi" => normalizedGramChannel (fieldChannelFactor embed rows) mass
local notation "anchor" => fieldWeightedAnchor (mass := mass) A B f
local notation "host" => neutralChannelWord false
local notation "colour" => leftFieldHostColours q

/-- A native marked reader and its mate exhibit the weighted
anchor's initial vacuum at precisely the occupied class width. -/
theorem exists_nativeFieldWeightedAnchorVacuum
    (F : MarkedRectangularOperator R rightControl leftOutputs p 0) (M : MarkedMirrorPlacement R)
    (chart : FieldReaderClassChart conj rows mass) [Fintype (FieldReaderClass rows)]
    (compatible : ∀ a : P.field.K, P.field.complexEmbedding (conj a) = star (P.field.complexEmbedding a))
    (edge : ∀ i j, P.block i j ^ (M.period-1) = conj (P.block i j))
    (left : ∀ m i, P.leftFields.get (M.leftLabel m) i = conj (P.leftFields.get m i))
    (right : ∀ m j, P.rightFields.get (M.rightLabel m) j = conj (P.rightFields.get m j))
    (scale : P.field.K) (scaleLive : scale ≠ 0)
    (read : ∀ y x, F.table (outputEmbedding q q x) (controlEmbedding q q y) = scale * rows y x)
    (order : 0 < q) (positive : 0 < mass)
    (hA : (A.map embed).IsHadamard) (hB : (B.map embed).IsHadamard)
    (norm : (∑ y, embed (f y) * star (embed (f y))) = (mass : ℂ))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite) :
    ∃ D : SplitExpectationModel (Fin q) (Phiᴴ * Phi), ∃ root : Fin D.blockCount,
      D.multiplicity root = 1 ∧ D.size root = chart.width ∧ anchorᴴ * anchor = D.codeAtom root := by
  let _ : Nonempty (Fin q) := ⟨⟨0,order⟩⟩
  have physical : fieldChannelNumbering q q = physicalChannelNumbering colour := by
    ext x i
    rfl
  have native : NativeAnchoredChannel R host (physicalChannelNumbering colour) embed Phi := by
    rw [← physical]
    exact placedFieldChannel_native F M embed conj compatible edge left right A B f scale read scaleLive
      order positive hA hB norm
  have mate := native.mate M conj compatible
    (fun i j => (congrArg embed (edge i j)).trans (compatible _))
    (fun m j => (congrArg embed (left m j)).trans (compatible _))
    (fun m j => (congrArg embed (right m j)).trans (compatible _))
  obtain ⟨D,one,sizes,W,iso,_,spatial⟩ := NativeAnchoredChannel.exists_individualSpatialCode
    colour embed (leftFieldHostColours_complete q) ‹Nonempty (Fin q)› finite native mate
  have uniform : (Phiᴴ * Phi) *ᵥ (1 : (Fin q × Fin q) → ℂ) = 1 := by
    change (Phiᴴ * Phi) *ᵥ (fun _ => 1) = (fun _ => 1)
    rw [← Matrix.mulVec_mulVec,native.uniform,mate.uniform]
  rw [D.normalizedGramChannel_codeAtoms one] at uniform
  obtain ⟨root,line⟩ := exists_checkerboardUniformAtom D.codeAtom D.codeAtom_hermitian D.codeAtom_mul
    D.codeAtom_sum uniform
  exact ⟨D,root,one root,(fieldReaderClassWidth_eq_atomSize conj A B f compatible chart positive
      D one root (fun a => sizes a root) W iso spatial).symm,
    fieldWeightedAnchor_initialVacuum (mass := mass) conj A B f compatible order hA hB D one root line⟩

/-- Every block of the original marked source pair satisfies
the weighted-anchor square under the field's native finite raw type. -/
theorem nativeFieldWeightedAnchor_intertwines
    (F : MarkedRectangularOperator R rightControl leftOutputs p 0) (M : MarkedMirrorPlacement R)
    (chart : FieldReaderClassChart conj rows mass) [Fintype (FieldReaderClass rows)]
    (compatible : ∀ a : P.field.K, P.field.complexEmbedding (conj a) = star (P.field.complexEmbedding a))
    (edge : ∀ i j, P.block i j ^ (M.period-1) = conj (P.block i j))
    (left : ∀ m i, P.leftFields.get (M.leftLabel m) i = conj (P.leftFields.get m i))
    (right : ∀ m j, P.rightFields.get (M.rightLabel m) j = conj (P.rightFields.get m j))
    (scale : P.field.K) (scaleLive : scale ≠ 0)
    (read : ∀ y x, F.table (outputEmbedding q q x) (controlEmbedding q q y) = scale * rows y x)
    (order : 0 < q) (positive : 0 < mass)
    (hA : (A.map embed).IsHadamard) (hB : (B.map embed).IsHadamard)
    (norm : (∑ y, embed (f y) * star (embed (f y))) = (mass : ℂ))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite)
    (k i : Fin q) :
    passageBlock (checkerboardSourceCrossing (A.map embed)) k i * anchor =
      anchor * passageBlock (checkerboardSourceCrossing (B.map embed)) k i := by
  obtain ⟨D,root,one,size,vacuum⟩ :=
    exists_nativeFieldWeightedAnchorVacuum conj A B f F M chart compatible edge left right
      scale scaleLive read order positive hA hB norm finite
  exact fieldWeightedAnchor_intertwines_of_vacuum conj A B f chart compatible order positive hA hB norm
    (by rw [vacuum,D.codeAtom_mul,ite_eq_left rfl])
    (by rw [vacuum,D.codeAtom_rank,one,mul_one,size]) k i

end SymPlGH.TwoSorted.FieldReaderCycle
