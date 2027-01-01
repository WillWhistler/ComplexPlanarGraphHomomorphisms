module

public import SymPlGH.Problem.Placed.PlacedNeutralClassRead
public import SymPlGH.Problem.Placed.PlacedMaskedHadamardForm
public import SymPlGH.Problem.Cyclic.CyclicFineWire
public import SymPlGH.Problem.Marked.MarkedRightSchurPower
public import SymPlGH.Problem.Numbered.NumberedCarrierPassage

/-!
# The neutral class passage paid in the input palette

The signed equality wires come from the positive parallel
powers of the periodic Hadamard interaction. The neutral
rectangle uses the charged diagram of the same placed mask,
with all scalar recovery in the original field.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {S : Finset (Fin q)}

abbrev MaskedNeutralOriginalPlacement.site : Fin 1 → Bool := fun _ => true
open MaskedNeutralOriginalPlacement
abbrev MaskedNeutralOriginalPlacement.two : Fin 2 → Bool := fun _ => true
local notation "read" => P.field.complexEmbedding
local notation "Colour" => Fin q ⊕ Fin q

/-- The periodic interaction supplies a placed equality wire at
each signed grade with the specified current. -/
def classCarrierWire (common : R.rightOrder = R.leftOrder)
    (grade : ℕ) (target : ZMod R.rightOrder) (current : (grade : ZMod R.rightOrder) = target) :
    MarkedRectangularOperator R site site (fun _ => ((0, target) : R.PortCurrent))
        (fun _ => ((0, target) : R.PortCurrent)) :=
  FieldReaderCycle.retagRightLine
    (cyclicRightFineWire R R.leftOrder R.leftPositive (dvd_refl _) (common ▸ dvd_refl _) grade)
    (fun _ => current)

abbrev MaskedNeutralOriginalPlacement.pin := PairedSignedStars.PlacedChargedClassCorrelation.onePins (q := q)

/-- Read the weight of the signed equality wire on the original
right colour chart. -/
theorem classCarrierWire_table (common : R.rightOrder = R.leftOrder)
    (periodic : ∀ a b, P.block a b ^ R.leftOrder = 1)
    (hadamard : (Matrix.of fun a b => read (P.block a b)).IsHadamard)
    (grade : ℕ) (target : ZMod R.rightOrder) (current : (grade : ZMod R.rightOrder) = target)
    (y x : Colour) :
    (classCarrierWire (R := R) common grade target current).table (pin y) (pin x) =
      if y = x ∧ shoreSide x = true then cyclicFineWireScale (P := P) R.leftOrder 1 grade else 0 := by
  rw [classCarrierWire,FieldReaderCycle.retagRightLine_table]
  exact cyclicRightFineWire_table (H := P) R R.leftOrder R.leftPositive (dvd_refl _) (common ▸ dvd_refl _)
    (RingHom.id _) 1 (fun _ _ => by simp) periodic hadamard grade y x

/-- When the two shore orders agree, `leftOrder - 1` is `-1` modulo the right order. -/
theorem classCarrierWire_minusOneGrade (common : R.rightOrder = R.leftOrder) :
    ((R.leftOrder - 1 : ℕ) : ZMod R.rightOrder) = -1 := by
  rw [Nat.cast_sub (Nat.succ_le_of_lt R.leftPositive)]
  have zero : (R.leftOrder : ZMod R.rightOrder) = 0 := by rw [← common,ZMod.natCast_self]
  rw [zero,Nat.cast_one,zero_sub]

/-- The neutral passage and its two normalized class indicators
are read by one marked rectangle of the original field. -/
structure PlacedNeutralClassRectangle
    (C : MaskedHadamardClassNumbering (Matrix.of fun a b => read (P.block a b)) S)
    (R : ResiduePalette P) where
  operator : MarkedRectangularOperator R two two 0 0
  scalar : P.field.K
  scalarLive : scalar ≠ 0
  entry : ∀ a b i j, read (scalar * operator.table ![.inr a,.inr j] ![.inr i,.inr b]) =
    (S.card : ℂ)⁻¹ * C.neutralPassage (a,(C.column j).1) ((C.column i).1,b)

namespace PlacedNeutralClassRectangle

/-- Helper `rightColour` of this file. -/
abbrev maskedNeutralOriginalPlacementRightColour : Fin q ↪ Colour := ⟨Sum.inr,Sum.inr_injective⟩

private theorem rightColour_complete (x : Colour) (side : shoreSide x = true) :
    x ∈ Set.range (maskedNeutralOriginalPlacementRightColour (q := q)) := by
  cases x with
  | inl a => cases side
  | inr b => exact ⟨b,rfl⟩

variable {C : MaskedHadamardClassNumbering
  (Matrix.of fun a b : Fin q => P.field.complexEmbedding (P.block a b)) S}

/-- The numbering of the right pins. -/
abbrev originalPlacementRightPins : Fin q ↪ (Fin 1 → Colour) := singleHostNumbering maskedNeutralOriginalPlacementRightColour

/-- The pin chart of the right pins. -/
abbrev originalPlacementRightChart := physicalPinChart (originalPlacementRightPins (q := q))

local notation "K" => originalPlacementRightChart (q := q)
local notation "J" => K * C.classInclusion

/-- The normalized class indicators lift the entry formula to a
full numbered table at any pair of currents. -/
theorem table_map_supportedClassPassage {p u : Fin 2 → R.PortCurrent}
    (G : MarkedRectangularOperator R two two p u) (scale : P.field.K) (live : scale ≠ 0)
    (T : Matrix (Fin q × Fin (Fintype.card (Fin q) / S.card))
      (Fin (Fintype.card (Fin q) / S.card) × Fin q) ℂ)
    (readEntry : ∀ a b i j, read (scale * G.table ![.inr a,.inr j] ![.inr i,.inr b]) =
      (S.card : ℂ)⁻¹ * T (a,(C.column j).1) ((C.column i).1,b)) :
    G.table.map read = read (scale⁻¹) •
      (orderedProductChart K J * T * (orderedProductChart J K)ᴴ) := by
  let pins := singleHostNumbering (maskedNeutralOriginalPlacementRightColour (q := q))
  have complete := singleHostNumbering_complete (maskedNeutralOriginalPlacementRightColour (q := q)) rightColour_complete
  have word : Fin.append site site = two := by
    funext i
    fin_cases i <;> rfl
  have complete_two : ∀ x, (∀ i, shoreSide (x i) = two i) →
      x ∈ Set.range (returnAppendPins pins pins) := by
    simpa only [word] using returnAppendPins_complete pins pins complete complete
  let I : Matrix (Fin q) (Fin q) ℂ := 1
  let B := (I ⊗ₖ C.classInclusion) * T
  have slice (a b : Fin q) (d : Fin (Fintype.card (Fin q) / S.card)) (j : Fin q) :
      B (a,j) (d,b) =
        (C.classInclusion * carrierCodePassageBlock T a b) j d := by
    simp [B,I,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,
      carrierCodePassageBlock]
  have entries (a b i j : Fin q) :
      (B * (C.classInclusion ⊗ₖ I)ᴴ) (a,j) (i,b) =
        (S.card : ℂ)⁻¹ * T (a,(C.column j).1) ((C.column i).1,b) := by
    have expand : (C.classInclusion * carrierCodePassageBlock T a b *
        C.classInclusionᴴ) j i = (S.card : ℂ)⁻¹ * T
          (a,(C.column j).1) ((C.column i).1,b) := congrFun (congrFun
            (C.classInclusion_expand (carrierCodePassageBlock T a b)) j) i
    rw [← expand]
    simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one,I,Matrix.one_apply,mul_ite,slice]
  have table :
      (G.table.submatrix (returnAppendPins pins pins) (returnAppendPins pins pins)).map read =
        read (scale⁻¹) • (B * (C.classInclusion ⊗ₖ I)ᴴ) := by
    ext ⟨a,j⟩ ⟨i,b⟩
    have entry := readEntry a b i j
    have outPins : returnAppendPins pins pins (a,j) = ![Sum.inr a,Sum.inr j] := by
      funext x
      fin_cases x <;> rfl
    have inPins : returnAppendPins pins pins (i,b) = ![Sum.inr i,Sum.inr b] := by
      funext x
      fin_cases x <;> rfl
    rw [Matrix.map_apply,Matrix.submatrix_apply,Matrix.smul_apply,smul_eq_mul,outPins,inPins,entries,
      ← entry,← map_mul,inv_mul_cancel_left₀ live]
  have output_chart : orderedProductChart K J =
      physicalPinChart (returnAppendPins pins pins) * (I ⊗ₖ C.classInclusion) := by
    simpa only [I,Matrix.mul_one] using orderedProductChart_numbered pins pins I C.classInclusion
  have inputChart : orderedProductChart J K =
      physicalPinChart (returnAppendPins pins pins) * (C.classInclusion ⊗ₖ I) := by
    simpa only [I,Matrix.mul_one] using orderedProductChart_numbered pins pins C.classInclusion I
  -- The first input port is the code and the second is the host.
  rw [output_chart,inputChart]
  exact G.table_map_numberedCode _ _ complete_two complete_two read
    (C.classInclusion ⊗ₖ I) (I ⊗ₖ C.classInclusion) T scale⁻¹ table

/-- The neutral passage acts on the class and carrier charts in
their original numbered ports. -/
theorem table_map_supported (G : PlacedNeutralClassRectangle (P := P) (S := S) C R) :
    G.operator.table.map read = read (G.scalar⁻¹) •
      (orderedProductChart K J * C.neutralPassage * (orderedProductChart J K)ᴴ) :=
  table_map_supportedClassPassage G.operator G.scalar G.scalarLive C.neutralPassage G.entry

/-- The same supported read for the charged rectangle, with its
scale including the size of the original class mask. -/
theorem charged_table_map_supported
    (G : PairedSignedStars.PlacedChargedClassCorrelation R read S)
    (F : MaskedDoubleHadamardForm C)
    (hadamard : (Matrix.of fun a b : Fin q => P.field.complexEmbedding (P.block a b)).IsHadamard) :
    G.rectangular.table.map read = read ((G.scalar * (S.card : P.field.K)⁻¹)⁻¹) •
      (orderedProductChart K J * C.chargedPassage * (orderedProductChart J K)ᴴ) := by
  have cardLive : (S.card : P.field.K) ≠ 0 := (map_ne_zero read).mp (by
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨C.anchor.val,C.anchor.property⟩).ne')
  refine table_map_supportedClassPassage G.rectangular (G.scalar * (S.card : P.field.K)⁻¹)
    (mul_ne_zero G.scalarLive (inv_ne_zero cardLive)) C.chargedPassage ?_
  intro a b i j
  have content := congrFun (congrFun (C.chargedPassage_block F hadamard (C.column i).1 (C.column j).1) a) b
  change C.chargedPassage (a,(C.column j).1) ((C.column i).1,b) =
    doubleHadamardChargedBlock F.rowFactor F.columnFactor (C.column i).1 (C.column j).1 (C.column a)
        (C.column b) at content
  calc
    _ = (S.card : ℂ)⁻¹ * read (G.scalar * G.rectangular.table ![.inr a,.inr j] ![.inr i,.inr b]) := by
      simp only [map_mul,map_inv₀,map_natCast]
      ring
    _ = _ := by rw [G.rectangular_read_eq_chargedBlock F hadamard,← content]

end PlacedNeutralClassRectangle

namespace PlacedMaskedHadamardForm

/-- The same placed mask supplies both the class mean and the
actual neutral passage through the uncompressed right carrier. -/
theorem nonempty_placedNeutralClassRectangle
    (C : PlacedMaskedHadamardForm R read S)
    (common : R.rightOrder = R.leftOrder)
    (periodic : ∀ a b, P.block a b ^ R.leftOrder = 1)
    (hadamard : (Matrix.of fun a b => read (P.block a b)).IsHadamard) :
    Nonempty (PlacedNeutralClassRectangle C.numbering R) := by
  have before := classCarrierWire_minusOneGrade (R := R) common
  let minus := classCarrierWire (R := R) common (R.leftOrder-1) (-1) before
  let plus := classCarrierWire (R := R) common 1 1 (Nat.cast_one)
  let m := cyclicFineWireScale (P := P) R.leftOrder 1 (R.leftOrder-1)
  let p := cyclicFineWireScale (P := P) R.leftOrder 1 1
  obtain ⟨j,active⟩ := (show S.Nonempty from ⟨C.numbering.anchor.val,C.numbering.anchor.property⟩)
  have positive : 0 < q := Fin.pos j
  have mLive : m ≠ 0 := cyclicFineWireScale_ne_zero (P := P) R.leftOrder 1 positive one_ne_zero _
  have pLive : p ≠ 0 := cyclicFineWireScale_ne_zero (P := P) R.leftOrder 1 positive one_ne_zero _
  have left (y x : Colour) :
      minus.table (pin y) (pin x) = if y = x ∧ shoreSide y = true then m else 0 := by
    have paid := classCarrierWire_table common periodic hadamard (R.leftOrder-1) (-1) before y x
    by_cases same : y = x
    · subst x
      exact paid
    · simpa only [same,false_and,ite_false] using paid
  have right (y x : Colour) :
      plus.table (pin y) (pin x) = if y = x ∧ shoreSide x = true then p else 0 :=
    classCarrierWire_table common periodic hadamard 1 1 (Nat.cast_one) y x
  exact ⟨⟨C.charged.neutralRectangle minus plus,C.charged.neutralScale m p,
    C.charged.neutralScale_ne_zero m p ⟨j,active⟩ mLive pLive,fun a b i j =>
      C.charged.neutralRectangle_paid_read minus plus C.form hadamard m p mLive pLive left right a b i j⟩⟩

end PlacedMaskedHadamardForm
end SymPlGH.TwoSorted
