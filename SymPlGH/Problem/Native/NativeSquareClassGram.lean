module

public import SymPlGH.Problem.Marked.MarkedSourceBundle
public import SymPlGH.Problem.Placed.PlacedFieldClassChart

/-!
# Native right square classes

The source square is a bundle of two original edges. Sew its
coefficient conjugate to its genuine mate. Finite raw type then
calibrates the modes on the same right cut as the marked field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope
open scoped BigOperators Classical Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- The singleton left output has exactly the left colours. -/
def leftColourEmbedding (l r : ℕ) : Fin l ↪ (Fin 1 → Fin l ⊕ Fin r) where
  toFun x := fun _ => .inl x
  inj' := by intro x y h; exact Sum.inl.inj (congrFun h 0)

/-- The left colour embedding covers every left colour. -/
theorem leftColourEmbedding_complete (pins : Fin 1 → Fin l ⊕ Fin r)
    (typed : ∀ i, shoreSide (pins i) = false) :
    pins ∈ Set.range (leftColourEmbedding l r) := by
  cases atPort : pins 0 with
  | inl x =>
    refine ⟨x,funext fun i => ?_⟩
    rw [Fin.eq_zero i]
    exact atPort.symm
  | inr y =>
    have wrong := typed 0
    simp [atPort,shoreSide] at wrong

/-- Rows of the right-shore read of the entrywise square. -/
def rightSquareRows (P : Presentation l r) (y : Fin r) (x : Fin l) : P.field.K :=
  P.block x y ^ 2

/-- The input sign is that of the dual square bundle. -/
abbrev squareGramCurrent (R : ResiduePalette P) : Fin 1 → R.PortCurrent :=
  -(fun _ => -(2 : R.PortCurrent))

/-- The actual return has coefficient table E transplanted to its
right Gram, with the row phase of the conjugated square. -/
def nativeSquareGram (M : MarkedMirrorPlacement R) :
    MarkedRectangularOperator R rightControl rightControl (squareGramCurrent R) (squareGramCurrent R) :=
  placedRightLineGram (markedSourceTurnBundle R 2) M

/-- When the edge and field values have the given conjugation symmetries, the control block of the
    native square Gram operator is the field reader Gram matrix of the right square rows. -/
theorem nativeSquareGram_table (M : MarkedMirrorPlacement R)
    (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, P.block x y ^ (M.period-1) = conj (P.block x y))
    (left : ∀ m x, P.leftFields.get (M.leftLabel m) x = conj (P.leftFields.get m x))
    (right : ∀ m y, P.rightFields.get (M.rightLabel m) y = conj (P.rightFields.get m y)) :
    (nativeSquareGram M).table.submatrix (controlEmbedding l r) (controlEmbedding l r) =
      fieldReaderGramMatrix conj (rightSquareRows P) := by
  have read (y : Fin r) (x : Fin l) :
      (markedSourceTurnBundle R 2).table (leftColourEmbedding l r x) (controlEmbedding l r y) =
        1 * rightSquareRows P y x := by
    rw [one_mul]
    exact markedSourceTurnBundle_table R 2 x y
  simpa only [nativeSquareGram,map_one,mul_one,one_smul] using
    placedRightLineGram_table (markedSourceTurnBundle R 2) M embed conj compatible edge left right
      (leftColourEmbedding l r) leftColourEmbedding_complete (rightSquareRows P) 1 read

/-- The projective square classes and their widths follow from
literal FRT in the same marked right word. -/
theorem nonempty_squareClassChart_of_frt (M : MarkedMirrorPlacement R)
    (leftPositive : 0 < l) (rightPositive : 0 < r)
    (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, P.block x y ^ (M.period-1) = conj (P.block x y))
    (left : ∀ m x, P.leftFields.get (M.leftLabel m) x = conj (P.leftFields.get m x))
    (right : ∀ m y, P.rightFields.get (M.rightLabel m) y = conj (P.rightFields.get m y))
    (unit : ∀ x y, ‖embed (P.block x y)‖ = 1)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour rightControl rightControl)).Finite) :
    Nonempty (FieldReaderClassChart conj (rightSquareRows P) l) := by
  have read := nativeSquareGram_table M embed conj compatible edge left right
  have norm (y : Fin r) : (∑ x, ‖embed (rightSquareRows P y x)‖^2) = (l : ℝ) := by
    simp only [rightSquareRows,map_pow,norm_pow,unit,one_pow,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_one]
  exact nonempty_fieldReaderClassChart_of_rightGram (nativeSquareGram M) M rightPositive
    embed conj compatible edge left right (rightSquareRows P) 1 one_ne_zero
    (by rw [read,one_smul]) l leftPositive norm finite

/-- If every squared block entry has `period`-th power 1, the field reader phase of the right
    square rows has `period`-th power 1. -/
theorem squareClassPhase_periodic
    {conj : P.field.K →+* P.field.K} (chart : FieldReaderClassChart conj (rightSquareRows P) l)
    (leftPositive : 0 < l) (period : ℕ)
    (periodic : ∀ x y, (P.block x y ^ 2) ^ period = 1) (y : Fin r) :
    fieldReaderPhase conj (rightSquareRows P) l y ^ period = 1 := by
  let x : Fin l := ⟨0,leftPositive⟩
  have term : (rightSquareRows P y x) ^ period = 1 := periodic x y
  have base : (rightSquareRows P (fieldReaderRepresentative (rightSquareRows P)
      (fieldReaderClass (rightSquareRows P) y)) x) ^ period = 1 := periodic x _
  rw [chart.row y x,mul_pow,base,mul_one] at term
  exact term

end SymPlGH.TwoSorted.FieldReaderCycle
