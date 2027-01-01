module

public import SymPlGH.Problem.SingletonSquareColours
public import SymPlGH.Problem.OpenedCheckerboardLeaf

/-!
# The opened host leaf at a singleton square colour

Keep the class label as an extra output of the actual neutral COPY.
The two ordered host rails keep their original currents. Reading a
label means evaluating the exposed port, with its physical placement
independent of which colour is read.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.Envelope SymPlGH.TwoSorted.FieldReaderCycle
open scoped Classical BigOperators Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    {side target : Bool} {p h : R.PortCurrent}

local notation "one[" x "]" => (fun _ : Fin 1 => x)

private theorem single_colour_numbering (side : Bool) : TypedCutNumbering one[side] (decoderOutput (q := q) side) where
  typed := decoderOutput_shore side
  injective := (decoderOutputEmbedding side).injective
  complete := decoderOutputEmbedding_complete side

abbrev pairPins_singletonSquareOpenedHost (side : Bool) (ij : Fin q × Fin q) : Fin 2 → Fin q ⊕ Fin q :=
  Fin.append (decoderOutput side ij.1) (decoderOutput side ij.2)

private def pairPlacement (side : Bool) : (Fin q × Fin q) ↪ (Fin 2 → Fin q ⊕ Fin q) :=
  ⟨pairPins_singletonSquareOpenedHost side,((single_colour_numbering (q := q) side).append (single_colour_numbering (q := q) side)).injective⟩

private theorem pairPlacement_complete (side : Bool) (pins : Fin 2 → Fin q ⊕ Fin q)
    (typed : ∀ i, shoreSide (pins i) = Fin.append one[side] one[side] i) :
    pins ∈ Set.range (pairPlacement side) :=
  ((single_colour_numbering (q := q) side).append (single_colour_numbering (q := q) side)).complete pins typed

private theorem constant_eq (pins : Fin 1 → Fin q ⊕ Fin q) : one[pins 0] = pins :=
  funext fun i => congrArg pins (Fin.eq_zero i).symm

variable (unit : MarkedRectangularOperator R one[side] one[side] 0 0)
    (primal : MarkedRectangularOperator R one[side] one[target] one[p] one[h])
    (dual : MarkedRectangularOperator R one[side] one[target] one[-p] one[-h])

/-- The host leaf keeps an exposed class port after both ordered
host rails, with zero current at the exposed class. -/
def openedSingletonHostLeaf : MarkedRectangularOperator R one[side]
    (Fin.append (Fin.append one[target] one[target]) one[side])
    0 (Fin.append (Fin.append one[h] one[-h]) 0) :=
  unit.openedSourceCopy.series ((nativeCheckerboardLeaf unit primal dual).parallel unit)

variable (scale : P.field.K)
    (unitRead : ∀ x z : Fin q ⊕ Fin q, unit.table one[x] one[z] = if z = x ∧ shoreSide x = side then scale else 0)

include unitRead in
private theorem singleColourUnit_read (i j : Fin q) :
    unit.table (decoderOutput side i) (decoderOutput side j) = if i = j then scale else 0 := by
  have read := unitRead (decoderOutput side i 0) (decoderOutput side j 0)
  have equality : decoderOutput side j 0 = decoderOutput side i 0 ↔ i = j := by
    constructor
    · intro same
      have words : decoderOutput side j = decoderOutput side i := by
        funext k
        rw [Fin.eq_zero k]
        exact same
      exact ((decoderOutputEmbedding side).injective words).symm
    · rintro rfl
      rfl
  simpa only [constant_eq,decoderOutput_shore,and_true,equality] using read

include unitRead in
/-- Distinct exposed labels vanish, while the matching label keeps
the same ordered rank-one host matrix up to a fixed nonzero scale. -/
theorem table_openedSingletonHostLeaf (a b i c : Fin q) :
    (openedSingletonHostLeaf unit primal dual).table
      (Fin.append (pairPins_singletonSquareOpenedHost target (a,b)) (decoderOutput side i)) (decoderOutput side c) =
      if i = c then scale^5 * (primal.table (decoderOutput target a) (decoderOutput side c) *
        dual.table (decoderOutput target b) (decoderOutput side c)) else 0 := by
  let out := Fin.append (pairPins_singletonSquareOpenedHost target (a,b)) (decoderOutput side i)
  let leaf := nativeCheckerboardLeaf unit primal dual
  have glued := unit.openedSourceCopy.table_series_submatrix (leaf.parallel unit)
    (decoderOutput side) (pairPlacement side) (fun _ : Unit => out) (pairPlacement_complete side)
  have entry := congrArg (fun M : Matrix Unit (Fin q) P.field.K => M () c) glued
  change (openedSingletonHostLeaf unit primal dual).table out (decoderOutput side c) =
    ∑ xy : Fin q × Fin q, (leaf.parallel unit).table out (pairPins_singletonSquareOpenedHost side xy) *
      unit.openedSourceCopy.table (pairPins_singletonSquareOpenedHost side xy) (decoderOutput side c) at entry
  rw [entry,Finset.sum_eq_single (c,c)]
  · have leafRead := table_nativeCheckerboardLeaf unit primal dual scale unitRead
      (decoderOutput side c 0) (decoderOutput target a 0) (decoderOutput target b 0) (decoderOutput_shore side c 0)
    rw [constant_eq,constant_eq,constant_eq] at leafRead
    change (leaf.parallel unit).table (Fin.append (pairPins_singletonSquareOpenedHost target (a,b)) (decoderOutput side i))
        (Fin.append (decoderOutput side c) (decoderOutput side c)) *
      unit.openedSourceCopy.table (Fin.append (decoderOutput side c) (decoderOutput side c)) (decoderOutput side c) = _
    rw [table_parallel,leafRead,unit.openedSourceCopy_read scale unitRead c c c,
      singleColourUnit_read unit scale unitRead i c]
    by_cases same : i = c
    · simp only [same,and_self,ite_true]
      ring
    · simp [same]
  · intro xy _ different
    change (leaf.parallel unit).table out (pairPins_singletonSquareOpenedHost side xy) *
      unit.openedSourceCopy.table (Fin.append (decoderOutput side xy.1) (decoderOutput side xy.2))
        (decoderOutput side c) = 0
    rw [unit.openedSourceCopy_read scale unitRead c xy.1 xy.2,
      ite_eq_right (fun equal => different (Prod.ext equal.1 equal.2)),mul_zero]
  · simp

end SymPlGH.TwoSorted.MarkedRectangularOperator
