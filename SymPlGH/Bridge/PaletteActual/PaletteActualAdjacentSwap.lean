module

public import SymPlGH.Bridge.WeightedSwapInverse
/-!
# Actual adjacent weighted crossings in a wider cable

Horizontal juxtaposition of standard fixed-palette operators is a
genuine planar gadget operation. We use it to place one actual weighted
crossing between arbitrary identity cable widths. All boundaries have
the standard input/output shore word. The local weights are exact;
finite planar type enters only when obtaining a positive-power inverse.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F] {d : ℕ}

/-- The matrix reading of side-by-side square operators, with the
left and right coordinate blocks in their physical boundary order. -/
def squareTensorMatrix (a b : ℕ)
    (first : Matrix (Fin a → Domain d) (Fin a → Domain d) F)
    (second : Matrix (Fin b → Domain d) (Fin b → Domain d) F) :
    Matrix (Fin (a + b) → Domain d)
      (Fin (a + b) → Domain d) F :=
  fun row column =>
    first (row ∘ Fin.castAdd b) (column ∘ Fin.castAdd b) *
      second (row ∘ Fin.natAdd a) (column ∘ Fin.natAdd a)

/-- Side-by-side placement preserves actual fixed-palette square
matrix values, including empty domains and zero-width blocks. -/
theorem squareTensorMatrix_actual
    (palette : Palette F d) (a b : ℕ)
    {first : Matrix (Fin a → Domain d) (Fin a → Domain d) F}
    {second : Matrix (Fin b → Domain d) (Fin b → Domain d) F}
    (hfirst : first ∈ actualRectangularValues palette a a)
    (hsecond : second ∈ actualRectangularValues palette b b) :
    squareTensorMatrix a b first second ∈
      actualRectangularValues palette (a + b) (a + b) := by
  obtain ⟨firstGadget, hfirstAllowed, hfirstValue⟩ :=
    (mem_actualRectangularValues_iff palette a a first).mp hfirst
  obtain ⟨secondGadget, hsecondAllowed, hsecondValue⟩ :=
    (mem_actualRectangularValues_iff palette b b second).mp hsecond
  obtain ⟨hfirstPlanar, firstCert, hfirstStandard⟩ := hfirstAllowed
  obtain ⟨hsecondPlanar, secondCert, hsecondStandard⟩ := hsecondAllowed
  apply (mem_actualRectangularValues_iff palette (a + b) (a + b)
    (squareTensorMatrix a b first second)).mpr
  refine ⟨firstGadget.horizontalJuxtapose secondGadget,
    ⟨horizontalJuxtapose_isComponentwiseOuterPlane
      firstGadget secondGadget hfirstPlanar hsecondPlanar,
      ⟨firstCert.horizontalJuxtapose secondCert,
        PaletteFlagGadget.isStandard_horizontalJuxtapose
          firstCert secondCert hfirstStandard hsecondStandard⟩⟩, ?_⟩
  rw [rectangularOperatorMatrix_square] at hfirstValue hsecondValue ⊢
  ext row column
  rw [operatorMatrix_horizontalJuxtapose,
    hfirstValue, hsecondValue]
  rfl

/-- Split an ordered cable assignment into its two contiguous blocks. -/
def cableAppendEquiv (a b : ℕ) :
    ((Fin a → Domain d) × (Fin b → Domain d)) ≃
      (Fin (a + b) → Domain d) where
  toFun pair := Fin.append pair.1 pair.2
  invFun assignment :=
    (assignment ∘ Fin.castAdd b,
      assignment ∘ Fin.natAdd a)
  left_inv := by
    rintro ⟨left, right⟩
    simp [Function.comp_def]
  right_inv := by
    intro assignment
    exact Fin.append_castAdd_natAdd

/-- The physical horizontal matrix reading is a reindexed Kronecker
product. The reindexing records the ordered cable boundary. -/
theorem squareTensorMatrix_eq_reindex_kronecker
    (a b : ℕ)
    (first : Matrix (Fin a → Domain d) (Fin a → Domain d) F)
    (second : Matrix (Fin b → Domain d) (Fin b → Domain d) F) :
    squareTensorMatrix a b first second =
      Matrix.reindex (cableAppendEquiv (d := d) a b)
        (cableAppendEquiv (d := d) a b)
        (Matrix.kronecker first second) := by
  ext row column
  rfl

/-- An adjacent weighted crossing after `left` straight wires and
before `right` straight wires. Its nested tensor definition fixes the
physical port order, including both end positions. -/
def adjacentWeightedSwapMatrix (left right : ℕ)
    (weight : Domain d → Domain d → F) :
    Matrix (Fin ((left + 2) + right) → Domain d)
      (Fin ((left + 2) + right) → Domain d) F :=
  squareTensorMatrix (left + 2) right
    (squareTensorMatrix left 2
      (1 : Matrix (Fin left → Domain d)
        (Fin left → Domain d) F)
      (weightedSwapMatrix weight))
    (1 : Matrix (Fin right → Domain d)
      (Fin right → Domain d) F)

/-- The colours of the straight-wire block before an adjacent swap. -/
def adjacentLeftColours (left right : ℕ)
    (assignment : Fin ((left + 2) + right) → Domain d) :
    Fin left → Domain d :=
  (assignment ∘ Fin.castAdd right) ∘ Fin.castAdd 2

/-- The colours of the two swapped wires, in their local order. -/
def adjacentPairColours (left right : ℕ)
    (assignment : Fin ((left + 2) + right) → Domain d) :
    Fin 2 → Domain d :=
  (assignment ∘ Fin.castAdd right) ∘ Fin.natAdd left

/-- The colours of the straight-wire block after an adjacent swap. -/
def adjacentRightColours (left right : ℕ)
    (assignment : Fin ((left + 2) + right) → Domain d) :
    Fin right → Domain d :=
  assignment ∘ Fin.natAdd (left + 2)

/-- Exact matrix entries of the adjacent crossing: untouched wires
retain their colours, the middle two exchange, and their input
colours supply the crossing weight. -/
theorem adjacentWeightedSwapMatrix_apply
    (left right : ℕ)
    (weight : Domain d → Domain d → F)
    (row column : Fin ((left + 2) + right) → Domain d) :
    adjacentWeightedSwapMatrix left right weight row column =
      (if adjacentLeftColours left right row =
          adjacentLeftColours left right column then 1 else 0) *
      (if adjacentPairColours left right row =
          adjacentPairColours left right column ∘ Fin.revPerm
        then weight (adjacentPairColours left right column 0)
          (adjacentPairColours left right column 1)
        else 0) *
      (if adjacentRightColours left right row =
          adjacentRightColours left right column then 1 else 0) := by
  rfl

/-- Every fixed-palette actual weighted crossing can be placed at an
arbitrary adjacent pair of a standard cable by physical planar
horizontal juxtaposition with palette identity strands. -/
theorem actual_adjacentWeightedSwapMatrix
    (palette : Palette F d) (left right : ℕ)
    (weight : Domain d → Domain d → F)
    (hactual : weightedSwapMatrix weight ∈
      actualRectangularValues palette 2 2) :
    adjacentWeightedSwapMatrix left right weight ∈
      actualRectangularValues palette
        ((left + 2) + right) ((left + 2) + right) := by
  exact squareTensorMatrix_actual palette (left + 2) right
    (squareTensorMatrix_actual palette left 2
      ((actualSquareSubmonoid palette left).one_mem) hactual)
    ((actualSquareSubmonoid palette right).one_mem)

end SymPlGH.Bridge
